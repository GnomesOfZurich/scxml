#!/usr/bin/env bash
#
# No dependency version younger than seven days enters a lockfile unless the
# commit that brings it carries a trailer naming that very crate and either
# an advisory or the yanking of its older releases (both kinds below).
# .cargo/config.toml keeps the resolver to that age
# (global-min-publish-age), but a locked version, and the dependency bot's
# lockfile updates, do not pass through the resolver; this check reads the
# lockfiles themselves: every tracked Cargo.lock, the root one and the fuzz
# crate's.
#
# An entry is "added" when its name and version are in a lockfile and not in
# the same file at the base. Its publish time is read from the local copy of
# the crates.io index (the `pubtime` of the version), which `cargo fetch
# --locked` fills. An added entry published less than seven days ago fails
# the check unless a commit between the base and HEAD carries the trailer
#
#   Cooldown-Exempt: <advisory id> <crate>
#
# (one trailer per crate; the id is RUSTSEC-YYYY-NNNN or
# GHSA-xxxx-xxxx-xxxx; git reads trailers from the last paragraph of a
# message only, so an id mentioned in prose, or a trailer with no crate,
# admits nothing). Only the crate the trailer names is admitted, at any
# version; a young version of its dependency needs a trailer of its own. An
# added entry whose publish time cannot be read fails the check too.
#
# The second kind of trailer is
#
#   Cooldown-Exempt: yanked <crate>
#
# for a crate whose maintainers have yanked the releases a lock could hold
# instead, so that the only release left to move to is younger than seven
# days. The trailer is a claim the check verifies; it admits nothing by
# itself. A young entry of <crate> is admitted only when the local index
# shows that the entry is itself not yanked and that every release of
# <crate> in the entry's semver-compatible series (the same major version,
# or the same minor version below 1.0.0) that is older than the entry is
# yanked, counting from the release the base lockfile held in that series
# when it held one. Releases below the one the base held are not counted,
# since moving the lock below a release it already took is a downgrade no
# lock update makes; pre-releases are not counted, since the resolver takes
# one only for a requirement that names a pre-release. The entry is refused
# when that range holds no release at all, when the index has no copy of
# <crate>, and when an index line in the range does not say whether its
# release is yanked: the exemption never admits on a guess. The yank state
# is read from the same local index copy as the publish time, offline.
#
# Usage:
#   scripts/ci/check-cooldown.sh --base <git ref>
#       every tracked Cargo.lock of the working tree against the same file at
#       <ref> (a file new since <ref> makes every entry "added"), trailers
#       read from the commits <ref>..HEAD
#   scripts/ci/check-cooldown.sh --lock <file> --base-lock <file> [--advisory <id>:<crate> ...] [--yanked <crate> ...]
#       two lockfiles (an empty base makes every entry "added");
#       --advisory acts as a trailer naming that id and crate, --yanked as a
#       trailer naming that crate as yanked
#   scripts/ci/check-cooldown.sh --self-test
#   (--root <dir> reads the repository at <dir>, for the table.)
#
# The index is read under $CARGO_HOME (default ~/.cargo).

set -u

DAYS=7
root=$(cd "$(dirname "$0")/../.." && pwd)
ADVISORY_ID='(RUSTSEC-[0-9]{4}-[0-9]{4}|GHSA(-[0-9a-z]{4}){3})'

# The "name version" pairs of a lockfile, sorted.
entries() {
  awk '
    /^\[\[package\]\]/ { name = ""; version = ""; registry = 0; next }
    /^name = / { gsub(/"/, "", $3); name = $3 }
    /^version = / { gsub(/"/, "", $3); version = $3 }
    /^source = "registry\+/ { registry = 1 }
    name != "" && version != "" && registry { print name, version; name = "" }
  ' "$1" | sort -u
}

# The cache file of a crate in the local crates.io index.
index_file() {
  local name lower dir
  name=$1
  lower=$(printf '%s' "$name" | tr '[:upper:]' '[:lower:]')
  for dir in "${CARGO_HOME:-$HOME/.cargo}"/registry/index/index.crates.io-*/.cache; do
    case ${#lower} in
      1) echo "$dir/1/$lower" ;;
      2) echo "$dir/2/$lower" ;;
      3) echo "$dir/3/${lower:0:1}/$lower" ;;
      *) echo "$dir/${lower:0:2}/${lower:2:2}/$lower" ;;
    esac
  done
}

# The pubtime of one version, from the index cache, or nothing.
pubtime() {
  local name=$1 version=$2 file
  for file in $(index_file "$name"); do
    [[ -f "$file" ]] || continue
    tr '\0' '\n' < "$file" \
      | grep -F "\"vers\":\"$version\"" \
      | grep -o '"pubtime":"[^"]*"' \
      | head -n 1 \
      | cut -d'"' -f4
    return 0
  done
}

# The "version yanked" pairs of a crate, from the index cache, one per
# release line; the yank state is "?" on a line that does not give it.
# Fails when the index holds no readable copy of the crate.
index_releases() {
  local file
  for file in $(index_file "$1"); do
    [[ -f "$file" && -r "$file" ]] || continue
    tr '\0' '\n' < "$file" | awk '
      /^\{/ {
        version = ""; yanked = "?"
        if (match($0, /"vers":"[^"]*"/)) version = substr($0, RSTART + 8, RLENGTH - 9)
        if (match($0, /"yanked":(true|false)/)) yanked = substr($0, RSTART + 9, RLENGTH - 9)
        if (version != "") print version, yanked
      }'
    return 0
  done
  return 1
}

# The major, minor and patch numbers of a version, or a failure when it does
# not start with three of them.
numbers() {
  [[ $1 =~ ^([0-9]+)\.([0-9]+)\.([0-9]+)([-+].*)?$ ]] || return 1
  echo "$((10#${BASH_REMATCH[1]})) $((10#${BASH_REMATCH[2]})) $((10#${BASH_REMATCH[3]}))"
}

# A key that orders versions by their numbers as strings do.
order_key() {
  local parts major minor patch
  parts=$(numbers "$1") || return 1
  read -r major minor patch <<< "$parts"
  printf '%012d%012d%012d\n' "$major" "$minor" "$patch"
}

# The semver-compatible series of a version: 1.x.y shares "1", 0.2.x "0.2",
# and a 0.0.z release is a series of its own.
series() {
  local parts major minor patch
  parts=$(numbers "$1") || return 1
  read -r major minor patch <<< "$parts"
  if [[ $major -gt 0 ]]; then
    echo "$major"
  elif [[ $minor -gt 0 ]]; then
    echo "0.$minor"
  else
    echo "0.0.$patch"
  fi
}

# forced_by_yanks <name> <version> <base lock>: whether the index shows that
# every release of <name> a lock could hold instead of <version> is yanked
# (see the header). Prints the reason; exit 0 admits, 1 refuses.
forced_by_yanks() {
  local name=$1 version=$2 base=$3 listing own="" held="" floor="" key line_version line_yanked line_key
  local yanked_older="" unyanked="" unknown="" n v
  if ! numbers "$version" > /dev/null || [[ $version == *-* ]]; then
    echo "$version is a pre-release or not a version, and the yanked exemption admits releases only"
    return 1
  fi
  if ! listing=$(index_releases "$name") || [[ -z "$listing" ]]; then
    echo "the local index of $name cannot be read, so whether its older releases are yanked is unknown (run cargo fetch --locked first)"
    return 1
  fi
  key=$(order_key "$version")
  while read -r n v; do
    if [[ $n == "$name" ]] && numbers "$v" > /dev/null && [[ $(series "$v") == "$(series "$version")" ]]; then
      held=$v
    fi
  done <<< "$(entries "$base")"
  if [[ -n "$held" ]]; then
    floor=$(order_key "$held")
  else
    floor=$(printf '%036d' 0)
  fi
  while read -r line_version line_yanked; do
    [[ -n "$line_version" ]] || continue
    if [[ $line_version == "$version" ]]; then
      own=$line_yanked
      continue
    fi
    numbers "$line_version" > /dev/null || continue
    [[ $(series "$line_version") == "$(series "$version")" ]] || continue
    # A pre-release counts only when it is the release the base held.
    [[ $line_version != *-* || $line_version == "$held" ]] || continue
    line_key=$(order_key "$line_version")
    [[ ! "$line_key" < "$floor" && "$line_key" < "$key" ]] || continue
    case $line_yanked in
      true) yanked_older+=" $line_version" ;;
      false) unyanked+=" $line_version" ;;
      *) unknown+=" $line_version" ;;
    esac
  done <<< "$listing"
  if [[ -z "$own" || "$own" == "?" ]]; then
    echo "the local index cannot be read for whether $name $version is yanked"
    return 1
  fi
  if [[ "$own" == true ]]; then
    echo "$name $version is itself yanked"
    return 1
  fi
  if [[ -n "$unknown" ]]; then
    echo "the local index cannot be read for whether the older releases$unknown of $name are yanked"
    return 1
  fi
  if [[ -n "$unyanked" ]]; then
    echo "the older releases$unyanked of $name in its series are not yanked"
    return 1
  fi
  if [[ -z "$yanked_older" ]]; then
    echo "$name has no older release in the series of $version${held:+ from the $held the base held} whose yanking would leave $version the only one"
    return 1
  fi
  echo "the local index shows yanked every release of $name in its series ${held:+from the $held the base held }up to $version:$yanked_older"
  return 0
}

cutoff() {
  date -u -d "$DAYS days ago" +%Y-%m-%dT%H:%M:%SZ 2> /dev/null \
    || date -u -v-"$DAYS"d +%Y-%m-%dT%H:%M:%SZ
}

# judge <lock> <base-lock> <crates an advisory exempts> <crates named as yanked>
# (both one per line)
judge() {
  local lock=$1 base=$2 exempt=$3 yanked=$4 limit added failed=0 name version when reason
  limit=$(cutoff)
  added=$(comm -13 <(entries "$base") <(entries "$lock"))
  if [[ -z "$added" ]]; then
    echo "OK: no registry entry added to $lock"
    return 0
  fi
  while read -r name version; do
    when=$(pubtime "$name" "$version")
    if [[ -z "$when" ]]; then
      echo "REFUSED  $name $version: no publish time in the local index (run cargo fetch --locked first)"
      failed=1
    elif [[ "$when" > "$limit" ]]; then
      if printf '%s\n' "$exempt" | grep -qixF -- "$name"; then
        echo "admitted $name $version: published $when, younger than $DAYS days; a commit names an advisory for $name"
      elif printf '%s\n' "$yanked" | grep -qixF -- "$name"; then
        if reason=$(forced_by_yanks "$name" "$version" "$base"); then
          echo "admitted $name $version: published $when, younger than $DAYS days; a commit names $name as yanked, and $reason"
        else
          echo "REFUSED  $name $version: published $when, younger than $DAYS days; a commit names $name as yanked, but $reason"
          failed=1
        fi
      else
        echo "REFUSED  $name $version: published $when, younger than $DAYS days, and no commit of the change carries a Cooldown-Exempt trailer naming $name with an advisory or as yanked"
        failed=1
      fi
    else
      echo "ok       $name $version: published $when"
    fi
  done <<< "$added"
  return $failed
}

# trailers <ref>: the values of the Cooldown-Exempt trailers of <ref>..HEAD.
trailers() {
  git -C "$root" log --format='%(trailers:key=Cooldown-Exempt,valueonly,unfold)' "$1..HEAD"
}

# exempt_crates <trailer values>: the crates an advisory trailer names, one per line.
exempt_crates() {
  printf '%s\n' "$1" | sed -nE "s/^[[:space:]]*${ADVISORY_ID}[[:space:]]+([A-Za-z0-9_-]+)[[:space:]]*\$/\\3/p"
}

# yanked_crates <trailer values>: the crates a yanked trailer names, one per line.
yanked_crates() {
  printf '%s\n' "$1" | sed -nE 's/^[[:space:]]*yanked[[:space:]]+([A-Za-z0-9_-]+)[[:space:]]*$/\1/p'
}

# judge_base <ref>: every tracked Cargo.lock against the same file at <ref>.
judge_base() {
  local ref=$1 values exempt yanked files file tmp rc=0 found=0
  if ! git -C "$root" rev-parse --verify --quiet "$ref^{commit}" > /dev/null; then
    echo "refused: the base $ref is not a commit of this repository (fetch it first)"
    return 1
  fi
  if ! values=$(trailers "$ref"); then
    echo "refused: the commits $ref..HEAD cannot be read"
    return 1
  fi
  exempt=$(exempt_crates "$values")
  yanked=$(yanked_crates "$values")
  if [[ -n "$exempt" ]]; then
    echo "Cooldown-Exempt trailers name for an advisory: $(printf '%s' "$exempt" | tr '\n' ' ')"
  fi
  if [[ -n "$yanked" ]]; then
    echo "Cooldown-Exempt trailers name as yanked: $(printf '%s' "$yanked" | tr '\n' ' ')"
  fi
  files=$(git -C "$root" ls-files '*Cargo.lock' 'Cargo.lock')
  tmp=$(mktemp "${TMPDIR:-/tmp}/base-lock.XXXXXX") || return 2
  while IFS= read -r file; do
    [[ -n "$file" ]] || continue
    found=1
    git -C "$root" show "$ref:$file" > "$tmp" 2> /dev/null || : > "$tmp"
    echo "== $file"
    judge "$root/$file" "$tmp" "$exempt" "$yanked" || rc=1
  done <<< "$(printf '%s\n' "$files" | sort -u)"
  rm -f -- "$tmp"
  if [[ $found -eq 0 ]]; then
    echo "refused: no Cargo.lock is tracked under $root"
    return 1
  fi
  return $rc
}

self_test() {
  local dir failures=0 n=0 yesterday old home
  dir=$(mktemp -d "${TMPDIR:-/tmp}/check-cooldown.XXXXXX") || return 2
  yesterday=$(date -u -d "1 day ago" +%Y-%m-%dT%H:%M:%SZ 2> /dev/null || date -u -v-1d +%Y-%m-%dT%H:%M:%SZ)
  old="2020-01-01T00:00:00Z"
  home="$dir/home/registry/index/index.crates.io-0000000000000000/.cache"
  mkdir -p "$home/se/rd" "$home/ra/nd"
  {
    printf '\3\2\0\0\0etag: "x"\0'
    printf '1.0.0\0{"name":"serde","vers":"1.0.0","pubtime":"%s"}\0' "$old"
    printf '1.0.999\0{"name":"serde","vers":"1.0.999","pubtime":"%s"}\0' "$yesterday"
    printf '1.0.998\0{"name":"serde","vers":"1.0.998"}\0'
  } > "$home/se/rd/serde"
  {
    printf '\3\2\0\0\0etag: "x"\0'
    printf '0.8.0\0{"name":"rand","vers":"0.8.0","pubtime":"%s"}\0' "$old"
    printf '0.9.9\0{"name":"rand","vers":"0.9.9","pubtime":"%s"}\0' "$yesterday"
  } > "$home/ra/nd/rand"
  # Crates whose index lines carry the yank state, for the yanked exemption.
  mkdir -p "$home/gl/ue" "$home/bo/lt" "$home/va/ne" "$home/kn/ot"
  # glue: 0.2.0 is not yanked, 0.2.1 and 0.2.2 are, 0.2.3 is young.
  {
    printf '\3\2\0\0\0etag: "x"\0'
    printf '0.1.0\0{"name":"glue","vers":"0.1.0","deps":[{"name":"vers","req":"^1"}],"yanked":false,"pubtime":"%s"}\0' "$old"
    printf '0.2.0\0{"name":"glue","vers":"0.2.0","yanked":false,"pubtime":"%s"}\0' "$old"
    printf '0.2.1\0{"name":"glue","vers":"0.2.1","yanked":true,"pubtime":"%s"}\0' "$old"
    printf '0.2.2\0{"name":"glue","vers":"0.2.2","yanked":true,"pubtime":"%s"}\0' "$old"
    printf '0.2.3\0{"name":"glue","vers":"0.2.3","yanked":false,"pubtime":"%s"}\0' "$yesterday"
  } > "$home/gl/ue/glue"
  # bolt: every 1.x release older than the young 1.2.0 is yanked; 0.9.0 is another series.
  {
    printf '\3\2\0\0\0etag: "x"\0'
    printf '0.9.0\0{"name":"bolt","vers":"0.9.0","yanked":false,"pubtime":"%s"}\0' "$old"
    printf '1.0.0\0{"name":"bolt","vers":"1.0.0","yanked":true,"pubtime":"%s"}\0' "$old"
    printf '1.1.0-rc.1\0{"name":"bolt","vers":"1.1.0-rc.1","yanked":false,"pubtime":"%s"}\0' "$old"
    printf '1.1.0\0{"name":"bolt","vers":"1.1.0","yanked":true,"pubtime":"%s"}\0' "$old"
    printf '1.2.0\0{"name":"bolt","vers":"1.2.0","yanked":false,"pubtime":"%s"}\0' "$yesterday"
    printf '1.2.1\0{"name":"bolt","vers":"1.2.1","yanked":true,"pubtime":"%s"}\0' "$yesterday"
  } > "$home/bo/lt/bolt"
  # vane: the line of the older release says nothing of its yank state.
  {
    printf '\3\2\0\0\0etag: "x"\0'
    printf '1.0.0\0{"name":"vane","vers":"1.0.0","pubtime":"%s"}\0' "$old"
    printf '1.1.0\0{"name":"vane","vers":"1.1.0","yanked":false,"pubtime":"%s"}\0' "$yesterday"
  } > "$home/va/ne/vane"
  # knot: one young release and nothing older in its series.
  {
    printf '\3\2\0\0\0etag: "x"\0'
    printf '1.4.0\0{"name":"knot","vers":"1.4.0","yanked":false,"pubtime":"%s"}\0' "$old"
    printf '2.0.0\0{"name":"knot","vers":"2.0.0","yanked":false,"pubtime":"%s"}\0' "$yesterday"
  } > "$home/kn/ot/knot"
  # lock <name version>...: a lockfile of registry entries.
  lock() {
    local pair
    for pair in "$@"; do
      printf '[[package]]\nname = "%s"\nversion = "%s"\nsource = "registry+https://github.com/rust-lang/crates.io-index"\n\n' "${pair% *}" "${pair#* }"
    done
    printf '[[package]]\nname = "local"\nversion = "0.1.0"\n'
  }
  # verdict <want> <name> <fragment> <command...>: the exit status and a fragment of the output.
  verdict() {
    local want=$1 name=$2 fragment=$3 out rc
    shift 3
    n=$((n + 1))
    out=$(CARGO_HOME="$dir/home" "$@" 2>&1)
    rc=$?
    if [[ "$want" == pass && $rc -ne 0 ]] || [[ "$want" == fail && $rc -eq 0 ]]; then
      echo "FAIL $name: expected $want, got exit $rc: $out"
      failures=$((failures + 1))
    elif ! grep -qF -- "$fragment" <<< "$out"; then
      echo "FAIL $name: $want as expected, but the output lacks '$fragment': $out"
      failures=$((failures + 1))
    else
      echo "ok   $name ($want)"
    fi
  }
  # with_lock <want> <name> <fragment> <lock args...> [-- check args]: two lock files.
  local base_lock="$dir/base.lock" new_lock="$dir/new.lock"
  lock "serde 1.0.0" "rand 0.8.0" > "$base_lock"
  pair() {
    local want=$1 name=$2 fragment=$3 text=$4
    shift 4
    printf '%s' "$text" > "$new_lock"
    verdict "$want" "$name" "$fragment" bash "$0" --lock "$new_lock" --base-lock "$base_lock" "$@"
  }
  pair pass "the lockfile unchanged" "no registry entry added" "$(lock "serde 1.0.0" "rand 0.8.0")"
  pair fail "an entry published yesterday" "REFUSED  serde 1.0.999" "$(lock "serde 1.0.999" "rand 0.8.0")"
  pair fail "an entry without a publish time" "no publish time" "$(lock "serde 1.0.998" "rand 0.8.0")"
  pair pass "an entry published yesterday, the advisory naming its crate" "admitted serde 1.0.999" "$(lock "serde 1.0.999" "rand 0.8.0")" --advisory RUSTSEC-2026-0042:serde
  pair pass "the same under a GHSA id" "admitted serde 1.0.999" "$(lock "serde 1.0.999" "rand 0.8.0")" --advisory GHSA-abcd-1234-wxyz:serde
  pair fail "an entry published yesterday, the advisory naming another crate" "REFUSED  serde 1.0.999" "$(lock "serde 1.0.999" "rand 0.8.0")" --advisory RUSTSEC-2026-0042:rand
  pair fail "two young entries, the advisory naming one: the other is refused" "REFUSED  rand 0.9.9" "$(lock "serde 1.0.999" "rand 0.9.9")" --advisory RUSTSEC-2026-0042:serde
  pair pass "two young entries, each named by an advisory" "admitted rand 0.9.9" "$(lock "serde 1.0.999" "rand 0.9.9")" --advisory RUSTSEC-2026-0042:serde --advisory RUSTSEC-2026-0043:rand
  pair fail "an advisory that is no id" "--advisory takes" "$(lock "serde 1.0.999" "rand 0.8.0")" --advisory RUSTSEC-0000:serde
  pair fail "an advisory with no crate" "--advisory takes" "$(lock "serde 1.0.999" "rand 0.8.0")" --advisory RUSTSEC-2026-0042

  # The yanked exemption, which the index must confirm.
  pair pass "a young entry whose every older release in its series is yanked, named as yanked" "admitted bolt 1.2.0" "$(lock "serde 1.0.0" "rand 0.8.0" "bolt 1.2.0")" --yanked bolt
  pair fail "a young entry with an older release in its series that is not yanked, named as yanked" "0.2.0 of glue" "$(lock "serde 1.0.0" "rand 0.8.0" "glue 0.2.3")" --yanked glue
  pair fail "a young entry, the yanked exemption naming another crate" "REFUSED  bolt 1.2.0" "$(lock "serde 1.0.0" "rand 0.8.0" "bolt 1.2.0")" --yanked glue
  pair fail "two young entries, the yanked exemption naming one: the other is refused" "REFUSED  serde 1.0.999" "$(lock "serde 1.0.999" "rand 0.8.0" "bolt 1.2.0")" --yanked bolt
  pair fail "a young entry whose index does not say whether an older release is yanked" "cannot be read" "$(lock "serde 1.0.0" "rand 0.8.0" "vane 1.1.0")" --yanked vane
  pair fail "a young entry with no yank state in the index at all" "cannot be read" "$(lock "serde 1.0.999" "rand 0.8.0")" --yanked serde
  pair fail "a young entry that is itself yanked" "itself yanked" "$(lock "serde 1.0.0" "rand 0.8.0" "bolt 1.2.1")" --yanked bolt
  pair fail "a young entry with no older release in its series" "no older release" "$(lock "serde 1.0.0" "rand 0.8.0" "knot 2.0.0")" --yanked knot
  pair fail "a yanked exemption that is no crate name" "--yanked takes" "$(lock "serde 1.0.0" "rand 0.8.0" "bolt 1.2.0")" --yanked 'bolt 1.2.0'
  verdict fail "a young entry named as yanked when the index cannot be read" "no publish time" \
    env CARGO_HOME="$dir/no-home" bash "$0" --lock "$new_lock" --base-lock "$base_lock" --yanked bolt
  # bounded <want> <name> <fragment> <base lock text> <new lock text> [check args]: against another base.
  local other_base="$dir/other-base.lock"
  bounded() {
    local want=$1 name=$2 fragment=$3
    printf '%s' "$4" > "$other_base"
    printf '%s' "$5" > "$new_lock"
    shift 5
    verdict "$want" "$name" "$fragment" bash "$0" --lock "$new_lock" --base-lock "$other_base" "$@"
  }
  bounded pass "every release from the one the base held is yanked, an older one is not" "admitted glue 0.2.3" "$(lock "glue 0.2.1")" "$(lock "glue 0.2.3")" --yanked glue
  bounded fail "the release the base held is not yanked" "0.2.0 of glue" "$(lock "glue 0.2.0")" "$(lock "glue 0.2.3")" --yanked glue
  bounded pass "the base held another series, every older release of the new one is yanked" "admitted bolt 1.2.0" "$(lock "bolt 0.9.0")" "$(lock "bolt 1.2.0")" --yanked bolt
  bounded fail "the base held a newer release in the series" "no older release" "$(lock "bolt 1.2.1")" "$(lock "bolt 1.2.0")" --yanked bolt

  # The --base form, on a throwaway repository with real commit messages.
  local repo="$dir/repo"
  mkdir -p "$repo/fuzz"
  git -C "$repo" init -q -b main
  git -C "$repo" config user.email t@example.invalid
  git -C "$repo" config user.name t
  lock "serde 1.0.0" "rand 0.8.0" > "$repo/Cargo.lock"
  lock "serde 1.0.0" > "$repo/fuzz/Cargo.lock"
  git -C "$repo" add Cargo.lock fuzz/Cargo.lock
  git -C "$repo" commit -q -m base
  # change <name> <root lock text> <fuzz lock text> <commit message>: a commit on the base.
  change() {
    git -C "$repo" checkout -q -B case main
    printf '%s' "$2" > "$repo/Cargo.lock"
    if [[ -n "$3" ]]; then printf '%s' "$3" > "$repo/fuzz/Cargo.lock"; else rm -f "$repo/fuzz/Cargo.lock"; fi
    git -C "$repo" add -A
    git -C "$repo" commit -q --allow-empty -m "$4"
  }
  base() {
    local want=$1 name=$2 fragment=$3
    verdict "$want" "$name" "$fragment" bash "$0" --root "$repo" --base main
  }
  local root_old fuzz_old
  root_old=$(lock "serde 1.0.0" "rand 0.8.0")
  fuzz_old=$(lock "serde 1.0.0")
  change x "$root_old" "$fuzz_old" "nothing"; base pass "no change against the base" "no registry entry added"
  change x "$(lock "serde 1.0.999" "rand 0.8.0")" "$fuzz_old" "bump serde"; base fail "a young entry in the root lock, no trailer" "REFUSED  serde 1.0.999"
  change x "$root_old" "$(lock "serde 1.0.999")" "bump serde in the fuzz lock"; base fail "a young entry in the fuzz lock, no trailer" "REFUSED  serde 1.0.999"
  change x "$root_old" "$(lock "serde 1.0.999")" $'bump serde in the fuzz lock\n\nCooldown-Exempt: RUSTSEC-2026-0042 serde'; base pass "a young entry in the fuzz lock, the trailer naming its crate" "admitted serde 1.0.999"
  change x "$(lock "serde 1.0.999" "rand 0.8.0")" "$fuzz_old" $'bump serde\n\nCooldown-Exempt: RUSTSEC-2026-0042 serde'; base pass "a young entry, the trailer naming its crate" "admitted serde 1.0.999"
  change x "$(lock "serde 1.0.999" "rand 0.9.9")" "$fuzz_old" $'bump serde\n\nCooldown-Exempt: RUSTSEC-2026-0042 serde'; base fail "a trailer for one crate does not admit an unrelated young crate in the same commit" "REFUSED  rand 0.9.9"
  change x "$(lock "serde 1.0.999" "rand 0.8.0")" "$fuzz_old" "fix RUSTSEC-2026-0042 in serde"; base fail "an advisory id in prose" "REFUSED  serde 1.0.999"
  change x "$(lock "serde 1.0.999" "rand 0.8.0")" "$fuzz_old" $'see RUSTSEC-0000-0000\n\nnot a trailer'; base fail "an invented id mentioned in a body" "REFUSED  serde 1.0.999"
  change x "$(lock "serde 1.0.999" "rand 0.8.0")" "$fuzz_old" $'bump serde\n\nCooldown-Exempt: RUSTSEC-2026-0042'; base fail "a trailer with an id and no crate" "REFUSED  serde 1.0.999"
  change x "$(lock "serde 1.0.999" "rand 0.8.0")" "$fuzz_old" $'bump serde\n\nCooldown-Exempt: RUSTSEC-2026-0042 rand'; base fail "a trailer naming an unrelated crate" "REFUSED  serde 1.0.999"
  change x "$(lock "serde 1.0.999" "rand 0.8.0")" "$fuzz_old" $'bump serde\n\nCooldown-Exempt: RUSTSEC-0000 serde'; base fail "a trailer whose id is malformed" "REFUSED  serde 1.0.999"
  change x "$(lock "serde 1.0.999" "rand 0.8.0")" "$fuzz_old" $'bump serde\n\nCooldown-Exempt: RUSTSEC-2026-0042 serde\n\nthe release notes of 1.0.999 follow'; base fail "a trailer that is not in the last paragraph" "REFUSED  serde 1.0.999"
  change x "$(lock "serde 1.0.998" "rand 0.8.0")" "$fuzz_old" "bump serde"; base fail "an entry without a publish time" "no publish time"
  change x "$(lock "serde 1.0.0" "rand 0.8.0")" "$(lock "serde 1.0.0" "rand 0.9.9")" "add rand to the fuzz lock"; base fail "a new young crate only the fuzz lock holds" "REFUSED  rand 0.9.9"
  change x "$(lock "serde 1.0.0" "rand 0.8.0" "bolt 1.2.0")" "$fuzz_old" $'add bolt\n\nCooldown-Exempt: yanked bolt'; base pass "a young entry, the yanked trailer naming its crate, every older release yanked" "admitted bolt 1.2.0"
  change x "$root_old" "$(lock "serde 1.0.0" "bolt 1.2.0")" $'add bolt to the fuzz lock\n\nCooldown-Exempt: yanked bolt'; base pass "the same in the fuzz lock" "admitted bolt 1.2.0"
  change x "$(lock "serde 1.0.0" "rand 0.8.0" "glue 0.2.3")" "$fuzz_old" $'add glue\n\nCooldown-Exempt: yanked glue'; base fail "a young entry, the yanked trailer naming its crate, an older release not yanked" "0.2.0 of glue"
  change x "$(lock "serde 1.0.0" "rand 0.8.0" "bolt 1.2.0")" "$fuzz_old" $'add bolt\n\nCooldown-Exempt: yanked glue'; base fail "a yanked trailer naming an unrelated crate" "REFUSED  bolt 1.2.0"
  change x "$(lock "serde 1.0.0" "rand 0.8.0" "bolt 1.2.0")" "$fuzz_old" $'add bolt\n\nCooldown-Exempt: yanked'; base fail "a yanked trailer with no crate" "REFUSED  bolt 1.2.0"
  change x "$(lock "serde 1.0.0" "rand 0.8.0" "bolt 1.2.0")" "$fuzz_old" "add bolt, whose older releases are yanked"; base fail "the yank named in prose" "REFUSED  bolt 1.2.0"
  change x "$(lock "serde 1.0.0" "rand 0.8.0" "bolt 1.2.0")" "$fuzz_old" $'add bolt\n\nCooldown-Exempt: yanked bolt\n\nmore text'; base fail "a yanked trailer that is not in the last paragraph" "REFUSED  bolt 1.2.0"
  verdict fail "a base that is not a commit" "is not a commit" bash "$0" --root "$repo" --base no-such-ref
  rm -rf -- "${dir:?}"
  echo "$n cases, $failures failed"
  [[ $failures -eq 0 ]]
}

lock_file=""
base_lock=""
base_ref=""
exempt=""
yanked=""
while [[ $# -gt 0 ]]; do
  case "$1" in
    --self-test) self_test; exit $? ;;
    --root) root=$(cd "$2" && pwd) || exit 2; shift 2 ;;
    --lock) lock_file=$2; shift 2 ;;
    --base-lock) base_lock=$2; shift 2 ;;
    --base) base_ref=$2; shift 2 ;;
    --advisory)
      if [[ $2 =~ ^$ADVISORY_ID:([A-Za-z0-9_-]+)$ ]]; then
        exempt+="${BASH_REMATCH[${#BASH_REMATCH[@]} - 1]}"$'\n'
      else
        echo "refused: --advisory takes <advisory id>:<crate>, not $2" >&2
        exit 2
      fi
      shift 2
      ;;
    --yanked)
      if [[ $2 =~ ^[A-Za-z0-9_-]+$ ]]; then
        yanked+="$2"$'\n'
      else
        echo "refused: --yanked takes a crate name, not $2" >&2
        exit 2
      fi
      shift 2
      ;;
    *) echo "unknown argument: $1" >&2; echo "usage: $0 --base <ref> | --lock <file> --base-lock <file> [--advisory <id>:<crate>] [--yanked <crate>] | --self-test" >&2; exit 2 ;;
  esac
done

if [[ -n "$base_ref" ]]; then
  judge_base "$base_ref"
  exit $?
fi

if [[ -z "$lock_file" || -z "$base_lock" ]]; then
  echo "usage: $0 --base <ref> | --lock <file> --base-lock <file> [--advisory <id>:<crate>] [--yanked <crate>] | --self-test" >&2
  exit 2
fi
judge "$lock_file" "$base_lock" "$exempt" "$yanked"
