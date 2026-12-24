/** A chart whose one transition leads to no state, after a character of two UTF-16 units. */
export const BROKEN = `<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="a">
  <state id="a"><!-- \u{1F600} --><transition event="go" target="nowhere"/></state>
</scxml>
`;

const line = BROKEN.split("\n")[1] ?? "";
const character = line.indexOf("nowhere");

/** Where the finding stands: the text `nowhere`, in UTF-16 units. */
export const RANGE = {
  start: { line: 1, character },
  end: { line: 1, character: character + "nowhere".length },
};

export const CODE = "unknown-target";
