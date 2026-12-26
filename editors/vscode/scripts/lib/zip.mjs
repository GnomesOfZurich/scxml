// A reader of the zip archives vsce writes: the central directory, and one
// entry's bytes. It takes the two methods vsce uses, stored and deflated.
import { inflateRawSync } from "node:zlib";

const END = Buffer.from([0x50, 0x4b, 0x05, 0x06]);

/**
 * The entries of a zip archive, in the order of its central directory: each
 * with its name, its Unix mode (0 when the archive gives none) and what is
 * needed to read it.
 */
export function entries(zip) {
  const end = zip.lastIndexOf(END);
  if (end < 0) throw new Error("not a zip archive: no end of central directory");
  const found = [];
  let at = zip.readUInt32LE(end + 16);
  for (let left = zip.readUInt16LE(end + 10); left > 0; left -= 1) {
    const nameLength = zip.readUInt16LE(at + 28);
    found.push({
      name: zip.toString("utf8", at + 46, at + 46 + nameLength),
      method: zip.readUInt16LE(at + 10),
      compressedSize: zip.readUInt32LE(at + 20),
      size: zip.readUInt32LE(at + 24),
      mode: zip.readUInt32LE(at + 38) >>> 16,
      offset: zip.readUInt32LE(at + 42),
    });
    at += 46 + nameLength + zip.readUInt16LE(at + 30) + zip.readUInt16LE(at + 32);
  }
  return found;
}

/** The bytes of one entry. */
export function read(zip, entry) {
  const { offset, method, compressedSize, size } = entry;
  if (zip.readUInt32LE(offset) !== 0x04034b50) throw new Error(`${entry.name}: no local header at ${offset}`);
  const start = offset + 30 + zip.readUInt16LE(offset + 26) + zip.readUInt16LE(offset + 28);
  const raw = zip.subarray(start, start + compressedSize);
  let bytes;
  if (method === 0) bytes = raw;
  else if (method === 8) bytes = inflateRawSync(raw);
  else throw new Error(`${entry.name}: compression method ${method} is not stored or deflated`);
  if (bytes.length !== size) throw new Error(`${entry.name}: ${bytes.length} bytes, and the directory says ${size}`);
  return bytes;
}
