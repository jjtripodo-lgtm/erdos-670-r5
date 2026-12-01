"""Verify exact Git blob identities of the preserved proof/third-party files."""
from pathlib import Path
from hashlib import sha1
root = Path(__file__).resolve().parent
for line in (root / "SOURCE_GIT_BLOBS.tsv").read_text().splitlines():
    name, expected = line.split("\t")
    data = (root / name).read_bytes()
    actual = sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
    if actual != expected:
        raise SystemExit(f"Source mismatch: {name}")
print("PASS: preserved source blob identities")
