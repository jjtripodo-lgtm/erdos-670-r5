"""Test the release verifier's axiom-report policy against a genuine replay log."""
from os import environ
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import sys

root = Path(__file__).resolve().parent
parser = (root / "verify.sh").read_text().split("python3 -I - <<'PY'\n", 1)[1].split("\nPY\n", 1)[0]
replay = Path(sys.argv[1]).read_text() if len(sys.argv) > 1 else (root / "REPLAY.txt").read_text()
lines = replay.splitlines(keepends=True)
first = next(i for i, line in enumerate(lines) if "depends on axioms" in line)
mutants = {
    "sorryAx": replay.replace("Quot.sound", "sorryAx", 1),
    "unapproved": replay.replace("Quot.sound", "Custom.ax", 1),
    "missing": "".join(lines[:first] + lines[first + 1:]),
    "duplicate": replay + lines[first],
}
with TemporaryDirectory() as directory:
    log = Path(directory, "audit.log")
    environment = dict(environ, PYTHONOPTIMIZE="2")

    def validate(contents):
        log.write_text(contents)
        return run(
            [sys.executable, "-I", "-"],
            cwd=directory,
            input=parser,
            text=True,
            capture_output=True,
            env=environment,
            check=False,
        )

    verified = validate(replay)
    if verified.returncode != 0:
        raise SystemExit(f"Genuine replay rejected: {verified.stderr}")
    print("PASS: genuine 14-declaration axiom log accepted.")
    for label, contents in mutants.items():
        if validate(contents).returncode == 0:
            raise SystemExit(f"Mutant accepted: {label}")
        print(f"PASS: {label} mutant rejected.")
