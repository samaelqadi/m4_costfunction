"""Check actual source identity and run the shipped regressions. No graph storage."""
from pathlib import Path
import hashlib, json, sys, os, subprocess
ROOT = Path(__file__).resolve().parent
m = json.loads((ROOT / "RELEASE_MANIFEST.json").read_text(encoding="utf-8"))
for name, expected in m["sha256"].items():
    if hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != expected:
        raise SystemExit(f"RELEASE MISMATCH: {name}")
import m4_costfunction as core
if Path(core.__file__).resolve() != ROOT / "m4_costfunction.py":
    raise SystemExit("WRONG IMPORT PATH")
if core.DEFAULT_MAX_BATCH_BYTES != m["default_max_batch_bytes"]:
    raise SystemExit("WRONG DEFAULT CAPACITY")
print("RELEASE:", m["release"], flush=True)
print("CORE PATH:", core.__file__, flush=True)
print("CLI PATH:", ROOT / "run_costfunction.py", flush=True)
print("CORE SHA256:", m["sha256"]["m4_costfunction.py"], flush=True)
print("CLI SHA256:", m["sha256"]["run_costfunction.py"], flush=True)
print("DEFAULT CAPACITY:", core.DEFAULT_MAX_BATCH_BYTES, "bytes (64 MiB)", flush=True)
print("SOURCE IDENTITY PASSED", flush=True)
if "--identity-only" not in sys.argv:
    env = dict(os.environ, M4_TEST_BACKEND="python")
    subprocess.run([sys.executable,"-m","unittest","-v","test_costfunction"],cwd=ROOT,env=env,check=True)
    print("PYTHON RELEASE REGRESSION PASSED; DAFNY VERIFICATION NOT RUN",flush=True)
