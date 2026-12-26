"""Run every script in computations/, three at a time, and save the output in results/."""
import subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def run(path):
    start = time.time()
    done = subprocess.run([sys.executable, str(path)], capture_output=True, text=True, encoding="utf8",
                          cwd=ROOT, env=None)
    if done.returncode == 0:
        (ROOT / "results" / f"{path.stem}.txt").write_text(done.stdout, encoding="utf8", newline="\n")
    else:
        print(done.stdout[-1500:], done.stderr[-1500:])
    return path.stem, done.returncode, time.time() - start


scripts = [p for p in sorted((ROOT / "computations").glob("*.py")) if not p.stem.endswith("_common")]
with ThreadPoolExecutor(3) as pool:
    results = list(pool.map(run, scripts))
for name, code, seconds in results:
    print(f"{'PASS' if code == 0 else 'FAIL'}  {name}  exit {code}  {seconds:.0f} s")
sys.exit(any(code for _, code, _ in results))
