"""Fetch Mathlib artifacts in Leanify CI, including on runners unable to start cache."""
import os
from pathlib import Path
import subprocess
import sys


def fetch():
    env = os.environ.copy()
    # Match lean-action's default mirror and explicit opt-out.
    if not env.setdefault("MATHLIB_CACHE_GET_URL", "https://cache.mathlib.org/mathlib4"):
        del env["MATHLIB_CACHE_GET_URL"]
    env["MATHLIB_NO_CACHE_ON_UPDATE"] = "1"
    with subprocess.Popen(["lake", "exe", "cache", "get"], env=env,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          text=True, errors="replace") as proc:
        launch_failed = False
        for line in proc.stdout:
            print(line, end="", flush=True)
            if ("could not execute external process" in line and
                    "/mathlib/.lake/build/bin/cache'" in line.replace("\\", "/")):
                launch_failed = True
        status = proc.wait()
    if status != 255 or not launch_failed:
        return status

    # Use the same pinned client through Lean. No second native binary or
    # dependency update. Keep errors from the module build and download fatal.
    print("::warning::Mathlib cache executable could not start. Running Cache.Main through Lean.",
          flush=True)
    status = subprocess.run(["lake", "build", "Cache.Main"], env=env).returncode
    if status:
        return status
    root = Path(".lake/packages")
    packages = sorted(p for p in root.iterdir() if p.is_dir())
    env["LEAN_PATH"] = os.pathsep.join(str(p / ".lake/build/lib/lean") for p in packages)
    env["LEAN_SRC_PATH"] = os.pathsep.join([".", *map(str, packages)])
    return subprocess.run(["lean", "--run", str(root / "mathlib/Cache/Main.lean"), "get"],
                          env=env).returncode


if __name__ == "__main__":
    sys.exit(fetch())
