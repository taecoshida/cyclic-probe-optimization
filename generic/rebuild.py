"""Clean kernel rebuild for PER-005-D7/D8; use only Lean 4.37.0 / Std."""
import argparse, os, subprocess, tempfile, shutil
from pathlib import Path
MODULES = "Grid Weights Phases Physical Cover Lower Bridge Normalize RawCover FiniteTemplates Simplex SharpWeights SharpCover SharpStabilization SharpRaw SharpMinimum Audit".split()
def main():
    p=argparse.ArgumentParser()
    p.add_argument("--lean",default="lean")
    a=p.parse_args()
    exe=shutil.which(a.lean) or str(Path(a.lean).resolve())
    src=Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory() as tmp, (src/"build.log").open("w",encoding="utf-8") as log:
        t=Path(tmp)
        env=dict(os.environ,LEAN_PATH=str(t))
        ver=subprocess.check_output([exe,"--version"],encoding="utf-8",errors="replace")
        print(ver.strip(),file=log,flush=True)
        for m in MODULES:
            shutil.copyfile(src/(m+".lean"),t/(m+".lean"))
            cmd=[exe,"-DwarningAsError=true","-o",m+".olean",m+".lean"]
            r=subprocess.run(cmd,cwd=t,env=env,capture_output=True,encoding="utf-8",errors="replace")
            line=f"{m}: exit={r.returncode}"
            print(line,flush=True); print(line,file=log,flush=True)
            log.write(r.stdout+r.stderr); log.flush()
            if r.returncode: raise SystemExit(r.returncode)
            if "sorryAx" in (r.stdout+r.stderr): raise SystemExit("sorryAx found")
        print("ALL MODULES PASSED",file=log,flush=True)
if __name__=="__main__":main()
