"""Combined clean PER kernel rebuild. The separate checked logs in this archive record the actual runs.
Run python rebuild_period_all.py --lean <path-to-Lean-4.37.0-executable>.
This replays expensive finite kernel checks and may take a number of minutes.
"""
import argparse, os, subprocess, tempfile, shutil
from pathlib import Path
MODULES = ['generic/Grid.lean', 'generic/Weights.lean', 'generic/Phases.lean', 'generic/Physical.lean', 'generic/Cover.lean', 'generic/Lower.lean', 'generic/Bridge.lean', 'generic/Normalize.lean', 'generic/RawCover.lean', 'generic/FiniteTemplates.lean', 'generic/Simplex.lean', 'generic/SharpWeights.lean', 'generic/SharpCover.lean', 'generic/SharpStabilization.lean', 'generic/SharpRaw.lean', 'generic/SharpMinimum.lean', 'generic/Audit.lean', 'margin/lean/SimonProbe.lean', 'margin/lean/Dilation.lean', 'margin/lean/Phase.lean', 'margin/lean/Canonical.lean', 'margin/lean/Arithmetic.lean', 'margin/lean/DataDefs.lean', 'margin/lean/CertDefs.lean', 'margin/lean/DataProof.lean', 'margin/lean/CertTable.lean', 'margin/lean/Conditional.lean', 'margin/lean/Complete.lean', 'oriented/lean/Probe99Data.lean', 'oriented/lean/Oriented.lean', 'oriented/lean/OrientedStretch.lean', 'oriented/lean/FastScore.lean', 'oriented/lean/TwoCore.lean', 'oriented/lean/TwoDraft.lean', 'oriented/lean/DataR6.lean', 'oriented/lean/OneLower.lean', 'oriented/lean/CertR6.lean', 'oriented/lean/TwoCert0.lean', 'oriented/lean/TwoCert1.lean', 'oriented/lean/TwoCert2.lean', 'oriented/lean/TwoCert3.lean', 'oriented/lean/TwoOpt.lean', 'oriented/lean/UnifiedR6.lean', 'bridge/FixedBridge.lean', 'bridge/FixedRaw.lean', 'bridge/FixedOptimal.lean']
def main():
    ap=argparse.ArgumentParser();ap.add_argument("--lean",default="lean");a=ap.parse_args()
    exe=shutil.which(a.lean) or str(Path(a.lean).resolve());src=Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory() as temp:
        t=Path(temp);env=dict(os.environ,LEAN_PATH=str(t))
        for rel in MODULES:
            name=Path(rel).name
            shutil.copyfile(src/rel,t/name)
            p=subprocess.run([exe,"-DwarningAsError=true","-o",name.replace(".lean",".olean"),name],env=env,cwd=t)
            print(name,"exit",p.returncode,flush=True)
            if p.returncode:raise SystemExit(p.returncode)
        print("ALL MODULES PASSED")
if __name__=="__main__":main()
