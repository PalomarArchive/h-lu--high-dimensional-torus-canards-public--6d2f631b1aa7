"""Build the fixed challenge and proof separately; reject hidden proof holes."""
import hashlib,json,os,re,subprocess,sys,tempfile
from pathlib import Path
ROOT=Path(__file__).resolve().parent
os.chdir(ROOT)
os.environ.setdefault("LEAN_NUM_THREADS","2")
PERMITTED={"propext","Quot.sound","Classical.choice"}
CONFIGS={"Canard11":"theorem_1_1","Passage24":"theorem_2_4","Circuit32":"theorem_3_2"}
def hashes(file):
 for line in Path(file).read_text().splitlines():
  h,p=line.split("  ",1); assert hashlib.sha256(Path(p).read_bytes()).hexdigest()==h,p
def run(*args,capture=False):
 p=subprocess.run(args,check=True,text=True,stdout=subprocess.PIPE if capture else None)
 return p.stdout
def no_comments(s):
    # Lean allows nested block comments; suppress only comment text.
    out=[]; depth=0; i=0
    while i<len(s):
        if s.startswith('/-', i):
            depth+=1; i+=2
        elif depth and s.startswith('-/',i):
            depth-=1; i+=2
        elif depth:
            i+=1
        elif s.startswith('--',i):
            end=s.find('\n',i)
            i=len(s) if end<0 else end
        else:
            out.append(s[i]); i+=1
    assert depth==0
    return ''.join(out)

def check(pkg):
 cfg=json.loads(Path(pkg,"comparator.json").read_text())
 name=f"{pkg}.{CONFIGS[pkg]}"
 assert cfg["theorem_names"]==[name] and set(cfg["permitted_axioms"])==PERMITTED
 assert cfg["challenge_module"]==pkg+".Challenge" and cfg["solution_module"]==pkg+".Solution"
 for path in [Path(pkg,"Solution.lean"),*Path(pkg,"Proof").glob("*.lean")]:
  s=no_comments(path.read_text())
  assert not re.search(r"\b(sorry|admit|sorryAx|axiom|native_decide|ofReduceBool|implemented_by|unsafe)\b",s),path
  assert not re.search(r"\bimport\s+.*\.Challenge\b",s),path
  assert len(path.read_text().splitlines())<=10000,path
 run("lake","build",cfg["challenge_module"],cfg["solution_module"])
 with tempfile.TemporaryDirectory() as tmp:
  file=Path(tmp)/"Audit.lean"
  file.write_text(f"import {cfg['solution_module']}\n#print axioms {name}\n")
  report=run("lake","env","lean",str(file),capture=True)
  print(report,end="")
  m=re.search(r"'"+re.escape(name)+r"' depends on axioms: \[([^]]*)\]",report)
  assert m and set(m.group(1).split(", "))==PERMITTED, report
 print(f"PASS: {name} (exact frozen statement hashes; three standard axioms)")
if __name__=="__main__":
 assert __debug__
 for f in ["CHALLENGES.sha256","FROZEN-STATEMENTS.sha256","LEAN-SOURCES.sha256"]:hashes(f)
 packages=json.loads(Path("lake-manifest.json").read_text())["packages"]
 for p in packages:
  assert re.fullmatch(r"[a-f0-9]{40}",p["rev"])
  assert run("git","-C",str(Path(".lake/packages")/p["name"]),"rev-parse","HEAD",capture=True).strip()==p["rev"],p["name"]
 assert run("git","hash-object","PaperLib/Dynamics/Flow/Fenichel/FiberContraction.lean",capture=True).strip()=="fd8182ddb4cef93715fdf0d69a12d7414b07e38b"
 args=sys.argv[1:] or list(CONFIGS)
 for pkg in args:check(pkg)
