#!/usr/bin/env python3
"""Fresh Lean 4.19.0 project-only source build, theorem inspection and kernel replay.

Example (with a clean Mathlib v4.19.0 checkout including its .lake cache):
 python3 replay.py --lean /path/to/bin/lean --mathlib /path/to/mathlib \
   --out audit --theorem TriangleGap.diagonal_exact_product_min \
   TriangleModel.lean TriangleCuts.lean TriangleFieldLower.lean TriangleExact.lean

Use a new --out path. Top-level module filenames only; order prerequisites first.
Omit --mathlib for Std-only components. The adjacent Replay.lean is a checker,
never a source of axioms for the candidate. No network or checkout writes.
"""
from pathlib import Path
import argparse, hashlib, json, os, re, subprocess, sys

LEAN_SHA="6caaee842e9495688c1567e78c0e68dbb96942aa"
MATHLIB_SHA="c44e0c8ee63ca166450922a373c7409c5d26b00b"
MANIFEST_SHA="5c6421b650bc87a2427a892a39e5522dc44543ca4ac1bd6e9f08d536c044a752"
sha=lambda data:hashlib.sha256(data).hexdigest()
def require(check, msg):
    if not check: raise SystemExit("FAILED: "+msg)
def git(repo,*args):
    return subprocess.check_output(["git","-C",str(repo),*args],text=True).strip()
def version(repo,ref):
    require(git(repo,"rev-parse","HEAD")==ref,"wrong git ref: "+str(repo))
    require(not git(repo,"diff","--name-only","HEAD","--"),"modified dependencies: "+str(repo))

def no_comments(src):
    # This is only an extra, conservative screen. The logical gate is kernel replay.
    depth=0
    i=0
    out=[]
    while i<len(src):
        if not depth and src.startswith("--",i):
            i=src.find("\n",i)
            if i<0: break
        elif src.startswith("/-",i):
            depth+=1
            out.append(" ")
            i+=2
        elif depth and src.startswith("-/",i):
            depth-=1
            i+=2
        else:
            c=src[i]
            if not depth or c=="\n": out.append(c)
            i+=1
    require(not depth,"unfinished multiline comment")
    return "".join(out)
screen=re.compile(r"\b(sorry|admit|sorryAx|axiom|axioms|unsafe|partial|native_decide|bv_decide|ofReduceBool|ofReduceNat|implemented_by|extern|run_cmd|elab|initialize|builtin_initialize|macro|macro_rules|setEnv|addDecl|addDeclCore|trustCompiler)\b|#(?:eval|run|compile)\b")
name=re.compile(r"[A-Za-z_][A-Za-z0-9_']*")
p=argparse.ArgumentParser(description=__doc__)
p.add_argument("--lean",required=True,type=Path)
p.add_argument("--mathlib",type=Path)
p.add_argument("--out",required=True,type=Path)
p.add_argument("--theorem",action="append",required=True)
p.add_argument("--allow-warnings",action="store_true",help="only if each warning will be inspected manually")
p.add_argument("--sha256",type=Path,help="require exact source filenames and SHA-256 sums from file")
p.add_argument("sources",nargs="+",type=Path)
a=p.parse_args()
lean=a.lean.resolve()
out=a.out.resolve()
require(not out.exists(),"--out must not already exist")
out.mkdir(parents=True)
src=out/"sources"; src.mkdir()
obj=out/"build"; obj.mkdir()
checker=(Path(__file__).resolve().parent/"Replay.lean").read_bytes()
(out/"Replay.lean").write_bytes(checker)
lp=[str(obj)]
summary=out/"audit.log"
def note(msg):
    print(msg,flush=True)
    with summary.open("a",encoding="utf8") as f: print(msg,file=f)
def call(argv,logname):
    env={"PATH":str(lean.parent)+":/usr/bin:/bin","LEAN_PATH":os.pathsep.join(lp),"LANG":"C.UTF-8"}
    f=out/logname
    with f.open("w") as log:
        ret=subprocess.run([lean,*argv],env=env,cwd=src,stdout=log,stderr=subprocess.STDOUT)
    msg=f.read_text()
    if ret.returncode:
        print(msg[-4000:],file=sys.stderr)
        require(False,logname+" exit="+str(ret.returncode))
    return msg
require(call(["--githash"],"githash.log").strip()==LEAN_SHA,"wrong Lean commit")
note(call(["--version"],"version.log").strip())
note("lean-commit "+LEAN_SHA)
note("verifier-sha256 "+sha(checker))
if a.mathlib is not None:
    m=a.mathlib.resolve()
    version(m,MATHLIB_SHA)
    note("mathlib "+MATHLIB_SHA)
    lock=(m/"lake-manifest.json").read_bytes()
    require(sha(lock)==MANIFEST_SHA,"Mathlib lockfile mismatch")
    require((m/"lean-toolchain").read_text().strip()=="leanprover/lean4:v4.19.0","toolchain mismatch")
    for pkg in json.loads(lock)["packages"]:
        q=m/".lake"/"packages"/pkg["name"]
        version(q,pkg["rev"])
        note(pkg["name"]+" "+pkg["rev"])
        lib=q/".lake"/"build"/"lib"/"lean"
        if lib.exists(): lp.append(str(lib))
    lp.append(str(m/".lake"/"build"/"lib"/"lean"))
mods=[]
digests={}
for source in a.sources:
    mod=source.stem
    require(source.suffix==".lean" and name.fullmatch(mod) and mod not in mods,"bad/duplicate module name")
    require(mod not in {"Init","Lean","Std","Mathlib","Replay","PublicStatements"},"reserved module name")
    data=source.read_bytes()
    digests[source.name]=sha(data)
    note("source "+digests[source.name]+"  "+source.name)
    plain=no_comments(data.decode("utf8"))
    plain=re.sub(r"#print\s+axioms\b","",plain)
    for match in screen.finditer(plain):
        require(False,source.name+" blocked token "+match.group())
    (src/source.name).write_bytes(data)
    mods.append(mod)
if a.sha256 is not None:
    expected={}
    for line in a.sha256.read_text().splitlines():
        h,fn=line.split()
        require(fn not in expected,"repeated hash file entry")
        expected[fn]=h
    require(digests==expected,"source hash mismatch")
(out/"SHA256SUMS").write_text("".join(h+"  "+fn+"\n" for fn,h in digests.items()))
note("SOURCE SCREEN passed (including no project axiom/sorry/admit/unsafe/native_decide); fresh LEAN_PATH")
opts=["-j","1","-t","0","-s","131072"]
if not a.allow_warnings: opts.append("-DwarningAsError=true")
for mod in mods:
    log=call([*opts,"-o",str(obj/(mod+".olean")),mod+".lean"],mod+".log")
    note("BUILT "+mod+" warnings="+str(log.count("warning:")))
    if log.strip(): note(log.strip())
rep=call([*opts,"--run",str(out/"Replay.lean"),*mods],"replay.log")
require(rep.splitlines()[-1].startswith("VERIFIED "),"missing final kernel replay verdict")
theorems=set()
for line in rep.splitlines():
    if line.startswith("DECL\t"):
        _,module,kind,c,_=line.split("\t")
        if kind=="theorem": theorems.add(c)
    elif not line.startswith("SKIP-COMPILER-SYMBOL\t"): note(line)
checks="".join("import "+mod+"\n" for mod in mods)+"\nset_option pp.universes true\nset_option pp.funBinderTypes true\nset_option pp.notation false\n"
for n in a.theorem:
    require(all(name.fullmatch(b) for b in n.split(".")) and n in theorems,"missing theorem: "+n)
    checks+="#check @"+n+"\n#print axioms "+n+"\n"
(src/"PublicStatements.lean").write_text(checks)
printed=call([*opts,"PublicStatements.lean"],"statements.log")
for n in a.theorem:
    require("'"+n+"' depends on axioms:" in printed or "'"+n+"' does not depend on any axioms" in printed,
            "missing #print axioms: "+n)
note(printed.strip())
for source in a.sources:
    require(sha(source.read_bytes())==digests[source.name],"source changed during check: "+source.name)
note("PASS: project source build + safe declaration kernel replay + public theorem and axiom checks.")

