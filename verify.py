"""Verify the pinned source tree and rebuild the analytical proof fragments."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
SRC = ROOT / "lean"
LOGS = ROOT / "logs"
CHECKS = ROOT / "checks"
TOOLCHAIN = "leanprover/lean4:v4.33.1"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
SUMMARY = "PASS 15 modules, 204 entries, 204 distinct names, 162 theorem entries"


class BadCheck(Exception):
    pass


def require(ok, message):
    if not ok:
        raise BadCheck(message)


def read(p):
    return p.read_text(encoding="utf8")


def integrity(root=ROOT):
    known = set()
    for row in read(root/"SHA256SUMS").splitlines():
        digest, name = row.split("  ", 1)
        p = root / name
        require(name not in known and ".." not in Path(name).parts and not Path(name).is_absolute(),
                "bad manifest entry " + name)
        require(p.is_file() and not p.is_symlink() and
                hashlib.sha256(p.read_bytes()).hexdigest()==digest, "checksum " + name)
        known.add(name)
    require({"README.md","SCOPE.md","verify.py","REPRODUCE.md","requirements.txt"} <= known,
            "incomplete manifest")
    for d in ["lean","checks","logs","illustrations","examples"]:
        for p in (root/d).iterdir():
            if p.is_file() and p.name != ".DS_Store":
                require(p.relative_to(root).as_posix() in known,"unlisted input "+p.name)
    return len(known)


def inventory(src=SRC):
    order = read(src/"modules.txt").splitlines()
    full = read(src/"full.txt").splitlines()
    require(len(order)==len(set(order))==15 and len(set(order+full))==len(order+full) and
            set(order+full)=={p.stem for p in src.glob("*.lean")}, "module inventory")
    seen = set(order)
    for name in full:
        s = read(src/(name+".lean"))
        require(re.fullmatch("Spike[A-Za-z]+",name) and
                not re.search(r"\b(sorry|axiom|admit|unsafe|native_decide)\b",s),"proof source")
        for imp in re.findall(r"^import (\S+)$",s,re.M):
            require(imp in seen or imp.startswith("Mathlib."),"unknown or later import "+imp)
        seen.add(name)
    listed = re.findall(r"^import (Spike\S+)$",read(CHECKS/"Full.lean"),re.M)
    require(listed==full,"complete proof modules")
    targets = {}
    for name in order:
        require(re.fullmatch("Spike[A-Za-z]+",name),"module path")
        s = read(src/(name+".lean"))
        require(not re.search(r"\b(sorry|axiom|admit|unsafe|native_decide)\b",s),"proof source")
        for imp in re.findall(r"^import (\S+)$",s,re.M):
            require(imp in targets or imp.startswith("Mathlib."),"unknown or later import "+imp)
        targets[name] = re.findall(r"^#print axioms (\S+)$",s,re.M)
    proofs = [p for group in targets.values() for p in group]
    statements = read(CHECKS/"Statements.lean")
    require(len(set(proofs))==len(proofs)==78 and
            re.findall(r"^#check (\S+)$",statements,re.M)==proofs,"theorem list")
    definitions = ["AdaptiveSpike."+n for name in order for n in
                   re.findall(r"^(?:def|inductive) (\w+)",read(src/(name+".lean")),re.M)]
    require(len(set(definitions))==len(definitions)==17 and
            re.findall(r"^#print (\S+)",statements,re.M)==definitions,"definition list")
    for name in order:
        named = ["AdaptiveSpike."+n for n in
                 re.findall(r"^theorem (\w+)",read(src/(name+".lean")),re.M)]
        require(named==targets[name],"missing named result "+name)
    for name in proofs+definitions:
        require("`"+name.split(".")[-1]+"`" in read(ROOT/"SCOPE.md"),"guide reference "+name)
    return targets


def audit(targets, log, inspected):
    lines = iter(log.splitlines())
    for module, names in targets.items():
        require(next(lines,"")=="Checking "+module, "log sequence")
        for name in names:
            match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]",next(lines,""))
            require(match and match[1]==name and set(match[2].split(", ")) <= ALLOWED,
                    "axioms for "+name)
    require(next(lines,None) is None, "trailing output")
    entries = {}
    modules = {}
    for line in inspected.splitlines()[:-1]:
        if line.startswith("MODULE "):
            _,module,n = line.split()
            require(module in targets and module not in modules, "module report")
            modules[module] = int(n)
        else:
            head, deps = line.split(" |",1)
            check,module,kind,name = head.split()
            require(check=="CHECK" and name not in entries and module in modules and
                    kind in {"proof","other"} and set(deps.split())<=ALLOWED, "inspection "+name)
            entries[name]=(module,kind)
            modules[module] -= 1
    require(set(modules)==set(targets) and not any(modules.values()),"incomplete inspection")
    require(len(entries)==204 and sum(k=="proof" for _,k in entries.values())==162
            and inspected.splitlines()[-1]==SUMMARY,"declaration counts")
    for module,names in targets.items():
        for name in names:
            require(entries.get(name)==(module,"proof"), "missing theorem "+name)


def pins(src=SRC):
    require(read(src / "lean-toolchain").strip() == TOOLCHAIN, "Lean pin")
    lock = json.loads(read(src / "lake-manifest.json"))["packages"]
    versions = {p["name"]:p["rev"] for p in lock}
    require(len(versions) == len(lock) == 9 and versions.get("mathlib") == MATHLIB
            and all(re.fullmatch("[0-9a-f]{40}", rev) for rev in versions.values())
            and 'rev = "' + MATHLIB + '"' in read(src / "lakefile.toml"), "dependency pins")
    return versions


def output(cmd, cwd, env):
    return subprocess.check_output(cmd, cwd=str(cwd), env=env,
                                   universal_newlines=True).strip()


def prepare(env, versions):
    path = env.get("MATHLIB_PACKAGES")
    if path:
        packages = Path(path).resolve()
    else:
        packages = SRC / ".lake" / "packages"
        subprocess.check_call(["lake", "+" + TOOLCHAIN, "--keep-toolchain", "exe",
                               "cache", "get"], cwd=str(SRC), env=env)
        require(pins() == versions, "Lake changed the locked revisions")
        integrity()
    version = output(["lean", "+" + TOOLCHAIN, "--version"], SRC, env)
    require("version 4.33.1," in version, "wrong compiler")
    print(version, flush=True)
    libs = []
    for name, rev in sorted(versions.items()):
        repo = packages / name
        lib = repo / ".lake" / "build" / "lib" / "lean"
        require(output(["git", "rev-parse", "HEAD"], repo, env) == rev, "wrong " + name)
        print(name, rev, flush=True)
        if lib.is_dir():
            libs.append(str(lib))
    require((packages / "mathlib/.lake/build/lib/lean/Mathlib").is_dir(), "Mathlib cache missing")
    return libs

def lean(path, env, obj=None):
    command = ["lean", "+" + TOOLCHAIN, "-DwarningAsError=true"]
    if obj is not None:
        command += ["-o", str(obj)]
    p = subprocess.run(command + [path.name], cwd=str(path.parent), env=env,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, universal_newlines=True)
    if p.returncode:
        raise BadCheck(path.name + " failed\n" + p.stdout)
    return p.stdout


def build_full(env, obj):
    """Build the modules of full.txt, each one after the modules that it imports."""
    names = read(SRC/"full.txt").split()
    built = set(read(SRC/"modules.txt").split())
    todo = {n: set(re.findall(r"^import (Spike\w+)$",read(SRC/(n+".lean")),re.M))-built for n in names}
    require(all(m in names for ms in todo.values() for m in ms),"imports of the complete proofs")
    running = {}
    with ThreadPoolExecutor(max_workers=min(8,os.cpu_count() or 1)) as pool:
        while todo or running:
            for n in [n for n in todo if not todo[n]]:
                del todo[n]
                running[pool.submit(lean,SRC/(n+".lean"),env,obj/(n+".olean"))] = n
            require(running,"circular imports")
            for job in wait(running,return_when=FIRST_COMPLETED).done:
                n = running.pop(job)
                require(not job.result(),"output of "+n)
                print("Checked",n,flush=True)
                for ms in todo.values():
                    ms.discard(n)


def self_test(env, scratch, targets, direct, inspection):
    def rejects(label, fun, expected):
        try:
            fun()
        except BadCheck as err:
            require(expected in str(err),label+" unexpected failure "+str(err)[:250])
            print("Rejected",label,flush=True)
        else:
            raise BadCheck("accepted "+label)
    p = scratch/"mutant"
    p.mkdir()
    for sub in ["lean","checks","logs","illustrations","examples"]:
        shutil.copytree(ROOT/sub,p/sub,ignore=shutil.ignore_patterns(".lake","__pycache__"))
    for path in ROOT.iterdir():
        if path.is_file():
            shutil.copy2(path,p/path.name)
    integrity(p)
    f = p/"lean"/"SpikeEnergy.lean"
    f.write_bytes(f.read_bytes()+b"\n")
    rejects("source change",lambda:integrity(p),"checksum lean/SpikeEnergy.lean")
    f = p/"lean"/"lake-manifest.json"
    f.write_text(read(f).replace(MATHLIB,"0"*40))
    rejects("dependency drift",lambda:pins(p/"lean"),"dependency pins")
    rejects("missing axiom report",lambda:audit(targets,re.sub(r"^\x27[^\n]+\n","",direct,count=1,flags=re.M),inspection),"axioms for")
    rejects("unexpected axiom",lambda:audit(targets,direct.replace("propext","sorryAx",1),inspection),
            "axioms for")
    rejects("missing module",lambda:audit(targets,direct,inspection.replace("MODULE SpikeEnergy",
              "MODULE Gone",1)),"module report")
    # Separate, temporary Lean fixtures. The inspector must catch even unused project axioms.
    fixture = scratch/"fixture"
    fixture.mkdir()
    bad = fixture/"Fault.lean"
    for label,body,needle in [("placeholder","theorem incomplete : True := by sorry","sorry"),
                              ("wrong proof","theorem broken : False := True.intro","mismatch")]:
        bad.write_text(body+"\n")
        rejects(label,lambda:lean(bad,env),needle)
    bad.write_text("axiom unproved : True\n")
    lean(bad,env,fixture/"Fault.olean")
    check = fixture/"Inspect.lean"
    inspector = read(CHECKS/"Inspect.lean")
    check.write_text("import Fault\nimport Lean.Elab.Command\nimport Lean.Util.CollectAxioms\nopen Lean\n"+
                     inspector[inspector.index("set_option"):inspector.index("  let wanted")]+
                     "  let wanted : Std.HashSet Name := Std.HashSet.ofList ["+chr(96)+"Fault]\n"+
                     inspector[inspector.index("  let allowed"):].replace("15","1"))
    local = dict(env,LEAN_PATH=str(fixture)+os.pathsep+env["LEAN_PATH"])
    rejects("unused axiom",lambda:lean(check,local),"Project axiom")
    print("All 8 negative tests passed.",flush=True)


def run(args):
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONUTF8="1",
               OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1", MKL_NUM_THREADS="1")
    env.pop("PYTHONOPTIMIZE",None)
    env.pop("LEAN_PATH",None)
    env.pop("LEAN_SRC_PATH",None)
    print("Files verified",integrity(),flush=True)
    versions = pins()
    targets = inventory()
    direct, inspection, types = (read(LOGS/(k+".log")) for k in ("lean","inspection","statements"))
    audit(targets,direct,inspection)
    subprocess.check_call([sys.executable,str(ROOT/"illustrations"/"report.py"),str(ROOT/"examples")],env=env)
    if args.audit:
        print("Saved evidence only. No Lean run.")
        return
    libs = prepare(env,versions)
    with tempfile.TemporaryDirectory(prefix="spike-") as tmp:
        scratch = Path(tmp)
        obj = scratch/"objects"
        obj.mkdir()
        env["LEAN_PATH"] = os.pathsep.join([str(obj)]+libs)
        self_test(env,scratch,targets,direct,inspection)
        log = ""
        for name in targets:
            print("Checking",name,flush=True)
            log += "Checking "+name+"\n"+lean(SRC/(name+".lean"),env,obj/(name+".olean"))
        new = lean(CHECKS/"Inspect.lean",env)
        audit(targets,log,new)
        require(log==direct and new==inspection, "fresh proof reports differ")
        require(lean(CHECKS/"Statements.lean",env).split()==types.split(), "statement display differs")
        build_full(env,obj)
        report = lean(CHECKS/"Full.lean",env)
        if args.show:
            print(report)
        else:
            require(report.split()==read(LOGS/"full.log").split(),"report on the complete proofs")
        print(SUMMARY,flush=True)
        print(report.splitlines()[0],flush=True)
        print("78 theorem types and axiom reports, 17 definition or inductive displays.",flush=True)
    if args.reproduce:
        out = Path(args.reproduce).resolve()
        out.mkdir(parents=True,exist_ok=False)
        for name,argv in [("check",[]),("experiment",[out]),("figure",[out]),("report",[out])]:
            subprocess.check_call([sys.executable,"-u",name+".py",*map(str,argv)],
                                  cwd=ROOT/"illustrations",env=env)
        for path in sorted(out.iterdir()):
            print(hashlib.sha256(path.read_bytes()).hexdigest(),path.name)


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--audit",action="store_true",help="check only saved evidence")
    modes.add_argument("--reproduce",metavar="NEW_DIR",help="also regenerate all illustrations")
    parser.add_argument("--show",action="store_true",help="print the report on the complete proofs")
    try:
        run(parser.parse_args())
    except (BadCheck,ValueError,OSError,subprocess.CalledProcessError,KeyError) as error:
        sys.exit("FAIL "+str(error))
