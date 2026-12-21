"""Check §6 against supplied or freshly generated conditional simulations."""
import json
import math
from pathlib import Path
import sys


def require(ok,message):
    if not ok:
        raise ValueError(message)


def inspect(folder):
    data = json.loads((folder/"curves.json").read_text())
    n = data["n"]
    require(n==30000 and data["seed"]==24681 and data["level"]==.05,"study parameters")
    require(abs(data["strength"]-math.sqrt(2))<1e-14 and
            abs(data["threshold"]-.25)<1e-14, "signal or target")
    require(set(data["runs"])=={"12","24"},"dimensions")
    rates = []
    for exponent,run in data["runs"].items():
        d = 2**int(exponent)
        require(set(run)=={"null","power","guarded_null","guarded","success","mean"},
                "statistic names")
        for name,values in run.items():
            require(len(values)==int(exponent)+6,"date range")
            require(all(0<=v<=1 for v in values),"probability range")
            if name!="mean":
                require(all(abs(v*n-round(v*n))<1e-8 for v in values),"replicate count")
                require(all(math.sqrt(v*(1-v)/n)<.003 for v in values),"standard error")
        for plain,guard in [("null","guarded_null"),("power","guarded")]:
            require(all(a<=b for a,b in zip(run[plain],run[guard])),"discarded evidence")
            require(run[plain][0]==run[guard][0],"first score")
        rates.extend(run["guarded_null"])
        print(d, "dimensions,",len(run["power"]),"dates")
    require([round(min(rates),4),round(max(rates),4)]==[.0470,.0524],"null range")
    small=data["runs"]["12"]
    vals=[small["power"][12],small["power"][17],small["guarded"][17]]
    require([round(x,3) for x in vals]==[.929,.533,.989],"power examples")
    print("Guarded null range",min(rates),max(rates))
    print("Power at 13 and 18, then guarded power at 18",*vals)
    print("Illustrations only. All reported values agree.")


if __name__=="__main__":
    inspect(Path(sys.argv[1]))
