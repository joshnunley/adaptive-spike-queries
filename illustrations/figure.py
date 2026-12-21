"""Plot finite simulations against the two optimal asymptotic curves."""
from pathlib import Path
import sys, json
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
import numpy as np
from experiment import limits


def draw(folder):
    runs = json.loads((folder / "curves.json").read_text())["runs"]
    cv = canvas.Canvas(str(folder / "power.pdf"), pagesize=(484,191), invariant=1)
    cv.setTitle("Detecting and estimating a rank-one spike")
    ink, grey, grid = "#162F45", "#435D70", "#D7E2E8"
    teal, blue, red = "#007565", "#3857B3", "#B95014"
    def label(x,y,s,c=ink,n=9,side=0,bold=False):
        cv.setFont("Helvetica-Bold" if bold else "Helvetica",n)
        cv.setFillColor(HexColor(c))
        [cv.drawString,cv.drawRightString,cv.drawCentredString][side](x,y,s)
    def line(x,y,X,Y,c,w=.5):
        cv.setStrokeColor(HexColor(c))
        cv.setLineWidth(w)
        cv.line(x,y,X,Y)
    def dot(x,y,c):
        cv.setFillColor(HexColor("#FFFFFF"))
        cv.setStrokeColor(HexColor(c))
        cv.setLineWidth(1.05)
        cv.circle(x,y,1.8,fill=1)
    def cross(x,y):
        for s in (-1,1):
            line(x-1.8,y-1.8*s,x+1.8,y+1.8*s,red,1.25)
    for i, (e,run) in enumerate(runs.items()):
        end = len(run["power"])
        ox=28+240*i
        def xp(t): return ox+204*(t-1)/(end-1)
        def yp(p): return 48+109*p
        label(ox-22,177, ("A     4,096 dimensions","B     16,777,216 dimensions")[i],ink,10.5,bold=True)
        for p in np.arange(0,1.01,.25):
            line(ox,yp(p),ox+204,yp(p),grid)
            label(ox-4,yp(p)-2.9,("%.2f"%p).lstrip("0"),grey,8,1)
        for tick in ([1,3,6,9,12,15,18],[1,5,10,15,20,25,30])[i]:
            line(xp(tick),45,xp(tick),48,grey)
            label(xp(tick),35,str(tick),grey,8.5,2)
        line(ox,48,ox,157,grey)
        line(ox,48,ox+204,48,grey)
        label(ox+102,21,"Matrix products",grey,9,2)
        ts=np.linspace(1,end,135)
        yy=limits(2**int(e),ts)
        for k,(name,col) in enumerate([("guarded",teal),("success",blue)]):
            path=cv.beginPath()
            path.moveTo(xp(1),yp(yy[0,k]))
            for t,p in zip(ts[1:], yy[1:,k]): path.lineTo(xp(t),yp(p))
            cv.setStrokeColor(HexColor(col))
            cv.setLineWidth(1.5)
            cv.drawPath(path)
            for j,p in enumerate(run[name]): dot(xp(j+1),yp(p),col)
        for j,(old,new) in enumerate(zip(run["power"],run["guarded"])):
            if abs(old-new)>.02: cross(xp(j+1),yp(old))
    for x,col,s in [(23,teal,"Testing power"),(148,blue,"Estimation success")]:
        line(x,7,x+19,7,col,1.6)
        dot(x+9.5,7,col)
        label(x+25,4,s,ink,8.8)
    cross(306,7)
    label(315,4,"Test using only the final score",ink,8.8)
    cv.showPage()
    cv.save()


if __name__ == "__main__":
    draw(Path(sys.argv[1]))
