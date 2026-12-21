"""Recreate the vector figures. Run with Python 3 and ReportLab."""
from pathlib import Path
from math import sqrt
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
root=Path(__file__).resolve().parent/'figures'
root.mkdir(exist_ok=True)
ink='#142F43'
text='#253D4E'
mute='#496779'
teal='#006A6C'
sea='#E7F5F2'
rust='#904123'
sep='#C6D9DE'
pale='#F0F5F8'
def col(x): return HexColor(x)
def begin(name,title,h):
    global c
    c=canvas.Canvas(str(root/name),pagesize=(490,h),invariant=True)
    c.setTitle(title)
    c.setAuthor('MI-20')
def line(x,y,r,t,color=sep,width=.7):
    c.setStrokeColor(col(color));c.setLineWidth(width);c.line(x,y,r,t)
def word(x,y,s,size=10,color=ink,bold=False,center=False):
    c.setFillColor(col(color))
    c.setFont('Helvetica-Bold' if bold else 'Helvetica',size)
    (c.drawCentredString if center else c.drawString)(x,y,s)
def area(x,y,w,h,fill):
    c.setFillColor(col(fill));c.rect(x,y,w,h,fill=True,stroke=False)
begin('example.pdf','Two rank-one summands, p = 3/2',176)
def px(t):return 43+424*t
def py(r):return 30+(r-.88)*737
def r(t):return sqrt(2+2*t)/((1+t)**1.5+(1-t)**1.5)**(2/3)
area(43,py(1),424,py(1.05)-py(1),sea)
for k in range(6):
    x=px(k/5)
    line(x,30,x,py(1.05),'#DCE7EA')
    word(x,15,format(k/5,'.1f'),9,mute,center=True)
for q in [.90,.95,1,1.05]:
    line(43,py(q),467,py(q),mute if q==1 else sep,.95 if q==1 else .6)
    word(15,py(q)-3,format(q,'.2f'),9,ink if q==1 else mute)
line(43,30,467,30,mute)
word(43,164,'Lee ratio',9,ink,True)
word(255,1,'Inner product of the two unit vectors',9,ink,False,True)
p=c.beginPath()
for i in range(801):
    x=i/800
    (p.lineTo if i else p.moveTo)(px(x),py(r(x)))
c.setStrokeColor(col(teal));c.setLineWidth(2.2);c.drawPath(p)
x=px(.8);y=py(r(.8))
c.setDash(2,2);line(x,30,x,y,rust,.8);c.setDash()
c.setFillColor(col(rust));c.circle(x,y,3.8,stroke=False,fill=True)
word(x-2,164,'t = 0.8',9,rust,True,True)
line(x,y+5,x,158,rust,1)
word(51,py(1)+7,'Ratio above one',9,teal,True)
word(51,py(1)-13,'Ratio below one',9,mute)
c.save()
begin('argument.pdf','Dependencies in the dimension bound',222)
def label(x,y,w,h,a,b,c1=ink,c2=pale):
    area(x,y,w,h,c2);area(x,y,2.4,h,c1)
    word(x+11,y+h-15,a,10,c1,True)
    word(x+11,y+10,b,9,text)
def arrow(x,y,X,Y):
    line(x,y,X,Y,mute,.95)
    c.setFillColor(col(mute));p=c.beginPath();p.moveTo(X,Y)
    for dx in [-3.1,3.1]: p.lineTo(X+dx,Y+5)
    p.close();c.drawPath(p,fill=True,stroke=False)
label(0,177,490,42,'1     Tuples and positive pairs','Match the positive and negative spectra across layers to obtain a common scalar test.')
arrow(245,177,245,162)
label(0,120,490,42,'2     Transfer to blocks','Replace the numerator by a positive trace and control the denominator in both directions.')
line(245,120,245,112,mute,.95);line(119,112,371,112,mute,.95)
arrow(119,112,119,105);arrow(371,112,371,105)
label(0,63,238,42,'3a    Common pencil','Control three traces at one bounded order.',teal,sea)
label(252,63,238,42,'3b    Spectral bands','Convert dimension costs to a trace bound.',teal,sea)
line(119,63,119,55,mute,.95);line(119,55,371,55,mute,.95);line(371,63,371,55,mute,.95);arrow(245,55,245,48)
label(0,3,490,45,'4     Extend the scalar test to every order','Sum over the bands, absorb the error and invert the explicit bound on matrix size.')
c.save()
