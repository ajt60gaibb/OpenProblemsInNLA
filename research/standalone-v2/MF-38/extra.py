# Nima Sahraneshinsamani
from checks.binary import run,opt,sq,s
import csv
b=s.ones(4,1)
with open('data/normal.csv','w') as f:
 w=csv.writer(f);w.writerow(['case','best','error','distance','tangent'])
 for j in (20,21,22,23,0):
  A=s.diag(1,1+s.Rational(1,2**j),s.Rational(3,2),2) if j else s.diag(1,1,s.Rational(13,8),2)
  Q,T=run(A,b,3,True);z=2*Q*(T.inv()**2)[:,0];y=A.inv()**2*b
  U=s.Matrix.hstack(b,A*b,A*A*b);P=U*(U.T*U).inv()*U.T
  a=opt(A,b,y,3);e=sq(y-z);d=opt(A,b,z,3);h=sq(P*(y-z))
  assert (e<a)==(j==21) and (d>0 if j else d==0)
  if j==21:assert ((y-P*y).dot(z-P*z))>0
  if not j:assert a==0 and e>0
  w.writerow([j or 'ties',*[float(s.sqrt(i)) for i in (a,e,d,h)]])
