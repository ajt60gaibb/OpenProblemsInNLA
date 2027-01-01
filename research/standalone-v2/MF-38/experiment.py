# Nima Sahraneshinsamani
"""Vary only the separation of two eigenvalues. All norm squares are rational."""
import csv
from checks.binary import run,opt,sq,s
b=s.ones(4,1)
with open('data/cluster.csv','w') as stream:
 w=csv.writer(stream)
 w.writerow(['exponent','gap','best2','best3','output3','gram_defect'])
 for j in range(2,24):
  gap=s.Rational(1,2**j)
  A=s.diag(1,1+gap,s.Rational(3,2),2)
  x=A**(-2)*b
  Q,T=run(A,b,3,True)
  z=list(A.diagonal())
  a=[1/s.prod(l-r for r in z if r!=l) for l in z]
  squared=(sum(1/l for l in z)/s.prod(z))**2/sum(i*i for i in a)
  assert squared==opt(A,b,x,3)
  vals=[opt(A,b,x,2),squared,sq(x-2*Q*(T**(-2))[:,0])]
  w.writerow([j,float(gap),*[float(s.sqrt(v)) for v in vals],float(max(abs(t) for t in Q.T*Q-s.eye(3)))])
print('All 22 rational barycentric and projection checks agree.')
