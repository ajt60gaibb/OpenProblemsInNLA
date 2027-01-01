# Nima Sahraneshinsamani
# Every Lanczos operation uses binary32, with sequential dot products.
# Inputs have ||b||=2. Projection, inverse powers and optimum use rationals.
import numpy as np
import sympy as s
f=np.float32
def dot(x,y):
 a=f(0)
 for v,w in zip(x,y):a=f(a+f(v*w))
 return a
def col(x):return s.Matrix([s.Rational(float(q)) for q in x])
def run(A,b,k,pre):
 a=np.array(A.tolist(),dtype=f);x=np.array(list(b),dtype=f)
 assert s.Matrix(a.astype(float)).applyfunc(s.Rational)==A and col(x)==b and b.dot(b)==4
 q=x/np.sqrt(dot(x,x));r=np.zeros_like(q);beta=f(0)
 T=s.zeros(k);Q=s.zeros(A.rows,k)
 for j in range(k):
  Q[:,j]=col(q)
  z=np.array([dot(row,q) for row in a],dtype=f)
  w=z-beta*r
  alpha=dot(q,w if pre else z)
  T[j,j]=s.Rational(float(alpha));w=w-alpha*q
  if j+1<k:
   beta=np.sqrt(dot(w,w))
   if beta==0:return None
   T[j,j+1]=T[j+1,j]=s.Rational(float(beta))
   r,q=q,w/beta
 assert T.is_positive_definite
 return Q,T
def sq(x):return x.dot(x)
def opt(A,b,x,k):
 K=s.Matrix.hstack(*[(A**j)*b for j in range(k)])
 U=s.Matrix.hstack(*K.columnspace())
 return sq(x-U*(U.T*U).inv()*U.T*x)
if __name__=='__main__':
 b=s.ones(4,1)
 a=s.diag(1,1+s.Rational(1,2**21),s.Rational(3,2),2)
 O=(s.ones(4)-2*s.eye(4))/2
 C=s.eye(4)*s.Rational(3,2)
 for i in range(3):C[i,i+1]=C[i+1,i]=s.Rational(1,8)
 for name,A in [('cluster',a),('rotated',O*a*O.T),('band',C),('ties',s.diag(1,1,s.Rational(13,8),2))]:
  assert (A-s.eye(4)).is_positive_semidefinite and (2*s.eye(4)-A).is_positive_semidefinite
  for k in (2,3,4,6,9):
   for pre in (True,False):
    pair=run(A,b,k,pre)
    if pair is None:
     print(name,k,pre,'excluded breakdown');continue
    Q,T=pair
    loss=max(abs(v) for v in Q.T*Q-s.eye(k))
    errs=[]
    for p in (1,2,3,5):
     x=A**(-p)*b; y=2*Q*(T**(-p))[:,0]
     best=opt(A,b,x,k);prev=opt(A,b,x,k-1)
     assert best<=prev
     err=sq(x-y)
     # Stronger experimental threshold with absolute term 256u||b||.
     C0=s.Rational(8,5)*2**p
     slack=s.Rational(512,2**24)
     d=err-C0**2*best-slack**2
     assert d<=0 or d**2<=4*C0**2*best*slack**2
     if p==2:errs=[float(s.sqrt(v)) for v in (prev,best,err)]
    print(name,k,pre,'max Gram defect %.4g'%float(loss),'previous best, current best, error',errs)
