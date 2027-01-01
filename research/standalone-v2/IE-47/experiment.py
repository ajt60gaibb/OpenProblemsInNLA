# Nima Sahraneshinsamani
"""Paired thin QR experiments. Store the same rounded input for every width."""
import numpy as np
from scipy.linalg import solve_triangular
from numpy.linalg import norm
import csv
rng=np.random.default_rng(4701)
u=2.**-24
def frame(m,n):
 q,r=np.linalg.qr(rng.standard_normal((m,n)))
 return q*np.where(r.diagonal()<0,-1.,1.)
def measure(X,w):
 m,n=X.shape
 Q=np.zeros_like(X);R=np.zeros((n,n),'f');B=np.eye(n,dtype='f')
 for i in range(0,n,w):
  j=slice(i,i+w);P=Q[:,:i]
  if i:R[:i,j]=solve_triangular(B[:i,:i],P.T@X[:,j],lower=True,unit_diagonal=True)
  W=X[:,j]-P@R[:i,j]
  Q[:,j],R[j,j]=np.linalg.qr(W)
  B[j,:i]=(P.T@Q[:,j]).T
 q,r,b,x=[a.astype(float) for a in (Q,R,B,X)]
 G=q.T@q-np.eye(n)
 U=G*(np.arange(n)[:,None]//w < np.arange(n)//w)
 return [norm(G,2), norm(U@r,2)/(u*norm(x,2)),norm(x-q@r,2)/(u*norm(x,2)),np.linalg.eigvalsh((b+b.T)/2)[0]]
with open('data/paired.csv','w') as stream:
 out=csv.writer(stream);out.writerow(['rep','power','width','condition','loss','scaled_UR','scaled_residual','coercivity'])
 for rep in range(32):
  L=frame(48,24);R=frame(24,24)
  for j in range(7):
   X=((L*np.geomspace(1,10.**(-j),24))@R.T).astype('f')
   k=np.linalg.cond(X.astype(float))
   for w in [1,2,4,8]:
    out.writerow([rep,j,w,k,*measure(X,w)])
print('32 pairs of bases, 7 spectra, 4 panel widths.')
