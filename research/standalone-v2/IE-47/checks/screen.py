# Nima Sahraneshinsamani
import numpy as np
from scipy.linalg import solve_triangular, block_diag
from numpy.linalg import norm,cond
rng=np.random.default_rng(470)
def haar(a):
 q,r=np.linalg.qr(a); return q*np.where(r.diagonal()<0,-1.,1.)
def probe(x,b):
 x=x.astype('f'); m,n=x.shape
 Q=np.zeros_like(x); R=np.zeros((n,n),'f'); T=np.eye(n,dtype='f')
 for i in range(0,n,b):
  j=slice(i,i+b); q=Q[:,:i]
  if i: R[:i,j]=solve_triangular(T[:i,:i].T,q.T@x[:,j],lower=True,unit_diagonal=True)
  W=x[:,j]-q@R[:i,j]
  Q[:,j],R[j,j]=np.linalg.qr(W)
  T[:i,j]=q.T@Q[:,j]
 Q,R,x=[a.astype(float) for a in (Q,R,x)]
 G=Q.T@Q-np.eye(n)
 U=G*(np.arange(n)[:,None]//b<np.arange(n)//b)
 u=2.**-24; k=cond(x)
 print(n,b,'%.2g %.3g %.3g %.3g %.3g'%(k,norm(G,2)/(u*k),norm(U@R,2)/(u*norm(x,2)),norm(x-Q@R,2)/(u*norm(x,2)),np.linalg.eigvalsh((T+T.T)*.5)[0]))
print('n b cond loss/(uk) UR/(uX) residual/(uX) min sym(T)')
for n in [4,12,24]:
 for k in [1,100,100000]:
  x=haar(rng.normal(size=(2*n,n)))@np.diag(np.geomspace(1,1/k,n))@haar(rng.normal(size=(n,n)))
  for b in [1,2,4]: probe(x,b)
  probe(block_diag(x,np.eye(4)),2)
