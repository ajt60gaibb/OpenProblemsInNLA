# Nima Sahraneshinsamani
"""Depth-free Gaussian estimator. An oracle returns the two data arrays."""
import numpy as np
def order(mask):
 m,n=mask.shape
 adj=[set() for _ in range(m+n)]
 for i,j in zip(*np.where(mask)):
  adj[i].add(m+j);adj[m+j].add(i)
 live=set(range(m+n));out=[]
 while live:
  v=min(live,key=lambda i:(len(adj[i]),i));live.remove(v)
  out.append((v,sorted(adj[v])))
  for w in adj[v]:adj[w].remove(v)
 return out
def estimate(mask,oracle,rng,eps,trial_widths=None):
 m,n=mask.shape;plan=order(mask);s=max(len(J) for v,J in plan)
 B=np.zeros((m,n))
 if not s:return B.copy(),B
 widths=trial_widths or (256*s*s,s+2+int(np.ceil(20*s/eps)))
 for step,t in enumerate(widths):
  g=rng.normal(size=(m+n,t));Y,Z=oracle(g[m:],g[:m]);y=np.vstack([Y,Z])
  if step:
   coarse=B.copy()
   y[:m]-=B@g[m:];y[m:]-=B.T@g[:m]
  for v,J in plan:
   if not J:continue
   x=np.linalg.lstsq(g[J].T,y[v],rcond=None)[0]
   for w,c in zip(J,x):
    if v<m:B[v,w-m]+=c
    else:B[w,v-m]+=c
    if not step:y[w]-=g[v]*c
 return coarse,B
if __name__=='__main__':
 rng=np.random.default_rng(2027)
 for n in [5,10,20]:
  for s in [1,2,3]:
   i,j=np.indices((n,n));mask=(abs(i-j)<s) if s>1 else ((j==i)|(j==i+1))
   mask[-1,:]=False
   A=rng.normal(size=mask.shape);D=np.sum(A[~mask]**2)
   oracle=lambda G,H:(A@G,A.T@H)
   stats=[]
   for _ in range(32):
    pair=estimate(mask,oracle,rng,.5)
    stats.append([np.sum((A-B)[mask]**2)/D for B in pair])
   print(n,s,'actual s',max(len(J) for v,J in order(mask)),'mean median p95',np.mean(stats,0),*np.quantile(stats,[.5,.95],axis=0))
   t=max(32*s*s,2560*s)
   first,_=estimate(mask,oracle,rng,.5,(t,4*s+3))
   print("single collection",t,"X/D",np.sum((A-first)[mask]**2)/D)
   A=A*mask
   assert all(np.linalg.norm(A-B)<1e-10 for B in estimate(mask,oracle,rng,.5))
