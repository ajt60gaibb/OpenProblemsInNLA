# Nima Sahraneshinsamani
import numpy as np
rng=np.random.default_rng(25)
def tree(depth):
 # 5-ary tree, s=1, edges between successive levels, plus independent edge
 levels=[[0],[]]; links=[]; prev=[0]
 for i in range(1,depth+1):
  a=i%2; cur=list(range(len(levels[a]),len(levels[a])+5*len(prev)))
  levels[a]+=cur
  for j,v in enumerate(cur): links.append((v,prev[j//5])[::1 if a==0 else -1])
  prev=cur
 M=np.zeros(tuple(len(l)+1 for l in levels),bool)
 M[tuple(zip(*links))]=True;M[-1,-1]=True
 return M
def plan(M):
 L=M.copy(); group=[]
 while L.any():
  r=L.sum(1)<=4;c=L.sum(0)<=4
  rows=[(0,i,np.flatnonzero(L[i]),np.flatnonzero(L[i])) for i in np.flatnonzero(r&L.any(1))]
  cols=[(1,j,np.flatnonzero(L[:,j]),np.flatnonzero(L[:,j]&~r)) for j in np.flatnonzero(c&L.any(0))]
  group.append([g for g in rows+cols if len(g[3])])
  L[r]=False;L[:,c]=False
 return group
def trial(A,M,groups,t=9,fine=24):
 B=np.zeros_like(A); D=np.linalg.norm(A[~M])**2
 def regress(batch,t):
  probes=[rng.normal(size=(n,t)) for n in A.shape[::-1]]
  Y=[V@G for V,G in zip([A-B,(A-B).T],probes)]
  for flip,i,J,K in batch:
   val=np.linalg.lstsq(probes[flip][J].T,Y[flip][i],rcond=None)[0]
   (B.T if flip else B)[i,K]+=val[np.searchsorted(J,K)]
 for batch in groups:regress(batch,t)
 X=np.linalg.norm((A-B)[M])**2
 regress(sum(groups,[]),fine)
 return [X/D,np.linalg.norm((A-B)[M])**2/D] if D else [X,np.linalg.norm((A-B)[M])**2]
for depth,N in [(1,500),(2,350),(3,150),(4,24)]:
 M=tree(depth); A=rng.normal(size=M.shape); groups=plan(M)
 print('layers',len(groups),'edges',M.sum(),'on-mask only',trial(A*M,M,groups))
 for noise in [A,A*M+np.outer(np.eye(M.shape[0])[-1],np.eye(M.shape[1])[0])]:
  stats=np.array([trial(noise,M,groups) for _ in range(N)])
  print(N,'coarse/final mean median p95',stats.mean(0),*np.quantile(stats,[.5,.95],axis=0))
for d in [1,4]:
 for t in [d+1,9,24]:
  z=1/np.linalg.svd(rng.normal(size=(4000,t,d)),compute_uv=False)[:,-1];a=np.sort(z)[-201:]
  print('inverse singular',d,t,'mean median p95 Hill',z.mean(),np.median(z),np.quantile(z,.95),1/np.log(a[1:]/a[0]).mean())
