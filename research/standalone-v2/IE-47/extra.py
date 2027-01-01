# Nima Sahraneshinsamani
"""Scalar arithmetic in base two with adjustable precision. No BLAS kernels."""
import mpmath as mp
import csv
def dot(x,y):
 s=mp.mpf(0)
 for a,b in zip(x,y): s+=a*b
 return s
def sub(x,Q,r):
 return [a-dot(row,r) for a,row in zip(x,zip(*Q))] if Q else x[:]
def house(cols):
 R=[x[:] for x in cols];vectors=[]
 for i,x in enumerate(R):
  v=x[i:];a=mp.sqrt(dot(v,v))
  if not a: vectors.append(None);continue
  if v[0]<0:a=-a
  v[0]+=a;vectors.append(v)
  x[i:]=[-a]+[mp.mpf(0)]*(len(v)-1)
  for y in R[i+1:]:apply(y,i,v)
 Q=[[mp.mpf(i==j) for i in range(len(cols[0]))] for j in range(len(cols))]
 for i in reversed(range(len(cols))):
  if vectors[i]:
   for y in Q:apply(y,i,vectors[i])
 return Q,[x[:len(cols)] for x in R]
def apply(y,i,v):
 c=2*dot(v,y[i:])/dot(v,v)
 y[i:]=[a-c*b for a,b in zip(y[i:],v)]
def run(bits):
 with mp.workprec(bits):
  Q=[];R=[];B=[]
  X=[[mp.mpf((i==j)*32+((3*i+7*j+2)%9)-4)/32 for i in range(8)] for j in range(6)]
  for w in [1,3,2]:
   W=[];rows=[]
   for x in X[len(Q):len(Q)+w]:
    r=[]
    for q,b in zip(Q,B):
     h=dot(q,x)
     for a,y in zip(b,r):h-=a*y
     r.append(h)
    rows.append(r);W.append(sub(x,Q,r))
   P,D=house(W)
   for a,d in zip(rows,D):R.append(a+d+[mp.mpf(0)]*(6-len(a)-w))
   for j,q in enumerate(P):B.append([dot(q,p) for p in Q]+[mp.mpf(0)]*j)
   Q+=P
  Z,L=house([X[0],[mp.mpf(0)]*8])
  assert L[1]==[0,0]
 with mp.workprec(240):
  X,Q,R=[mp.matrix(a).T for a in (X,Q,R)]
  assert mp.norm(X-mp.eye(8)[:,:6])<1
  loss=mp.norm(Q.T*Q-mp.eye(6));res=mp.norm(Q*R-X)/mp.norm(X)
  assert mp.norm(mp.matrix(Z)*mp.matrix(Z).T-mp.eye(2))<100*mp.power(2,-bits)
  assert max(loss,res)<100*mp.power(2,-bits)
  return [bits,float(loss),float(res)]
with open('data/scalar.csv','w') as f:
 w=csv.writer(f);w.writerow(['bits','gram_F','relative_residual_F'])
 for b in (24,53,96,160):w.writerow(run(b))
