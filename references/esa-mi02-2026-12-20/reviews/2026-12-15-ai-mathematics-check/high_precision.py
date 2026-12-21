"""140-digit checks with exact rational specifications and exact step boundaries."""
import json
import time
from pathlib import Path
import mpmath as m

OUT=Path(__file__).resolve().parent
m.mp.dps=140
stats={}
specs=[]
started=time.monotonic()


def adj(a):return a.transpose_conj()
def herm(a):return (a+adj(a))/2
def fro(a):return m.sqrt(sum(abs(z)**2 for z in a)) if isinstance(a,m.matrix) else abs(a)
def ev(a):return m.eighe(herm(a),eigvals_only=True)
def fn(a,f):
    w,v=m.eighe(herm(a))
    return herm(v*m.diag([f(z) for z in w])*adj(v))
def nonneg(x):
    # Exact kernels are resolved at 115 decimal places, well below the
    # smallest specified positive eigenvalue (1e-60).
    return m.mpf(0) if abs(x)<m.mpf('1e-115') else x
def pw(a,p):return fn(a,lambda x:nonneg(x)**p)
def lm(a):return fn(a,m.log)
def ex(a):return fn(a,m.exp)
def singular(a):return sorted(list(m.svd(a,compute_uv=False)),reverse=True)
def desc(a):return sorted(list(ev(a)),reverse=True)
def initial(a):return [sum(a[:k]) for k in range(1,len(a)+1)]
def rec(name,violation,scale,case):
    v=violation/max(m.mpf(1),scale)
    st=stats.setdefault(name,{'count':0,'max_signed_violation':m.ninf,'case':None})
    st['count']+=1
    if v>st['max_signed_violation']:st['max_signed_violation'],st['case']=v,case
def eq(name,a,b,case):rec(name,fro(a-b),max(fro(a),fro(b)),case)
def le(name,a,b,case):
    aa,bb=list(a),list(b)
    rec(name,max([x-y for x,y in zip(aa,bb)]),max([abs(z) for z in aa+bb]+[m.mpf(1)]),case)
def psd(name,a,case):rec(name,-min(ev(a)),fro(a),case)
def phip(v):return (1+v+m.sqrt(v*(v+4)))/(1-2*v)
def ph(v):
    v=max(m.mpf(0),v)
    x=(v+m.sqrt(v*(v+4)))/2
    return -x-m.mpf(3)/2*m.log1p(-x)-m.mpf(1)/2*m.log1p(x)
def traceph(a):return sum(ph(z) for z in ev(a))
def tr(a):return sum(a[i,i] for i in range(a.rows))
def cayley(n,seed):
    S=m.zeros(n)
    raw=[]
    for i in range(n):
        for j in range(i,n):
            ar=0 if i==j else ((i+1)*(j+2)+seed)%7-3
            ai=((i+2)*(j+1)+2*seed)%5-2
            z=m.mpc(ar,ai)/(n+3)
            S[i,j]=z
            S[j,i]=-m.conj(z)
            raw.append([i,j,ar,ai,n+3])
    I=m.eye(n)
    return (I-S)*(I+S)**-1,raw


def run(n,kind):
    I=m.eye(n)
    ua,ra=cayley(n,2)
    ub,rb=cayley(n,5)
    if kind=='near_singular':
        aa=[m.mpf(10)**(-60+60*m.mpf(i)/max(1,n-1)) for i in range(n)]
        bb=[m.mpf(10)**(-50+50*m.mpf(n-1-i)/max(1,n-1)) for i in range(n)]
    elif kind=='large':
        aa=[m.mpf(10)**(25*m.mpf(i)/max(1,n-1)) for i in range(n)]
        bb=[m.mpf(10)**(20*m.mpf(n-1-i)/max(1,n-1)) for i in range(n)]
    elif kind=='kernel':
        aa=[m.mpf(0) if i%2==0 else m.mpf(i+1)/3 for i in range(n)]
        bb=[m.mpf(0) if i%2 else m.mpf(i+1)/2 for i in range(n)]
    else:
        aa=[m.mpf(2)/3 for _ in range(n)]
        bb=[m.mpf(2)/3 for _ in range(n)]
    A,B=herm(ua*m.diag(aa)*adj(ua)),herm(ub*m.diag(bb)*adj(ub))
    case=[n,kind]
    specs.append({'case':case,'cayley_A':ra,'cayley_B':rb,
                  'eigenvalues_A':[m.nstr(z,145) for z in aa],
                  'eigenvalues_B':[m.nstr(z,145) for z in bb]})
    eq('unitarity_A',adj(ua)*ua,I,case)
    for ts in ('0','1e-30','.499999999999999999999999999999','.5','.500000000000000000000000000001','0.999999999999999999999999999999','1'):
        t=m.mpf(ts);q=max(t,1-t)
        P,Q=pw(A,q),pw(B,q)
        C=(P+Q)/2
        M=(pw(A,t)*pw(B,1-t)+pw(B,t)*pw(A,1-t))/2
        le('main_first',initial(singular(M)),initial(desc(pw(C,1/q))),case+[ts])
        psd('main_second_Loewner',(A+B)/2-pw(C,1/q),case+[ts])
    P,Q=pw(A,m.mpf('.73')),pw(B,m.mpf('.73'))
    C=(P+Q)/2
    for us in ('1e-40','1e-8','1','1e8','1e40'):
        u=m.mpf(us)
        F=(P*(u*I+P)**-1*Q+Q*(u*I+Q)**-1*P)/2
        right=C*C*(u*I+C)**-1
        le('rational_u_KF',initial(singular(F)),initial(desc(right)),case+[us])
        convex=(P*P*(u*I+P)**-1+Q*Q*(u*I+Q)**-1)/2-right
        psd('rational_operator_convex',convex,case+[us])
        eq('rational_split',right,C-u*I+u*u*(u*I+C)**-1,case+[us])
        pp,qq=P/u,Q/u
        eq('rescale_left',F,u*(pp*(I+pp)**-1*qq+qq*(I+qq)**-1*pp)/2,case+[us])
    # The dilation tests the rank-deficient 2n-dimensional identities directly.
    U=m.zeros(2*n,n)
    sp,sq=pw(P,m.mpf('.5')),pw(Q,m.mpf('.5'))
    for i in range(n):
        for j in range(n):U[i,j],U[n+i,j]=sp[i,j]/m.sqrt(2),sq[i,j]/m.sqrt(2)
    D=herm(U*adj(U)); Z=m.diag([1]*n+[-1]*n);J=m.eye(2*n)
    H=J+2*D;R=H**-1;T=herm(D*(J+D)**-1)
    sd=pw(D,m.mpf('.5'))
    L=fn(D,lambda x:m.sqrt(nonneg(x)/(1+2*nonneg(x))))
    hs,hi=pw(H,m.mpf('.5')),pw(H,-m.mpf('.5'))
    psi=herm(2*hs*(H+Z*H*Z)**-1*hs-J)
    X=sd*(J+D+Z*D*Z)**-1*(D-Z*D*Z)*sd
    eq('normal_X_kernel',X,L*psi*L*H,case)
    K=hs*Z*hi;G=-lm(adj(K)*K)/2;V=K*ex(G)
    eq('V_hermitian',V,adj(V),case)
    eq('VGV',V*G*V,-G,case)
    eq('VRV',V*R*V,ex(G)*R*ex(G),case)
    eq('psi_tanh',psi,fn(G,m.tanh),case)
    W=herm(L*fn(psi,abs)*L)
    W0=herm(T*T*(J+T)**-1)
    wx,w0x=desc(W),desc(W0)
    le('phi_majorization',initial([ph(z) for z in wx]),initial([ph(z) for z in w0x]),case)
    h=desc(H)
    le('supporting_line',initial([h[i]*(wx[i]-w0x[i]) for i in range(2*n)]),
       initial([ph(wx[i])-ph(w0x[i]) for i in range(2*n)]),case)
    # Match the derivative by scalar spectral calculus, with exact zero values.
    tx=desc(T)
    eq('matching_scalar_spectrum',m.matrix([phip(nonneg(z)**2/(1+nonneg(z))) for z in tx]),m.matrix(h),case)
    for theta in (m.mpf(0),m.mpf('.5'),1-m.mpf('1e-30')):
        E=fn(G,lambda g:max(abs(m.tanh(g)),theta))
        Wt=herm(L*E*L)
        Bt=fn(T,lambda z:nonneg(z)/(1+nonneg(z))*max(nonneg(z),theta))
        le('raised_trace',[traceph(Wt)],[traceph(Bt)],case+[str(theta)])
        At=theta*L*L
        cutoff=ph(theta*theta/(1+theta))
        left=sum(max(ph(z)-cutoff,0) for z in ev(W))
        mid1=sum(max(ph(z)-cutoff,0) for z in ev(At))+traceph(Wt)-traceph(At)
        mid2=sum(max(ph(z)-cutoff,0) for z in ev(At))+traceph(Bt)-traceph(At)
        right=sum(max(ph(z)-cutoff,0) for z in ev(W0))
        le('positivepart_first',[left],[mid1],case+[str(theta)])
        le('positivepart_second',[mid1],[mid2],case+[str(theta)])
        eq('positivepart_equality',mid2,right,case+[str(theta)])
    print('finished',case,flush=True)


def exact_step_boundary():
    # H=diag(9,1), Z swaps coordinates: G=diag(log(3),-log(3))
    # exactly; rho=4/5. No eigensolver participates in the boundary decision.
    g=m.log(3);G=m.diag([g,-g]);R=m.diag([m.mpf(1)/9,1]);V=m.matrix([[0,1],[1,0]])
    rho=m.mpf(4)/5
    eq('boundary_symmetry',V*R*V,ex(G)*R*ex(G),['exact_boundary'])
    for theta,kept in ((rho-m.mpf('1e-80'),True),(rho,False),(rho+m.mpf('1e-80'),False)):
        bv=rho*(1+rho)/2 if kept else m.mpf(0)
        bG=m.diag([bv,-bv])
        eq('boundary_pairing',2*bv*g,tr(bG*G),[str(theta)])
        le('boundary_lemma3',[tr(bG*(lm(R)+G)).real],[0],[str(theta)])


for nn in (1,2,3,6):
    for kk in ('near_singular','large','kernel','repeated'):run(nn,kk)
exact_step_boundary()
output={'precision_digits':m.mp.dps,'runtime_seconds':time.monotonic()-started,
        'input_specs':specs,'checks':{k:{**v,'max_signed_violation':m.nstr(v['max_signed_violation'],30)} for k,v in stats.items()},
        'kernel_resolution':'abs(eigenvalue)<1e-115 treated as exact zero; smallest genuine input eigenvalue 1e-60'}
(OUT/'high-precision-results.json').write_text(json.dumps(output,indent=2)+'\n')
for k,v in stats.items():print(k,v['count'],m.nstr(v['max_signed_violation'],14),'case',v['case'])
print('runtime_seconds',output['runtime_seconds'])
