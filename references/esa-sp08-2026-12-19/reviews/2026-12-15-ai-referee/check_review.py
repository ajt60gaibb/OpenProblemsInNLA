#!/usr/bin/env python3
"""Independent algebra and numerical checks of the frozen SP-08 all-order draft.

No author scripts are imported. All randomness uses the printed seed. Floating
point tests are sanity checks, not exact certificates or substitutes for review.
"""
from pathlib import Path
import hashlib
import itertools
import math
import platform
import numpy as np
import sympy as S

SEED = 20261215
rng = np.random.default_rng(SEED)
print('Python', platform.python_version(), 'NumPy', np.__version__, 'SymPy', S.__version__)
print('seed', SEED, 'arithmetic: symbolic rationals and float64 eigvalsh/linear solve')
source = Path(__file__).resolve().parent.parent / 'sp08-structural'
for name in ['all-orders.tex', 'negative-all.tex', 'positive-all.tex', 'all-orders.pdf']:
    print('SHA256', name, hashlib.sha256((source / name).read_bytes()).hexdigest())

exact_count = 0
def exact(name, expr):
    global exact_count
    val = S.factor(expr)
    if val != 0:
        raise AssertionError((name, val))
    exact_count += 1
    print('exact identity:', name)

g, x, z, b, p, v, B, N, m, eta = S.symbols('g x z b p v B N m eta')
beta = 2-g
c = 2+g
a = g-1
H0 = S.Matrix([[1,1,0,1],[1,1,0,0],[0,0,1,0],[1,0,0,0]])
H1 = S.Matrix([[1,1,0,1],[1,1,0,0],[0,0,1,1],[1,0,1,0]])
P = []
for j,H in enumerate([H0,H1]):
    expected_h = ((x-1)*(x**3-2*x**2-x+1) if j == 0
                  else x**4-3*x**3+4*x-1)
    exact(f'negative H_{j} characteristic polynomial', H.charpoly(x).as_expr()-expected_h)
    poly = S.factor((beta*x*S.eye(4) - S.ones(4) + beta*H).det()/beta**3)
    D = 2*x**4+2*x**3-3*x**2-2*x
    expected = D+g*(-x**4-3*x**3+(-x**2+2*x if j==0 else 4*x)+1)
    exact(f'negative T_{j} characteristic polynomial',poly-expected)
    P.append(poly)
u0,v0 = 2*g/5,S.Rational(11,20)
u1,v1 = g*(1+g)/2,S.Rational(1,2)-g/5
exact('negative P0(u0)',P[0].subs(x,u0)-g*(125+200*g-20*g**2-88*g**3-16*g**4)/625)
exact('negative P0(-v0)',P[0].subs(x,-v0)-(6842+819*g)/160000)
exact('negative P1(u1)',P[1].subs(x,u1)-g**2*(1-g)*(g**6+3*g**5+7*g**4+13*g**3+12*g**2+16*g+4)/16)
exact('negative P1(-v1)',P[1].subs(x,-v1)-(1250-3875*g+3300*g**2+1040*g**3-48*g**4-16*g**5)/10000)
f0=(142-155*g+78*g**2-64*g**3)/400
f1=(250-967*g+655*g**2+710*g**3-250*g**5)/1000
exact('negative mixed margin z=0',beta*(u0**2+v0**2)+g*S.Rational(29,100)-c*(1+g)/8-f0)
exact('negative mixed margin z=1',beta*(u1**2+v1**2)+g*S.Rational(29,500)-c*(1+g)/8-f1)
f1num=1000*f1
exact('negative quartic tangent',f1num.subs(g,S.Rational(9,20))+S.diff(f1num,g).subs(g,S.Rational(9,20))*(g-S.Rational(9,20))-(8215*g+20537)/3200)

d,delta,u=S.symbols('d delta u')
omega=S.Rational(4,9)
A0=2*omega*(1-(d+2*delta)*u)+omega*u**2*(d**2+2*d*delta)
E0=(1-g)/2+g*(S.Rational(3,8)+d/2+d**2/2+(delta-d)**2+A0)+omega*u**2*(beta/4-c/8)-c*(1+g-g*d*u)/8
Eend=E0.subs({g:1,u:S.Rational(5,8)})
exact('negative final completed square',Eend-(delta-(119*d+80)/144)**2-(20543*d**2-15332*d+3806)/20736)
print('exact negative final discriminant',S.discriminant(20543*d**2-15332*d+3806,d))
negcase=beta/4-c*(1+g)/8+2*g*omega+u**2*(omega*(beta/4-c/8)-4*g*omega**2)
exact('negative d<0 endpoint',negcase.subs({g:1,u:S.Rational(5,8)})-S.Rational(607,10368))

# Trace identities for the three-group join, without square roots.
arr=S.Matrix([[1,1,a],[1,a,1],[a,1,a]])
weighted=arr*S.diag(B,p,v)
poly=weighted.charpoly(z).as_expr()
t=B+a*(p+v)
e2=-beta*B*(p+v)+beta*g*v*(B-p)
exact('join characteristic coefficients',poly-(z**3-t*z**2+e2*z+g*beta**2*B*p*v))
spread2=(t-beta*m)**2-4*(e2-beta*m*(t-beta*m))
deficit=(4*(B+p+v)**2/c-spread2)/beta
holden1=c*(p+v-(B+p+v)/c)**2+4*g*v*(B-p)-2*t*m+3*beta*m**2
holden2=c*((1-g)*(p+v-(B+p+v)/c)**2+g*(p-(B+p+v)/c)**2)+beta*g*v**2+2*t*(g*v-m)+3*beta*m**2
exact('Holden first equality',deficit-holden1)
exact('Holden second equality',holden1-holden2)
exact('Holden negative trace alternative',holden1-c*(B-(B+p+v)/c)**2-(g*((2*v-(p+v-B))**2+2*B*(p+v-B))-2*t*m+3*beta*m**2))
exact('Holden positive expansion',holden1-(c*(p-a*v-(B+p+v)/c)**2+g*(beta-c*a)*v**2+2*t*(g*v-m)+3*beta*m**2))
h0=beta*g*v
minor=z**2-(B+a*v)*z+a*beta*B*v
exact('Holden evaluation at h0',poly.subs(z,h0)-h0*(minor.subs(z,h0)-beta*g**2*p*v))

# Two-clique identity: eliminate N using the middle eigenvalue's secular equation.
U,V=S.symbols('U V',positive=True)
Nm=p+B+g*m+m**2/(p-m)+m**2/(B-m)
Dfirst=c*(p+B-m-N/c)**2+2*g*(p**2+B**2-(p+B-m)**2)+2*beta*m**2
Dlast=c*(p-N/c)**2+2*m**2*(1-(B-m)/(p-m))+2*(beta-1)*(p-m)*(B-m)+g*(B-m)**2
Dtarget=c*((p-m)*(p-N/c)**2+(B-m)*(B-N/c)**2)/(p+B-2*m)+beta*(p-m)*(B-m)
exact('two-clique second equality', (Dfirst-Dlast).subs(N,Nm))
exact('two-clique weighted identity',(Dfirst-Dtarget).subs(N,Nm))

# Negative master inequality: perform the stated elimination and square completion.
rho,tau,W,h=S.symbols('rho tau W h')
M=1+g-g*d/p
alpha=2*g*(1-d/p)/M
G=(1-d/p)*(1+g*d/p)/M
Bexpr=beta*tau/2+g*(d**2+rho)/2-g*d*delta+g*G*delta**2
Lbound=(-g*(p-d)*c*h*delta+g*(p-d)*(c-1)*delta**2-g*p*d*delta+g*p*(d**2+rho)/2+g*p*W+p*beta*tau/2)/(p*M)
exact('negative master square',c*h**2+4*Lbound-c*(h-alpha*delta)**2-4*(Bexpr+g*W)/M)
ll,qq,zz,tt=S.symbols('l q z t')
uu=ll-N/beta+p+delta
trace2=N**2/beta**2-g*(tt+(p+delta)**2)/beta-tau
product=beta*(p+ll)*(p-uu)
# Reduce using l^2+u^2 = trace2 and l-u = N/beta-p-delta.
relation=S.Poly(ll**2+uu**2-trace2,ll)
claimed=(g*tt+beta*tau)/2+p**2+g*p*delta+delta**2-N*delta
exact('negative product identity',S.rem(S.Poly(product-claimed,ll),relation).as_expr())

# Finite word exchange, for BOTH orders, as formal rational identities.
aa,bb,uu,vv,T,k=S.symbols('aa bb uu vv T k')
for eps in [1,-1]:
    w=S.symbols('w')
    Da=1/(1+w*aa); Db=1/(1+w*bb)
    La=Da-w*uu; Lb=Db-w*vv
    Ya=1/La+w*(T-aa-uu); Yb=1/Lb+w*(T-bb-vv)
    r0=(bb+vv-aa-uu)/(bb-aa)
    exact(f'word subtraction eps={eps}',La*Lb*(Yb-Ya)-w*(bb-aa)*((1-La*Lb)*r0-(1-Da*Db)))
    H=(uu*(1+w*aa)+vv*(1+w*bb)-w*uu*vv*(1+w*aa)*(1+w*bb))/(aa+bb+w*aa*bb)
    exact(f'word H formula eps={eps}',(1-La*Lb)/(1-Da*Db)-1-H)
    Z=(aa+bb)*(1+eps*(1-eta)*aa)*(1+eps*(1-eta)*bb)-eps*eta*(1-eta)*aa**2*bb**2-aa**2/vv-bb**2/uu
    exact(f'word crossing numerator eps={eps}',eps*(H.subs(w,-eps*eta)-H.subs(w,eps))*(aa+bb-eps*eta*aa*bb)*(aa+bb+eps*aa*bb)-(1+eta)*uu*vv*Z)
exact('UIU replacement comparison',(aa**2+bb**2)*(1/aa-k)-(aa+bb)*(1-k*aa)*(1-k*bb)-(1-k*aa)*(bb*(bb-aa)/aa+k*bb*(aa+bb)))
C=1+k*aa
exact('IUI replacement comparison',(aa**2+bb**2)*C**2/aa+aa**2*(bb-aa)-(aa+bb)*C*(1+k*bb)-(bb-aa)*(C*(bb/aa-k*aa)+aa**2))

# Extension estimate coefficient expansion and final positive polynomial.
xx,yy,XX,YY=S.symbols('xx yy XX YY')
k=1-eta
Cx=1+k*xx; Cy=1+k*yy
D=(2+xx)*Cx*(1-eta*xx)+xx*(1+xx)
exact('extension D-C squared',D-Cx**2-Cx-xx*(1+xx)*k*(1-eta*xx))
minusZ=xx**2*YY+yy**2*XX-(xx+yy)*Cx*Cy+eta*k*xx**2*yy**2
expansion=xx**2*(YY-XX)+2*xx*(D-Cx**2)+eta*k*xx**4+(3+4*k*xx+k**2*xx**2)*(yy-xx)+(D/xx-k*Cx+eta*k*xx**2)*(yy-xx)**2
expdiff=S.factor((minusZ-expansion).subs(XX,D/xx))
print('extension expansion remainder at X=D/x:',expdiff)
assert expdiff == 0
af=S.symbols('a')
bf=1-af; gf=1+af; cf=3+af
fullbound=gf*(bf-cf*af)+2*gf*(2+3*af)/5*(S.Rational(2,3)+gf)-bf*gf**2/3-cf/4
exact('full join final polynomial',fullbound-(32*af**3-40*af**2+33*af+75)/60)

# Exceptional scalar algebra, and the last interpolation identity.
rr=S.symbols('r')
exact('exceptional quadratic at 11/7',(S.Rational(11,7)**2*(1+rr-rr**2)-(2+3*rr)*(S.Rational(11,7)-rr))-(26*rr**2-12*rr-33)/49)
nn=S.symbols('n',positive=True)
lastdiff=(1-2/nn)/2+1/(2*(nn-1)**2)-nn/(nn+1)*S.Rational(3,8)
xx=S.symbols('X')
exact('exceptional final integer polynomial',(8*nn*(nn+1)*(nn-1)**2*lastdiff).subs(nn,xx+3)-(xx**4+6*xx**3+5*xx**2-8*xx+4))
lam,R,Ast,be=S.symbols('lam R Ast beta')
exact('last beta interpolation',(1-lam-be)*R-(1-be*Ast)/4-((1-be*Ast)*((1-lam)*R-S.Rational(1,4))+be*Ast*R*(1-lam-1/Ast)))
print('exact identities checked:',exact_count)

def record_min(name, rows):
    best=min(rows,key=lambda row:row[0])
    print(name, 'minimum/inputs', repr(best))
    assert best[0] > -1e-10, (name,best)

# Cheap continuous inequalities, sampled including parameter boundary values.
gs=np.linspace(0,1,1001)
record_min('negative mixed z=0 margin',[(float(f0.subs(g,float(q))),float(q)) for q in gs])
record_min('negative mixed z=1 margin',[(float(f1.subs(g,float(q))),float(q)) for q in gs])
record_min('negative final d quadratic',[(float((20543*q*q-15332*q+3806)/20736),float(q)) for q in np.linspace(0,.5,10001)])
record_min('full join final margin',[(float((32*q**3-40*q*q+33*q+75)/60),float(q)) for q in gs])
record_min('vertex C coefficient margin',[(float((2/3)/(1+2*q/3)-(5/8-q/4)),float(q)) for q in gs])
record_min('exceptional scalar n,beta margin',[(float((1-2*q/n)/2+q/(2*(n-1)**2)-n/(n+1)*(4-q)/8),n,float(q)) for n in range(3,501) for q in [0.,1.]])

def matrix_word(bits,masses):
    D=np.zeros((len(bits),len(bits)))
    for i,bit in enumerate(bits):
        if bit:
            D[i,:i+1]=1
            D[:i+1,i]=1
    roots=np.sqrt(masses)
    return D*roots[:,None]*roots[None,:],roots

def values(D,root,eta):
    ident=np.eye(len(root))
    # Use solves, not spectral expansion, for an independent evaluation.
    G=float(root @ np.linalg.solve(ident-D,D@root))
    K=float(root @ np.linalg.solve(ident+eta*D,D@root))
    return G,K

def clique_mass(G):
    return 2*G/(G+math.sqrt(G*G+4*G))

def join_v(T,G):
    # Rationalized smaller root of the fixed-total-mass quadratic.
    A=G+1+T
    Bq=G*(1+T)+T*(2+T)
    discriminant=Bq*Bq-4*A*G
    assert discriminant>=-1e-10
    return 2*G/(Bq+math.sqrt(max(0.,discriminant)))

def join_values(B,v,eta):
    G=v*(B*(2+B)+v*(1+B))/(1-v*(1+B))
    K=v*(B*(2-eta*B)+v*(1-eta*B))/(1+eta*v*(1-eta*B))
    return G,K

# Random weighted words: full lemma conclusion, independent direct resolvents.
word_worst=(-math.inf,None)
word_max_error=0.
for trial in range(8000):
    length=int(rng.integers(3,16))
    bits=rng.integers(0,2,length).tolist()
    if not any(bits): bits[-1]=1
    masses=rng.uniform(.02,1,length)
    D,root=matrix_word(bits,masses)
    radius=float(np.linalg.eigvalsh(D)[-1])
    scale=float(rng.uniform(.05,.98))/radius
    masses*=scale
    D,root=matrix_word(bits,masses)
    T0=float(sum(masses))
    et=float(rng.uniform(.005,min(.99,.99/T0)))
    G,K=values(D,root,et)
    b0=clique_mass(G)
    vv0=join_v(T0,G)
    _,Kjoin=join_values(T0-vv0,vv0,et)
    Kclique=b0*b0/(1+et*b0)
    residual=min(Kclique,Kjoin)-K
    if residual>word_worst[0]: word_worst=(residual,(trial,bits,masses.tolist(),et,G,K,Kclique,Kjoin))
    assert residual<1e-9,(trial,residual)
print('weighted word replacement: 8000 trials, maximum violation',repr(word_worst))

# Extension formula: choose a feasible join beating its clique, then extend B.
ext_min=(math.inf,None)
slope_error=0.
accepted=0
for trial in range(20000):
    et=float(rng.uniform(.001,.99))
    x0=float(rng.uniform(2/3,.98/et))
    bmax=min(.9999,x0/(1+(1-et)*x0))
    b0=float(rng.uniform(.001,bmax))
    G=b0*b0/(1-b0)
    def fixed_B(B0):
        Aq=1+B0
        Bq=B0*(2+B0)+G*(1+B0)
        return 2*G/(Bq+math.sqrt(Bq*Bq+4*Aq*G))
    u0=fixed_B(x0)
    y0=float(rng.uniform(x0,min(.999/et,x0+5)))
    v0=fixed_B(y0)
    _,K0=join_values(x0,u0,et)
    _,K1=join_values(y0,v0,et)
    margin=2*(1+et)*(K0-K1)-(u0*u0-v0*v0)
    if margin<ext_min[0]:ext_min=(margin,(trial,x0,u0,y0,v0,et,G))
    assert margin>-1e-10,(trial,margin)
    X,Y=1/u0,1/v0
    Cx,Cy=1+(1-et)*x0,1+(1-et)*y0
    Zneg=x0*x0*Y+y0*y0*X-(x0+y0)*Cx*Cy+et*(1-et)*x0*x0*y0*y0
    Rx,Ry=1+et*u0*(1-et*x0),1+et*v0*(1-et*y0)
    formula=(1+et)*Zneg/(Rx*Ry*((1+x0)*Y+(1+y0)*X-(1+x0)*(1+y0)))
    if u0-v0>1e-10:
        slope_error=max(slope_error,abs((K0-K1)/(u0-v0)-formula))
    accepted+=1
print('join extension:',accepted,'trials, minimum margin',repr(ext_min),'max slope absolute error',repr(slope_error))

# Check the spectral two-clique formula, including zero isolate mass and ties.
two_error=0.
for trial in range(4000):
    be=float(rng.uniform(.001,2))
    P0,B0=sorted(rng.uniform(.01,8,2),reverse=True)
    if trial%5==0:P0=B0
    spare=0. if trial%3==0 else float(rng.uniform(.01,8))
    masses=np.array([P0,B0,spare])
    roots=np.sqrt(masses)
    A=(np.ones((3,3))-be*np.diag([1,1,0]))*roots[:,None]*roots[None,:]
    ev=np.linalg.eigvalsh(A)
    mm=-float(ev[1])/be
    U0,V0=P0-mm,B0-mm
    w0=V0/(U0+V0)
    n0=float(sum(masses)); cc=4-be
    actual=(4*n0*n0/cc-(ev[-1]-ev[0])**2)/be
    expected=cc*((1-w0)*(P0-n0/cc)**2+w0*(B0-n0/cc)**2)+be*U0*V0
    two_error=max(two_error,abs(actual-expected))
    assert abs(actual-expected)<1e-6,(trial,actual,expected)
print('two-clique identity: 4000 trials, max absolute error',repr(two_error))

# Nonpositive branch: arbitrary binary graphs, not assumed extremizers.
negative_margins={key:(math.inf,None) for key in ['tau','secant','master']}
negative_identity_error=0.
negative_used=0
for trial in range(6000):
    n=int(rng.integers(3,31))
    be=float(rng.uniform(1.,1.9999))
    ga=2-be; cc=4-be
    H=(rng.random((n,n))<rng.uniform(.05,.95)).astype(float)
    H=np.triu(H)+np.triu(H,1).T
    hev,hw=np.linalg.eigh(H)
    pp=float(hev[-1])
    if pp<1e-8:continue
    w=np.abs(hw[:,-1]); vv=float(sum(w)**2)
    A=np.ones((n,n))/be-H
    ev=np.linalg.eigvalsh(A)
    lo,up=float(ev[-1]),-float(ev[0])
    if lo<=0 or up<=0:continue
    hs=np.r_[hev[:-1],0.]
    bp,bm=max(hs),-min(hs)
    qq=n/be-(lo-up); de=qq-pp
    dd=bp-bm-de
    RR=float(np.sum(H*H))-pp*pp
    rh=RR-bp*bp-bm*bm
    ta=float(sum(ev[1:-1]**2))
    tt=float(np.sum(H*H))-qq*qq
    hh=qq-n/cc
    actual=(4*n*n/cc-be*be*(lo+up)**2)/be
    from_deficit=cc*hh*hh+2*ga*tt+2*be*ta
    negative_identity_error=max(negative_identity_error,abs(actual-from_deficit))
    MM=1+ga-ga*dd/pp
    al=2*ga*(1-dd/pp)/MM
    GG=(1-dd/pp)*(1+ga*dd/pp)/MM
    WW=(vv-pp)*(pp-bp)*(pp+bm)/pp
    BB=be*ta/2+ga*(dd*dd+rh)/2-ga*dd*de+ga*GG*de*de
    margins={'tau':ta-dd*dd-rh,
             'secant':be*(pp+lo)*(pp-up)*(pp-dd)-vv*(pp-bp)*(pp+bm),
             'master':actual-cc*(hh-al*de)**2-4*(BB+ga*WW)/MM}
    for key,value in margins.items():
        if value<negative_margins[key][0]:negative_margins[key]=(value,(trial,n,be))
        assert value>-1e-7,(key,trial,value)
    negative_used+=1
print('negative list/master checks:',negative_used,'admissible graphs; min margins',repr(negative_margins),
      'max deficit identity error',repr(negative_identity_error))

# Positive remainder and moment estimates on independent weighted threshold graphs.
remainder_error=0.
moment_margins={key:(math.inf,None) for key in ['T2','T3','resolvent']}
for trial in range(4000):
    size=int(rng.integers(2,16))
    bits=rng.integers(0,2,size).tolist();bits[-1]=1
    masses=rng.uniform(.02,1,size)
    D,root=matrix_word(bits,masses)
    eig=np.linalg.eigvalsh(D)
    masses*=float(rng.uniform(.01,.99))/eig[-1]
    D,root=matrix_word(bits,masses)
    eig,vec=np.linalg.eigh(D); q=float(eig[-1])
    w=np.abs(vec[:,-1]); f=q*w/float(root@w)
    et=float(rng.uniform(.001,.99))
    G,K=values(D,root,et)
    for zv,cost in [(1.,G),(-et,K)]:
        actual=cost-q*q/(1-zv*q)
        expected=float((D@(root-f))@np.linalg.solve(np.eye(size)-zv*D,root))
        remainder_error=max(remainder_error,abs(actual-expected))
    T=float(sum(masses)); M=float(np.sum(D*D))
    D1=D@root; T2=float(D1@D1);T3=float(D1@D@D1)
    margins={'T2':M*(T+M/T)/2-T2,'T3':M*M-T3,
             'resolvent':T2+T3-(1-q*q)*(G-M)}
    for key,value in margins.items():
        if value<moment_margins[key][0]:moment_margins[key]=(value,(trial,size,q))
        assert value>-1e-9,(key,trial,value)
print('positive remainder/moments: 4000 trials, max remainder error',repr(remainder_error),
      'min moment margins',repr(moment_margins))

# Endpoint enumeration in small orders checks both value and equality classes.
params=[-1.,-.99,-.5,0.,.2,.5,.9,.99]
overall_error=0.
classification_bad=[]
enumerated=0
for n in range(2,6):
    indices=np.triu_indices(n)
    count=1<<len(indices[0])
    bitnums=np.arange(count,dtype=np.uint32)
    Hs=np.zeros((count,n,n),dtype=float)
    bitmatrix=((bitnums[:,None]>>np.arange(len(indices[0])))&1).astype(float)
    Hs[:,indices[0],indices[1]]=bitmatrix
    Hs[:,indices[1],indices[0]]=bitmatrix
    # Include ties n/(3+a)=k+1/2 in the allowed interval.
    aa=params+[n/(k+.5)-3 for k in range(n) if -1<=n/(k+.5)-3<1]
    for par in sorted(set(aa)):
        be=1-par; cc=3+par
        matrices=1-be*Hs
        ev=np.linalg.eigvalsh(matrices)
        spread=ev[:,-1]-ev[:,0]
        d0=abs(n/cc-round(n/cc))
        target=math.sqrt(4*n*n/cc-be*cc*d0*d0)
        err=float(spread.max()-target)
        overall_error=max(overall_error,abs(err))
        assert abs(err)<1e-10,(n,par,err)
        winners=np.where(abs(spread-target)<1e-10)[0]
        valid=set()
        for k0 in range(1,n):
            if abs(abs(k0-n/cc)-d0)>1e-10:continue
            for subset in itertools.combinations(range(n),k0):
                indicator=np.zeros(n);indicator[list(subset)]=1
                block=1-be*np.outer(indicator,indicator)
                signs=itertools.product([-1,1],repeat=n) if par==-1 else [np.ones(n)]
                for sign in signs:
                    ss=np.asarray(sign)
                    candidate=block*ss[:,None]*ss[None,:]
                    bits=np.rint((1-candidate[indices])/be).astype(np.uint32)
                    valid.add(int(np.sum(bits*(1<<np.arange(len(bits),dtype=np.uint32)))))
        extras=set(winners.tolist())-valid
        assert not extras,(n,par,len(extras))
        enumerated+=count
    print('endpoint enumeration n=',n,'matrices per parameter=',count,'parameters=',len(set(aa)),
          'all maximizing endpoint matrices match stated equality class')
print('endpoint matrix/parameter pairs',enumerated,'max spread error',repr(overall_error))
print('All listed independent checks completed; numerical results are not proof certificates.')
