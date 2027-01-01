// From magna2645, issue #564, Appendix A (TR-16). Research draft by ChatGPT 6.3 Astra.
// g++ -std=c++20 -O3 -fno-fast-math -ffp-contract=off -fopenmp check_tr16_23.cpp
#include <algorithm>
#include <cfloat>
#include <bit>
#include <cfenv>
#include <cmath>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <limits>
using namespace std;
static_assert(numeric_limits<double>::is_iec559 && sizeof(double)==8 && FLT_EVAL_METHOD==0);
struct wide {};
struct I {
    double l,r;
    I(double a=0):l(a),r(a){if(!isfinite(a))throw wide{};}
    I(double a,double b):l(a),r(b){if(!(a<=b) || !isfinite(a) || !isfinite(b)) throw wide{};}
    double norm()const{return max(-l,r);}
};
double up(double a) {
    if(!isfinite(a))throw wide{};
    if(a==0) return numeric_limits<double>::denorm_min();
    return bit_cast<double>(bit_cast<uint64_t>(a)+(a>0?uint64_t(1):uint64_t(-1)));
}
I out(double a,double b){
    if(!isfinite(a) || !isfinite(b))throw wide{};
    return I(-up(-a),up(b));
}
I operator-(I a){return I(-a.r,-a.l);}
I operator+(I a,I b){return out(a.l+b.l,a.r+b.r);}
I operator-(I a,I b){return a+(-b);}
I operator*(I a,I b){
    double x=a.l*b.l,y=a.l*b.r,z=a.r*b.l,t=a.r*b.r;
    return out(min(min(x,y),min(z,t)),max(max(x,y),max(z,t)));
}
I inv(I a){
    if(!(a.l>0))throw wide{};
    return out(1/a.r,1/a.l);
}
I operator/(I a,I b){return a*inv(b);}
I rt(I x){
    if(!(x.l>0))throw wide{};
    return out(sqrt(x.l),sqrt(x.r));
}
I sq(I a){
    double v=a.norm();
    double z=max(0.,max(a.l,-a.r));
    return I(z==0?0:-up(-z*z),up(v*v));
}
I join(I a,I b){return I(min(a.l,b.l),max(a.r,b.r));}
I meet(I a,I b){return I(max(a.l,b.l),min(a.r,b.r));}

// (u,y) derivatives divided by factorials, in order of total degree.
constexpr int N=5, K=(N+1)*(N+2)/2;
constexpr int ix(int i,int j){return (i+j)*(i+j+1)/2+j;}
struct Jet {
    I a[K];
    double err=0;
    Jet():a{}{}
    Jet(double z):a{}{a[0]=I(z);}
    Jet(I z):a{}{a[0]=z;}
    I& operator()(int i,int j){return a[ix(i,j)];}
    const I& operator()(int i,int j)const{return a[ix(i,j)];}
    I& c(){return a[0];}
    I c()const{return a[0];}
};
double add(double a,double b){return up(a+b);}
double times(double a,double b){return up(a*b);}
double mass(const Jet& t,int lo=0){
    double a=0;
    for(int j=lo;j<K;++j)a=add(a,t.a[j].norm());
    return a;
}
double tail(const Jet&a,const Jet&b){
    double err=0, s=0;
    for(int j=N;j>=1;--j) {
        for(int i=0;i<=j;++i)s=add(s,b(i,j-i).norm());
        for(int i=0;i<=N+1-j;++i)err=add(err,times(s,a(i,N+1-j-i).norm()));
    }
    return err;
}
I hull(const Jet& a,bool withErr=true){
    double r=mass(a,1);
    if(withErr)r=add(r,a.err);
    return a.c()+I(-r,r);
}
Jet operator-(const Jet& a){
    Jet t;for(int i=0;i<K;++i)t.a[i]=-a.a[i];t.err=a.err;return t;
}
Jet operator+(const Jet&a,const Jet&b){
    Jet t;for(int i=0;i<K;++i)t.a[i]=a.a[i]+b.a[i];t.err=add(a.err,b.err);return t;
}
Jet operator-(const Jet&a,const Jet&b){return a+(-b);}
I prod(const Jet&a,const Jet&b,int i,int j){
    I v;
    for(int h=0;h<=i;++h)for(int k=0;k<=j;++k)
        v=v+a(h,k)*b(i-h,j-k);
    return v;
}
Jet operator*(const Jet&a,const Jet&b){
    Jet t;
    for(int k=0;k<=N;++k)for(int j=0;j<=k;++j)
        t(k-j,j)=prod(a,b,k-j,j);
    t.err=add(tail(a,b),add(times(a.err,mass(b)),times(b.err,add(mass(a),a.err))));
    return t;
}
Jet operator*(double z,const Jet& b){
    Jet t;
    for(int i=0;i<K;++i)t.a[i]=I(z)*b.a[i];
    t.err=times(abs(z),b.err);return t;
}
Jet operator+(double z,Jet b){b.c()=I(z)+b.c();return b;}
Jet operator-(double z,const Jet& b){return z+(-b);}
Jet operator+(Jet b,double z){return z+b;}
Jet operator-(Jet b,double z){return (-z)+b;}
thread_local bool formal=false;
Jet operator/(const Jet&a,const Jet&b){
    Jet t;I h=inv(b.c());
    t.c()=a.c()*h;
    for(int k=1;k<=N;++k)for(int j=0;j<=k;++j)
        t(k-j,j)=(a(k-j,j)-prod(t,b,k-j,j))*h;
    if(formal)return t;
    double d=hull(b).l;
    if(!(d>0))throw wide{};
    t.err=up(add(tail(t,b),add(a.err,times(mass(t),b.err)))/d);
    return t;
}
Jet rt(const Jet&a){
    Jet t;
    t.c()=rt(a.c());I h=inv(I(2)*t.c());
    for(int k=1;k<=N;++k)for(int j=0;j<=k;++j)
        t(k-j,j)=(a(k-j,j)-prod(t,t,k-j,j))*h;
    if(formal)return t;
    double g=hull(a).l;
    double d=g>0?(rt(I(g))+hull(t,false)).l:0;
    if(!(d>0))throw wide{};
    t.err=up(add(tail(t,t),a.err)/d);
    return t;
}
Jet sq(const Jet&a){Jet b=a*a;b.c()=sq(a.c());return b;}

// Solve v_t(w)=Y^2, w on the side of 1 given by sg, at one corner.
// Floating bisection only proposes endpoints. The two sign tests certify them.
I root(int sg,double t,double Y) {
    if(t==0 || Y==0)return I(1);
    double l=sg<0?0:1, r=sg<0?1:10;
    for(int j=0;j<60;++j) {
        double w=(l+r)/2;
        double D=(w*w+1)*(w+1)*(w+1)-t*(2*w+1);
        if(((w-1)*(w-1)*D<2*t*Y*Y*w*w*w)==(sg>0)) l=w;
        else r=w;
    }
    auto residual=[=](I w){
        I D=sq(w)*(sq(w)+I(2)*w+I(2))+(I(1)-I(t))*(I(2)*w+I(1));
        return I(sg)*(sq(w-I(1))*D-I(2)*I(t)*sq(I(Y))*sq(w)*w);
    };
    for(int i=0;i<22;++i){
        double gap=ldexp(1.,i-45);
        double a=sg<0?l-gap:max(1.,l-gap);
        double b=sg<0?min(1.,r+gap):r+gap;
        if(a>0 && (a==1 || residual(a).r<0) && (b==1 || residual(b).l>0)) return I(a,b);
    }
    throw wide{};
}
struct Pair {Jet H,J;};
Pair values(I U,I Y,int sg,bool derivatives) {
    formal=derivatives;
    double mu0=(U.l+U.r)/2, my0=(Y.l+Y.r)/2;
    Jet u(derivatives?U:I(mu0)),y(derivatives?Y:I(my0));
    u(1,0)=derivatives?1:(U.r-U.l)/2; y(0,1)=derivatives?1:(Y.r-Y.l)/2;
    Jet z=sq(u),f=Jet(1)/(1+z),s=.5*sq(1+u)*f,e=(1-z)*f;
    Jet t=sq(e),tbar=4*z*sq(f);
    t.c()=meet(t.c(),I(0,1));
    tbar.c()=meet(tbar.c(),I(0,1));
    t.c()=meet(t.c(),I(1)-tbar.c());
    s.c()=meet(s.c(),I(0,1));
    Jet w(join(root(sg,t.c().l,y.c().l),root(sg,t.c().r,y.c().r)));
    auto get_D=[&](const Jet&w){
        return sq(w)*(sq(w)+2*w+2)+tbar*(2*w+1);
    };
    auto get_B=[&](const Jet&w){return 3*sq(sq(w))+2*sq(w)+3*tbar;};
    // Implicit equation w - 1 = sg*y*e*sqrt(2*w^3/D).
    I iw=inv((w.c()+I(1))*get_B(w).c()/(I(2)*w.c()*get_D(w).c()));
    formal=true;
    for(int k=1;k<=N;++k) {
        Jet h=double(sg)*y*e*rt(2*sq(w)*w/get_D(w));
        for(int j=0;j<=k;++j)w(k-j,j)=iw*h(k-j,j);
    }
    formal=derivatives;
    if(!derivatives){
    // The exact polynomial W solves G through total degree N.
    // Bound G(W) by its uniform truncation error, then use the mean value theorem.
    Jet residual=(w-1)*rt(get_D(w)/(2*sq(w)*w))-double(sg)*y*e;
    I T=meet(I(0,1),meet(hull(t),I(1)-hull(tbar)));
    I W=join(hull(w),join(root(sg,T.l,Y.l),root(sg,T.r,Y.r)));
    I Rho=meet(I(0,1),hull(tbar));
    I D=sq(W)*(sq(W)+I(2)*W+I(2))+Rho*(I(2)*W+I(1));
    I BW=I(3)*sq(sq(W))+I(2)*sq(W)+I(3)*Rho;
    I dG=rt(I(2)*sq(W)*W/D)*(W+I(1))*BW/(I(4)*sq(sq(W)));
    w.err=(I(residual.err)/dG).r;
    }
    Jet w2=sq(w),w4=sq(w2),w3=w*w2,X=1+sq(y);
    Jet B=get_B(w),b=rt(2*w3/get_D(w));
    Jet S=double(sg)*y*b*(w+1);
    Jet P0=(S*(w2+3)+3*e)/B,P=e*P0;
    Jet dP=(4*w4+4*w2-P*(12*w4+4*w2))/B;
    Jet Q=S*(S*(w2+3)+3*e)/(2*w3*X);
    Jet dF=(9*w4*w2-w4+(3*t-1)*w2+9*tbar)/(2*w3*X);
    Jet mu=3*w2/(w2+s)-.5;
    Jet M=3-3*Q+.5*sq(Q)+mu*P*Q+2*dP*Q+sq(P0)*dF;
    Jet C=2*(1-u)*rt(sq(f)*f)*rt(sq(w2+s)*(w2+s)/w)*(2*w3)/(b*(w+1)*B);
    Pair out={C*M,.75*C*sq(Q-1)};
    formal=false;
    return out;
}
Pair both(I u,I y,bool derivatives=false){
    Pair a=values(u,y,1,derivatives),b=values(u,y,-1,derivatives);
    return {a.H+b.H,a.J+b.J};
}

// Integrate in normalized u, leaving a Taylor polynomial in normalized y.
struct Line {
    I a[N+1]{};
    double err=0;
    void addpiece(const Jet& b,double width){
        for(int j=0;j<=N;++j)
            for(int i=0;i+j<=N;i+=2)a[j]=a[j]+I(width)*b(i,j)/I(i+1);
        err=add(err,times(width,b.err));
    }
    I eval()const {
        I t;
        for(int j=N;j>=1;--j)t=I(-1,1)*(t+a[j]);
        return t+a[0]+I(-err,err);
    }
    I bound(const Jet& q,bool flip=false)const{
        I t;
        for(int j=N;j>=1;--j)t=I(-1,1)*(t+q(0,j)+(flip?-a[j]:a[j]));
        double e=add(err,q.err);
        return t+q.c()+(flip?-a[0]:a[0])+I(-e,e);
    }
};
struct Check {
    Line H,J;
    void piece(I u,I y){
        Pair b=both(u,y);
        if(!isfinite(b.H.err) || !isfinite(b.J.err))throw wide{};
        H.addpiece(b.H,u.r-u.l);
        J.addpiece(b.J,u.r-u.l);
    }
};
// Near y=0 use a Taylor enclosure of H_yy/2, including the whole cell in the last degree.
I small(int k){
    constexpr int n=256;
    I Y(double(k)/n,double(k+1)/n);
    I hy(1./(2*n));
    I coeff[N-1]{};
    for(int i=-n;i<n;++i){
        I U(double(i)/n,double(i+1)/n);
        Jet atmid=both((U.l+U.r)/2,(Y.l+Y.r)/2,true).H;
        Jet around=both(U,Y,true).H;
        I weight=I(1./n);
        for(int a=0;a+2<=N;++a){
            for(int b=0;a+b+2<=N;++b){
                bool top=a+b+2==N;
                I f=(top?around:atmid)(a,b+2);
                if(a%2){
                    if(!top)continue;
                    double rad=(f-I((f.l+f.r)/2)).norm();
                    f=I(-rad,rad);
                }
                coeff[b]=coeff[b]+weight*I((b+1)*(b+2)/2)*f/I(a+1);
            }
            weight=weight*hy;
        }
    }
    I r=coeff[N-2];
    for(int i=N-3;i>=0;--i)r=coeff[i]+I(-hy.r,hy.r)*r;
    return r;
}

struct Result {I h,a,b,c;};
Result row(int i){
    constexpr int ny=32,nu=128;
    I y=i<0?I(0):I(double(i)/ny,double(i+1)/ny);
    Check all;
    for(int j=-nu;j<nu;++j){
        I u(double(j)/nu,double(j+1)/nu);
        all.piece(u,y);
    }
    Jet z((y.l+y.r)/2);z(0,1)=(y.r-y.l)/2;
    Jet m=Jet(1)/sq(1+sq(z));
    I lo=I(10125377)/I(1000000),hi=I(10125379)/I(1000000);
    I A=all.H.bound(Jet(I(166)/I(100))*(1-m)-Jet(hi));
    I B=all.H.bound(Jet(lo)-Jet(I(14)/I(10))*(1-m),true);
    I C=all.J.bound(Jet(I(-186)/I(100))*m);
    return {all.H.eval(),A,B,C};
}
void require(bool t){if(!t){fprintf(stderr,"bound failed\n");exit(1);}}
int main(){
    require(fegetround()==FE_TONEAREST);
    volatile double denorm=numeric_limits<double>::denorm_min();
    require(denorm+denorm>denorm && denorm*2==denorm+denorm);
    I smallall=small(0);
    for(int i=1;i<8;++i)smallall=join(smallall,small(i));
    printf("H_yy/2 in first cell: [%.14g, %.14g]\n",smallall.l,smallall.r);
    require(smallall.l>(I(-32)/I(10)).r && smallall.r<(I(-29)/I(10)).l);
    Result z=row(-1);
    printf("H(0): [%.14g, %.14g]\n",z.h.l,z.h.r);
    require(z.h.l>(I(10125377)/I(1000000)).r && z.h.r<(I(10125379)/I(1000000)).l);
    Result all[128];
    #pragma omp parallel for schedule(dynamic)
    for(int i=0;i<128;++i){
        require(fegetround()==FE_TONEAREST && denorm+denorm>denorm);
        all[i]=row(i);
    }
    double a=1,b=1,c=1;
    for(int i=0;i<128;++i){
        if(i>0)a=min(a,all[i].a.l);
        if(i>0 && i<16)b=min(b,all[i].b.l);
        c=min(c,all[i].c.l);
    }
    printf("min lower endpoints A, B, C: %.14g %.14g %.14g\n",a,b,c);
    require(a>0&&b>0&&c>0);
    puts("PASS");
}
