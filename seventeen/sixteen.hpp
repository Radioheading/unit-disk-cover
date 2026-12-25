#pragma once
#include <algorithm>
#include <cfenv>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <cstring>
#include <cstdint>
#include <limits>
#include <fstream>
#include <vector>
#include <array>
#include <utility>
#include <string>
using std::min;
using std::max;
using std::abs;
using std::vector;
using std::array;

#ifdef NDEBUG
#error Keep assertions
#endif
static_assert(std::numeric_limits<double>::is_iec559 && sizeof(double)==8);
// Adjacent floating point number in the direction of +infinity.
inline double up(double x){
    assert(std::isfinite(x));
#ifdef STANDARD_NEXT
    return std::nextafter(x,std::numeric_limits<double>::infinity());
#else
    std::uint64_t bits;
    std::memcpy(&bits, &x, 8);
    if(x==0) bits=1;
    else if (x<0) --bits;
    else ++bits;
    std::memcpy(&x, &bits, 8);
    return x;
#endif
}
inline double dn(double x){return -up(-x);}
struct I{
    double l,r;
    I(double x=0):l(x),r(x){}
    I(double a,double b):l(a),r(b){}
    double mid()const{return (l+r)*.5;}
    double mag()const{return max(abs(l),abs(r));}
    double lowabs()const{return max({0.,l,-r});}
};
I operator-(I a){return {-a.r,-a.l};}
I operator+(I a,I b){return {dn(a.l+b.l),up(a.r+b.r)};}
I operator-(I a,I b){return {dn(a.l-b.r),up(a.r-b.l)};}
I operator*(I a,I b){
    double p=a.l*b.l,q=a.l*b.r,s=a.r*b.l,t=a.r*b.r;
    return {dn(min(min(p,q),min(s,t))),up(max(max(p,q),max(s,t)))};
}
I recip(I a){assert(a.l>0);return {dn(1/a.r),up(1/a.l)};}
I operator/(I a,I b){return a*recip(b);}
I sq(I a){return {dn(a.lowabs()*a.lowabs()),up(a.mag()*a.mag())};}
I root(I a){
    assert(a.r>=0);
    return {a.l>0 ? dn(std::sqrt(a.l)):0, up(std::sqrt(a.r))};
}
I rat(int a,int b){return I(a)/b;}
I pad(double r){assert(r>=0); return {-r,r};}
I atSeries(I x){
    // odd terms through 31. Remainder <= .42^33/33.
    assert(x.mag()<.42);
    static const auto a=[](){
       array<I,16> t;for(int i=0;i<16;++i)t[i]=rat((i&1)?-1:1,2*i+1);return t;
    }();
    I y=sq(x),p=a[15];
    for(int i=14;i>=0;--i)p=p*y+a[i];
    return p*x+pad(1.e-13);
}
const I pi=16*atSeries(rat(1,5))-4*atSeries(rat(1,239)), rt=root(3);
const I area=2*rt, q=1-pi/area, mu=16*q;
I angle90(I x,I y){
    // nonnegative inputs, at least one bounded away from zero
    if(y.l>x.l)return pi*.5 - 2*atSeries(x/(y+root(sq(x)+sq(y))));
    return 2*atSeries(y/(x+root(sq(x)+sq(y))));
}
I acosUnit(I x){
    x={std::clamp(x.l,0.,1.),std::clamp(x.r,0.,1.)};
    return angle90(x,root((1-x)*(1+x)));
}
I cosSmall(I x){
    assert(x.mag()<3.15);
    static const auto c=[](){
        array<I,17> a;
        a[0]=1;for(int i=1;i<=16;++i)a[i]=-a[i-1]/(2*i*(2*i-1));return a;
    }();
    I u=sq(x),p=c[16];
    for(int i=15;i>=0;--i)p=p*u+c[i];
    return p+pad(1.e-19);
}
constexpr int shifts=325;
I b,nu[2*shifts-1],alpha[shifts],beta[shifts],r[256],z[256],weight[256];
struct Wave{I freq,wt;};
vector<Wave> waves;
I decimal(std::ifstream& input,bool positive=true){
    std::int64_t x;assert((input>>x)&&x>=-10000000000LL&&x<=10000000000LL);
    if(positive)assert(x>=0);
    if(!x)return I(0);
    return I(static_cast<double>(x))/1000000000;
}
void initialize(){
    assert(std::fegetround()==FE_TONEAREST);
    assert(up(0)==std::numeric_limits<double>::denorm_min() && dn(up(0))==0);
    assert(up(-1)==std::nextafter(-1.,0.) && up(1)==std::nextafter(1.,2.));
    I atanErr=recip(33),cosErr=1;
    for(int k=1;k<=33;k++)atanErr=atanErr*.42;
    for(int k=1;k<=34;k++)cosErr=cosErr*3.15/k;
    assert(atanErr.r<1.e-13 && cosErr.r<1.e-19);
    assert((4/(3*rt)).r<.8 && root(sq(I(.16))+sq(I(.25))).r<.3125);
    assert((2/rt).r<1.16 && (rt/2).l>.84);
    assert((2-mu).l>rat(510394,1000000).r);
    std::ifstream input("weights.txt");
    b=decimal(input,false);
    for(auto& v:nu)v=decimal(input);
    for(auto& v:r){v=decimal(input,false);assert(v.mag()<=2);}
    for(auto& v:z){v=decimal(input);assert(v.l>=0 && v.r<=1);}
    for(int i=0;i<256;i++){
        I f=1-z[i];
        weight[i]=f*(f+2*(b-r[i]));
        assert(weight[i].l>0 && weight[i].r<=8);
    }
    for(auto& v:alpha)v=decimal(input);
    for(auto& v:beta)v=decimal(input);
    int n;assert((input>>n)&&0<=n&&n<=100);
    while(n--){
        int f;assert((input>>f)&&f>0&&f<=1200);
        waves.push_back({rat(f,20),decimal(input)});
    }
    std::string end;assert(!(input>>end)&&input.eof());
}

// Shared by both proof stages. This dyadic number is exactly representable.
constexpr double target=-3.0/64;
#ifdef MARKED
constexpr int shrink=1250;
const I inner=1-rat(shrink,1000000), annulus=(1-sq(inner))*pi/area;
#endif

// Enclose cosine by reduction to the closest multiple of pi/128.
I cosine(I x){
    static const auto table=[](){
        array<I,256> a;
        for(int i=0;i<256;i++)a[i]=cosSmall(pi*min(i,256-i)/128);
        return a;
    }();
    assert(x.mag()<100000);
    int k=int(std::nearbyint(x.mid()*(128/pi.mid())));
    I h=x-k*(pi/128);
    assert(h.mag()<.013);
    int j=(k%256+256)%256;
    I u=sq(h);
    static const I c2=rat(1,24),c3=rat(-1,720),s1=rat(-1,6),s2=rat(1,120),s3=rat(-1,5040);
    I c=1+u*(-.5+u*(c2+u*c3));
    I s=h*(1+u*(s1+u*(s2+u*s3)));
    return table[j]*c-table[(j+192)%256]*s+pad(1.e-19);
}
I sine(I x){return cosine(pi/2-x);}
// Bessel J0 or J1. The contour expansion uses coefficients
// c[k] / x^k, with c[k+1]/c[k]=(2k+1)^2/(8k+8).
template<int order> I bessel(I x){
    assert(x.l>=0);
    if(x.l<12){
        assert(x.r<12.01);
        I u=-sq(x)/4,p=1;
        for(int k=32;k>=1;--k)p=1+p*u/(k*(k+order));
        if(order)p=p*x/2;
        return p+pad(1.e-18);
    }
    I a=1,c=0,s=0;
    int n=x.l<20?18:x.l<40?10:x.l<100?7:5;
    I inv=recip(x);
    for(int k=0;k<n;++k){
        I v=(k&2)?-a:a;
        if(k&1)s=s+v;else c=c+v;
        if(order){
            I t=v*(k+.5)*inv;
            if(k&1)c=c+t;else s=s-t;
        }
        a=a*sq(I(2*k+1))*inv/(8*(k+1));
    }
    I angle=x-pi*(order?.75:.25);
    I err=order?a*(1+(n+.5)*inv):a;
    return root(2/(pi*x))*(c*cosine(angle)+s*sine(angle)+pad(err.r));
}
// Ten point Gauss rule. Validate the ten distinct roots and enclose their weights.
struct Node10{I t,w;};
array<Node10,10> gauss(){
    auto leg=[](I t,int n){
        I a=1,b=t;
        for(int i=2;i<=n;i++){I c=((2*i-1)*t*b-(i-1)*a)/i;a=b;b=c;}
        return b;
    };
    array<Node10,10> a;
    int j=0;
    for(double x:{.1488743389816312,.4333953941292472,.6794095682990244,.8650633666889845,.9739065285171717}){
        I t=x+pad(1.e-12);
        assert(t.l>0&&t.r<1&&(j==0||t.l>a[j-2].t.r));
        assert((leg(t.l,10)*leg(t.r,10)).r<0);
        I w=2*(1-sq(t))/(100*sq(leg(t,9)));
        a[j++]={t,w};a[j++]={-t,w};
    }
    return a;
}
