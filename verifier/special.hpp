#pragma once
#include "bounds.hpp"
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
