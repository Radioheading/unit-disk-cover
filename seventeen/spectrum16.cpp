#include "sixteen.hpp"
#include <omp.h>

// K*pi is the radial cutoff. Smoothing kills all modes above 2*L*pi.
constexpr int L=76, K=176, M=2*K+1, panels=320, J=panels*10;
static_assert(K>=2*L && K<=224 && panels%16==0);
struct Pair { I r,z; };
Pair horizontal[M][J];
I vertical[K+1][J], areaCell[16];

void spatial(){
    auto rule=gauss();
    #pragma omp parallel for schedule(dynamic)
    for(int col=0;col<M;++col){
        I f=pi*col/rt;
        I inv=col?recip(f):I(0);
        for(int k=0;k<J;k++){
            int row=k/(J/16);
            auto v=rule[k%10];
            I y=(2*(k/10)+1+v.t)/(4*panels);
            I h=root(1-sq(y)), step=((2-y)/rt-h)/16;
            if(col<=K)vertical[col][k]=cosine((pi*col)*y);
            I mass=v.w*rt/(2*panels);
            if(!col)areaCell[row]=areaCell[row]+step*mass;
            I old=col?sine(f*h):I(0);
            I R=0,Z=0;
            for(int i=0;i<16;++i){
                I width=step;
                if(col){
                    I end=sine(f*(h+(i+1)*step));
                    width=(end-old)*inv;
                    old=end;
                }
                R=R+width*r[row*16+i];
                Z=Z+width*z[row*16+i];
            }
            horizontal[col][k]={R*mass,Z*mass};
        }
    }
    for(auto& h:areaCell)h=h+pad(1.e-14);
}
Pair moment(int i,int j){
    assert(abs(i)<=K && abs(j)<M);
    const auto a=vertical[abs(i)];
    const auto c=horizontal[abs(j)];
    I R=0,Z=0;
    for(int k=0;k<J;k++){
        R=R+a[k]*c[k].r;
        Z=Z+a[k]*c[k].z;
    }
    return {R+pad(1.e-12),Z+pad(1.e-12)};
}
I taper(int v){
    int i=abs(v);
    if(i>=L)return 0;
    if(!i)return 1;
    I a=pi/L;
    return ((L-i)*cosine(a*i)+sine(a*i)*cosine(a)/sine(a))/L;
}
struct Core{
    int i,j,v,mult;
#ifdef MARKED
    I coeff,energy,den,cross,diag;
#else
    I coeff,energy,den;
#endif
};
vector<Core> modes;
void accumulate(){
    spatial();
    I C[144];
    for(int i=0;i<144;i++)C[i]=cosine(pi*i/72);
    for(int i=1;i<=K;i++)for(int j=0;2*j<=i;j++){
        int v=i*i-i*j+j*j;
        if(4*v<=3*K*K)modes.push_back({i,j,v,(j==0||2*j==i)?6:12,0,0,0});
    }
    #pragma omp parallel for schedule(dynamic)
    for(int k=0;k<int(modes.size());k++){
        auto& a=modes[k];
        int i=a.i,j=a.j;
        I R=0,Z=0,nu0=0,nu1=0,lam=0,rho=0;
        for(int rep=0;rep<3;rep++){
            Pair h=moment(i,2*j-i);
            R=R+h.r; Z=Z+h.z;
            int n=0;
            for(int x=0;x<=24;x++)for(int y=0;y<=x;y++,n++){
                I w=C[abs(3*i*x)%144]*C[abs((2*j-i)*y)%144];
                if(n)nu0=nu0+w*nu[n-1];
                nu1=nu1+w*nu[n+324];
                lam=lam+w*alpha[n];
                rho=rho+w*beta[n];
            }
            int tmp=-j;j=i-j;i=tmp;
        }
        assert(i==a.i && j==a.j);
        R=R/3; Z=Z/3;
        I p=taper(i),s=taper(j),t=taper(i-j);
        I smooth=(p*s+p*t+s*t)/9; // accounts also for three iterates in the sums
        I P=lam*smooth,Q=rho*smooth;
        a.den=1-P+2*Q;
        assert(a.den.l>0);
        I f=2*pi*root(rat(a.v,3));
        I H=-pi*bessel<1>(f)/(rt*f);
        I disk=pi*bessel<1>(f/12)/(rt*f*12);
        I F=(nu0*H+nu1*disk)*smooth;
        I X=R+F,U=H+Z;
        I V=U-H/12;
        a.coeff=a.mult*(sq(X+U+Q*V)/a.den-sq(U)-2*U*R);
#ifdef MARKED
        // Special index has extra H and z on the annulus, unchanged r.
        I h=-pi*inner*bessel<1>(f*inner)/(rt*f)-H;
        I Y=X+U+Q*V,dt=2*h,g=dt+smooth*nu0*h+Q*(dt-h/12);
        a.cross=a.mult*(Y*g/a.den-dt*(U+R));
        a.diag=2*a.cross+a.mult*(sq(g)/a.den-sq(dt));
#endif
        a.energy=a.mult*sq(R);
    }
}
I constant;
struct Term{I f,c;};
vector<Term> terms;
double tail;
void build(){
    initialize();
    accumulate();
    I Er=0,Ez=0,Er2=0,EF=0,aa=0,bb=0,wp=0,ap=0;
    for(int i=0;i<256;i++){
        I h=areaCell[i/16];
        ap=ap+h;
        wp=wp+weight[i]*h;
        Er=Er+r[i]*h;
        Ez=Ez+z[i]*h;
        Er2=Er2+sq(r[i])*h;
    }
    assert((ap-q).lowabs()==0);
    assert(wp.l>0 && q.l>0);
    I score=2-mu+rat(10,11)*target/(wp/q);
    assert(score.r<rat(499,1000).l);
    for(int i=0;i<shifts;i++){
        if(i)EF=EF+nu[i-1]*(mu-1);
        EF=EF+nu[324+i]*16*pi/(144*area);
        aa=aa+alpha[i];
        bb=bb+beta[i];
    }
    I X=16*Er+EF-b,U=mu-2+16*Ez;
    I V=U+1-(mu-1)/12,den=1-aa+2*bb;
    assert(den.l>0);
    double least=min(1.,den.l);
#ifdef MARKED
    I Y=X+U+bb*V, t=2*annulus,g=t+bb*(t-annulus/12);
    for(int i=1;i<shifts;i++)g=g+nu[i-1]*annulus;
    I delta=(2*Y+g)*g/den-t*(2*U+t+2*(16*Er-b));
    constant=sq(Y)/den-sq(U)-2*U*(16*Er-b);
    printf("special radius %.9f area %.10g constant correction %.12g\n",inner.mid(),annulus.r,delta.r);
#else
    constant=sq(X+U+bb*V)/den-sq(U)-2*U*(16*Er-b);
#endif
    I residual=Er2-sq(Er);
    vector<I> coeff(3*K*K/4+1);
    for(auto& e:modes){
        least=min(least,e.den.l);
        residual=residual-e.energy;
#ifdef MARKED
        coeff[e.v]=coeff[e.v]+e.coeff+e.cross;
        delta=delta+e.diag;
#else
        coeff[e.v]=coeff[e.v]+e.coeff;
#endif
        constant=constant+16*e.coeff;
    }
    assert(residual.l>0 && residual.r<.001);
    constant=constant+16*residual;
#ifdef MARKED
    printf("including diagonal correction %.12g. Required mixed upper %.12g\n",delta.r,(-8*delta-7*target).l);
    // Subtract the allowed mixed upper before checking the motion.
    constant=constant+8*delta+7*target;
#endif
    tail=(240*residual).r;
    for(int k=1;k<int(coeff.size());k++)if(coeff[k].mag())
        terms.push_back({2*pi*root(rat(k,3)),240*coeff[k]});
    for(auto w:waves){
        terms.push_back({w.freq,w.wt});
        constant=constant+w.wt/15;
    }
    printf("conditional weight [%.12g,%.12g], normalized upper %.12g\n",(wp/q).l,(wp/q).r,score.r);
    printf("operator masses %.12g and %.12g, minimum denominator lower %.12g\n",aa.r,bb.r,least);
    printf("spectrum %zu orbits, %zu terms, tail %.10g constant [%.12g,%.12g]\n",modes.size(),terms.size(),tail,constant.l,constant.r);
    fflush(stdout);
}
I value(I x){
    I a=constant;
    if(x.r==0){
        for(auto v:terms)a=a+v.c;
    }else for(auto v:terms)a=a+v.c*bessel<0>(v.f*x);
    return a;
}
double correction(int l,int step){
    I d=rat(l,1000000);
    I u=pi*K*d;
    I error=I(tail)*(u.l>0?min(1.,root(2/(pi*u)).r):1.);
    I sum=0;
    for(auto t:terms){
        I a=t.f*d;
        double c=.5;
        if(a.l>1)c=min(c,(root(2/(pi*a))*(1+(1+.5/a)/a)).r);
        sum=sum+t.c.mag()*sq(t.f)*c;
    }
    return (error+sum*sq(rat(step,1000000))/8).r;
}
int main(){
    build();
    vector<int> knots;
    for(int j=0;j<60000000;){
        knots.push_back(j);
        j+=j<3000000?250:j<8000000?2000:5000;
    }
    knots.push_back(60000000);
    int n=int(knots.size());
    vector<I> values(n);
    vector<double> err(n-1);
    #pragma omp parallel for schedule(dynamic,8)
    for(int i=0;i<n;i++){
        values[i]=value(i?rat(knots[i],1000000):I(0));
        if(i<n-1)err[i]=correction(knots[i],knots[i+1]-knots[i]);
    }
    FILE* fp=fopen("radial.dat","w");assert(fp);
    for(int i=0;i<n-1;i++){
        auto at=[&](int j){
            I x=(values[j]+err[i])*1.e8;
            assert(x.mag()<2.e9);
            return static_cast<int>(std::ceil(x.r));
        };
        assert(fprintf(fp,"%d %d %d %d\n",knots[i],knots[i+1],at(i),at(i+1))>0);
    }
    assert(!ferror(fp) && fclose(fp)==0);
    printf("%d radial intervals enclosed\n",n-1);
}
