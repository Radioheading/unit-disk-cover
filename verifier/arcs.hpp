#pragma once
#include "bounds.hpp"

struct V{
    I x,y;
    V operator+(V b) const{return {x+b.x,y+b.y};}
    V operator-(V b) const{return {x-b.x,y-b.y};}
    V operator*(I s) const{return {x*s,y*s};}
    I dot(V b) const{return x*b.x+y*b.y;}
    I det(V b) const{return x*b.y-y*b.x;}
    I norm() const{return root(sq(x)+sq(y));}
};
const V east{1,0}, zero{0,0};

I argNear(I x,I y){
    assert(x.l>0);
    return 2*atSeries(y/(root(sq(x)+sq(y))+x));
}
I arg(I x,I y){
    // Choose any local lift at the middle of the box.
    if(x.mag()>=y.mag())return x.l>0?argNear(x,y):pi+argNear(-x,-y);
    return y.l>0 ? pi/2+argNear(y,-x) : -pi/2+argNear(-y,x);
}
struct Linear{
    I middle,dy,ds,dd;
    I value(int code)const{
        return (middle+((code&1)?dy:-dy))+(((code&2)?ds:-ds)+((code&4)?dd:-dd));
    }
    I deviation()const{
        return pad((I(dy.mag())+ds.mag()+dd.mag()).r);
    }
};

struct Axis{
    I middle,half;
};
struct Domain{
    Axis y,s,d;
    I l,w,lp,wp;
    V Q,Y,S;
    I tau,ty,ts;
    double ep,et;
    I cornerWeight[2]; // mean over the square of width times one bilinear interpolation basis
    Domain(int a,int b,int n,Axis radial,V speed):
        y{rat(2*a+1,64*n),rat(1,64*n)},s{rat(2*b+1,32*n),rat(1,32*n)},d(radial){
        l=root(1-sq(y.middle));
        w=(2-y.middle)/rt-l;
        lp=-y.middle/l;
        wp=-recip(rt)-lp;
        I h=y.half;
        Q={l+s.middle*w,y.middle};
        Y={(lp+s.middle*wp)*h,h};S={w*s.half,0};
        ep=(.8*sq(h)*(1-s.middle)+h*s.half*(wp.mag()+.8*h)).r;
        // First inward contact. Bound departure from its tangent plane by bracketing.
        I dot=Q.dot(speed),A=speed.dot(speed),c=Q.dot(Q)-1;
        I det=sq(dot)-A*c;
        assert(det.l>0);
        tau=c/(dot+root(det));
        V z=Q-speed*tau;
        I den=z.dot(speed);
        ty=z.dot(Y)/den;ts=z.dot(S)/den;
        I rad=(Y-speed*ty).norm()+(S-speed*ts).norm()+ep;
        I err=(ep+.5*sq(rad))/den;
        double trial=(2*err).r;
        et=((ep+.5*sq(rad+speed.norm()*trial))/den).r;
        assert(et<=trial && (den-speed.norm()*(rad+speed.norm()*trial)).l>0);
        I high=tau+I(ty.mag())+ts.mag()+et;
        assert((high*rat(19,12)).r<.7);
        auto width=[](I Y){return (2-Y)/rt-root(1-sq(Y));};
        I L=width(y.middle-y.half),R=width(y.middle+y.half);
        cornerWeight[0]=(2*L+R)/12;
        cornerWeight[1]=(L+2*R)/12;
    }
};

struct Disk{
    V z, velocity;
    bool origin,stationary;
};
struct Arc{
    V center;
    I rotY,rotS;
    double angularError;
    Linear half;
    double hint; // refinement only
};

// Computes one-sided affine half widths. The initial arc uses a tangent,
// the final arc a secant of acos. Phase is treated separately.
template<bool initial> bool arc(const Domain& B,const Disk& disk,Arc& out){
    I d=B.d.middle,e=B.d.half;
    V v=disk.velocity;
    V z=disk.z-B.Q+v*B.tau;
    I r=z.norm();
    V Y=v*B.ty-B.Y, S=v*B.ts-B.S;
    double rho=disk.stationary?B.ep:(B.ep+v.norm()*B.et).r;
    I ry=z.dot(Y)/r,rs=z.dot(S)/r;
    I ty=z.det(Y)/r,ts=z.det(S)/r;
    I along=I(ry.mag())+rs.mag()+rho,cross=I(ty.mag())+ts.mag()+rho;
    I floor=r-along;
    assert(floor.l>0);
    I drErr=I(-rho,rho)+(I(0,sq(cross).r)/(2*floor));
    if(!initial && disk.origin){
        r=1;ry=rs=drErr=0;
    }
    I dx=pad((I(ry.mag())+rs.mag()).r)+drErr;
    if((r+dx-d-pad(e.r)).lowabs()>1)return false;
    I c=(sq(r)+sq(d)-1)/(2*r*d);
    I a=recip(d)-c/r,b=recip(r)-c/d;
    I dy=a*ry,ds=a*rs,dd=b*e;
    // Exact residual after linearizing C=(r^2+d^2-1)/(2rd).
    I u=pad(e.r);
    I residual=((sq(d)-1)/sq(r)*sq(dx)+(sq(r)-1)/sq(d)*sq(u)
               -((sq(r)+sq(d)+1)/(r*d)+2*(a*dx+b*u))*dx*u)
               /(2*(r+dx)*(d+u)) + a*drErr;
    I range=c+Linear{c,dy,ds,dd}.deviation()+residual;
    if(range.l>=1)return false;
    double L=max(0.,range.l),U=min(1.,range.r);
    assert(U>=L);
    I centerWidth=acosUnit(c);
    out.hint=centerWidth.mid();
    if(initial){
        if(range.r>1 || c.r>=1){
            out.half={acosUnit(L),0,0,0};
        }else{
            I k=-recip(root(1-sq(c)));
            out.half={centerWidth+k*residual.l,k*dy,k*ds,k*dd};
        }
    }else{
        if(U-L<1.e-10) out.half={acosUnit(U),0,0,0};
        else {
            I left=acosUnit(L),right=acosUnit(U),k=(right-left)/(I(U)-L);
            out.half={left+k*(c+residual.r-L),k*dy,k*ds,k*dd};
        }
    }
    out.center=z;
    out.rotY=ty/r;out.rotS=ts/r;
    // |atan(T/(r+P))-T/r| <= |TP|/(r(r-|P|)) + (|T|/(r-|P|))^3/3
    I t=cross/floor;
    out.angularError=((rho+t*along)/r+t*sq(t)/3).r;
    return true;
}

struct Contribution{
    double left,right,score;
};
struct Job{
    V speed;
    Disk before;
    vector<Disk> after;
    double factor;
    int row,col;
};
Contribution integrate(const Job& job,int a,int b,int n,Axis d){
    Domain B(a,b,n,d,job.speed);
    Arc src;
    if(!arc<true>(B,job.before,src))return {0,0,0};
    double A[8],loss[8];
    for(int k=0;k<8;k++){
        A[k]=max(0.,src.half.value(k).r);
        loss[k]=2*A[k];
    }
    double guess=2*src.hint;
    for(const auto& disk:job.after){
        Arc tgt;
        if(!arc<false>(B,disk,tgt))continue;
        I m=arg(src.center.dot(tgt.center),src.center.det(tgt.center));
        Linear turn{m,tgt.rotY-src.rotY,tgt.rotS-src.rotS,0};
        double err=up(src.angularError+tgt.angularError);
        double overlap[8],gain=0;
        for(int k=0;k<8;k++){
            double R=tgt.half.value(k).l;
            double sep=up(turn.value(k).mag()+err);
            double len=dn(dn(A[k]+R)-sep);
            overlap[k]=min(2*min(A[k],R),len);
            gain+=overlap[k]*B.cornerWeight[k&1].mid();
        }
        if(gain>0)for(int k=0;k<8;k++)loss[k]=up(loss[k]-overlap[k]);
        guess-=max(0.,min(2*min(src.hint,tgt.hint),src.hint+tgt.hint-abs(m.mid())));
    }
    double mult=up(job.factor/(n*n));
    double totals[2]={0,0};
    for(int k=0;k<8;k++){
        double term=up(max(0.,loss[k])*max(0.,B.cornerWeight[k&1].r));
        totals[k>>2]=up(totals[k>>2]+term);
    }
    double priority=.5*(totals[0]+totals[1])-max(0.,guess)*B.w.mid();
    assert(std::isfinite(priority));
    return {up(mult*totals[0]),up(mult*totals[1]),mult*max(priority,.00001*(totals[0]+totals[1]))};
}
