#include "sixteen.hpp"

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
#ifdef MARKED
    I cr,pr;
#endif
    I cornerWeight[2]; // mean over the square of width times one bilinear interpolation basis
#ifdef MARKED
    Domain(int a,int b,int n,Axis radial,V speed,bool special):
        y{rat(2*a+1,64*n),rat(1,64*n)},s{rat(2*b+1,32*n),rat(1,32*n)},d(radial),cr(special?inner:I(1)),pr(special?I(1):inner){
#else
    Domain(int a,int b,int n,Axis radial,V speed):
        y{rat(2*a+1,64*n),rat(1,64*n)},s{rat(2*b+1,32*n),rat(1,32*n)},d(radial){
#endif
        l=root(1-sq(y.middle));
        w=(2-y.middle)/rt-l;
        lp=-y.middle/l;
        wp=-recip(rt)-lp;
        I h=y.half;
        Q={l+s.middle*w,y.middle};
        Y={(lp+s.middle*wp)*h,h};S={w*s.half,0};
        ep=(.8*sq(h)*(1-s.middle)+h*s.half*(wp.mag()+.8*h)).r;
        // First inward contact. Bound departure from its tangent plane by bracketing.
#ifdef MARKED
        I dot=Q.dot(speed),A=speed.dot(speed),c=Q.dot(Q)-sq(cr);
#else
        I dot=Q.dot(speed),A=speed.dot(speed),c=Q.dot(Q)-1;
#endif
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
#ifdef MARKED
        r=B.cr;ry=rs=drErr=0;
#else
        r=1;ry=rs=drErr=0;
#endif
    }
    I dx=pad((I(ry.mag())+rs.mag()).r)+drErr;
    if((r+dx-d-pad(e.r)).lowabs()>1)return false;
#ifdef MARKED
    I rr=sq(B.pr);
    I c=(sq(r)+sq(d)-rr)/(2*r*d);
#else
    I c=(sq(r)+sq(d)-1)/(2*r*d);
#endif
    I a=recip(d)-c/r,b=recip(r)-c/d;
    I dy=a*ry,ds=a*rs,dd=b*e;
#ifdef MARKED
    // Exact residual after linearizing C=(r^2+d^2-rr)/(2rd).
#else
    // Exact residual after linearizing C=(r^2+d^2-1)/(2rd).
#endif
    I u=pad(e.r);
#ifdef MARKED
    I residual=((sq(d)-rr)/sq(r)*sq(dx)+(sq(r)-rr)/sq(d)*sq(u)
               -((sq(r)+sq(d)+rr)/(r*d)+2*(a*dx+b*u))*dx*u)
#else
    I residual=((sq(d)-1)/sq(r)*sq(dx)+(sq(r)-1)/sq(d)*sq(u)
               -((sq(r)+sq(d)+1)/(r*d)+2*(a*dx+b*u))*dx*u)
#endif
               /(2*(r+dx)*(d+u)) + a*drErr;
    I range=c+Linear{c,dy,ds,dd}.deviation()+residual;
    if(range.l>=1)return false;
#ifdef MARKED
    double L=max(0.,range.l),U=std::clamp(range.r,0.,1.);
#else
    double L=max(0.,range.l),U=min(1.,range.r);
#endif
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
#ifdef MARKED
        if(range.l<0 || U-L<1.e-10) out.half={acosUnit(U),0,0,0};
#else
        if(U-L<1.e-10) out.half={acosUnit(U),0,0,0};
#endif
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
#ifdef MARKED
    int row,col;bool special;
#else
    int row,col;
#endif
};
Contribution integrate(const Job& job,int a,int b,int n,Axis d){
#ifdef MARKED
    Domain B(a,b,n,d,job.speed,job.special);
#else
    Domain B(a,b,n,d,job.speed);
#endif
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

#include <cassert>
int inside[7][13];
int label(int i,int j){
    if(abs(i)<=3&&abs(i)+abs(j)<=6)return inside[i+3][j+6];
    for(int h=0;h<6;h++){
        if(i>0&&-i<=j&&j<i)return 37+2*h+(j!=-i);
        int a=(i+j)/2;j=(j-3*i)/2;i=a;
    }
    std::abort();
}
struct Location{
    int i,j;
    V z() const{return {rt*i,j};}
};
struct Cell{int y,s;double factor;};
struct Mode{
    int v[98];
    vector<Cell> cells;
    int proj(int i,int j,int k)const{
        int h=label(i,j);
        return k==0?v[h]:k==1?v[49+h]:v[h]-v[49+h];
    }
    void validate()const{
        for(int z:v)assert(-1140<=z&&z<=1140);
        for(int h=0;h<49;h++)assert(abs(v[h]-v[h+49])<=1140);
        assert(proj(0,0,0)+proj(0,0,1)==1440);
        assert(abs(proj(0,0,2))<=360);
        for(int i=-9;i<=9;i++)for(int j=-18;j<=18;j++)if((i+j)%2==0){
            assert(proj(i,j,0)<=proj(i+1,j+1,0));
            assert(proj(i,j,1)<=proj(i+1,j-1,1));
            assert(proj(i,j,2)<=proj(i,j+2,2));
        }
    }
    Disk moved(Location l)const{
        int u=proj(l.i,l.j,0),w=proj(l.i,l.j,1);
        return {l.z(),{rat(u+w,1440),rt*rat(u-w,1440)},!l.i&&!l.j,!u&&!w};
    }
};
vector<Mode> modes;
void setup(){
    int k=0;
    for(int i=-3;i<=3;i++)for(int j=-6;j<=6;j++)
        if((i+j)%2==0&&abs(i)+abs(j)<=6)inside[i+3][j+6]=k++;
    assert(k==37);
    std::ifstream input("motions.txt");
    int n;assert((input>>n)&&n>0&&n<=256);
    modes.resize(n);
    for(auto& m:modes){
        for(int& z:m.v)assert((input>>z));
        m.validate();
    }
    for(int y=0;y<16;y++)for(int s=0;s<16;s++){
        int count;assert((input>>count)&&count>0&&count<=n);
        long long sum=0;
        while(count--){
            int a,w;assert((input>>a>>w)&&a>=0&&a<n&&w>=0&&w<=1000000000);
            sum+=w;
            auto speed=modes[a].moved({0,0}).velocity;
#ifdef MARKED
            for(bool special:{false,true}){Domain box(y,s,1,{1,0},speed,special);}
            I factor=120*weight[y*16+s]*rt*rat(w,1000000000)/(256*2*pi);
#else
            Domain box(y,s,1,{1,0},speed);
            I factor=240*weight[y*16+s]*rt*rat(w,1000000000)/(256*2*pi);
#endif
            modes[a].cells.push_back({y,s,factor.r});
        }
        assert(sum==1000000000);
    }
    std::string end;assert(!(input>>end)&&input.eof());
}
vector<Job> makeJobs(int l,int r){
    vector<Job> jobs;
    I ds=I(l,r)/1000000;
    for(int i=-37;i<=37;++i)for(int j=-63;j<=63;++j)if((i+j)%2==0){
        Location z{i,j};
        I dist=(z.z()-V{1,.25}).norm();
        if((dist-ds).lowabs()>1.3125)continue;
        Disk before{z.z(),zero,i==0&&j==0,true};
        for(const auto& mode:modes){
            auto disk=mode.moved(z);
            if(disk.stationary)continue;
            V speed=mode.moved({0,0}).velocity;
            vector<Disk> final{disk};
            for(int k=-1;k<=1;k++)for(int m:{-1,1}){
                Location other{i+k,j+(k==0?2:1)*m};
                int u=mode.proj(other.i,other.j,k==0?2:k==m?0:1);
                if((k?k:m)*u<0)final.push_back(mode.moved(other));
            }
#ifdef MARKED
            for(auto c:mode.cells)for(bool special:{false,true})jobs.push_back({speed,before,final,c.factor,c.y,c.s,special});
#else
            for(auto c:mode.cells)jobs.push_back({speed,before,final,c.factor,c.y,c.s});
#endif
        }
    }
    return jobs;
}

#include <queue>
#include <omp.h>
struct Span{int l,r,pl,pr;};
vector<Span> radial;
void read(){
    std::ifstream input("radial.dat");
    int at=0;
    Span s;
    while(input>>s.l>>s.r>>s.pl>>s.pr){
        assert(s.l==at&&s.r>s.l&&s.r<=60000000);
        radial.push_back(s);at=s.r;
    }
    assert(input.eof() && at==60000000);
}
struct Test{
    I fraction;
    double offset;
};
vector<Test> checkpoints(int l,int r){
    vector<Test> v;
    auto it=std::lower_bound(radial.begin(),radial.end(),l,[](Span s,int x){return s.r<=x;});
    for(;it!=radial.end()&&it->l<r;++it){
        Span s=*it;
        for(int x:{max(l,s.l),min(r,s.r)}){
            I mix=rat(x-s.l,s.r-s.l);
            v.push_back({rat(x-l,r-l),((I(s.pl)+(I(s.pr)-s.pl)*mix)/100000000).r});
        }
    }
    assert(!v.empty());
    return v;
}
double combined(const vector<Test>& tests,double left,double right){
    double high=-std::numeric_limits<double>::infinity();
    for(auto t:tests){
        I u=left+(I(right)-left)*t.fraction+t.offset;
        assert(std::isfinite(u.r));high=max(high,u.r);
    }
    return high;
}

struct Node{
    int job,a,b,n;
    Contribution value;
    bool operator<(const Node& v)const{return value.score<v.value.score;}
};
struct Record{
    long long boxes=0;
    int segments=0,l=0,r=0;
    double best=-1.e6;
    void include(int x,int y,double value){
        segments++;
        if(value>best)best=value,l=x,r=y;
    }
    void add(Record rec){
        boxes+=rec.boxes;segments+=rec.segments;
        if(rec.best>best)best=rec.best,l=rec.l,r=rec.r;
    }
};
void check(Record& rec,const vector<Job>& jobs,int l,int r){
    Axis d{rat(l+r,2000000),rat(r-l,2000000)};
    auto tests=checkpoints(l,r);
    double L=0,R=0;
    std::priority_queue<Node> pending;
    auto push=[&](int j,int a,int b,int n){
        auto c=integrate(jobs[j],a,b,n,d);
        ++rec.boxes;
        L=up(L+c.left);R=up(R+c.right);
        if(c.score>0&&n<8192)pending.push({j,a,b,n,c});
    };
    for(int j=0;j<(int)jobs.size();j++)push(j,jobs[j].row,jobs[j].col,1);
    for(int count=0;;){
        double u=combined(tests,L,R);
#ifdef MARKED
        if(u<0){
#else
        if(u<target){
#endif
            rec.include(l,r,u);
            return;
        }
        if(r-l>500&&count>int(jobs.size()/2+500)){
            int mid=(l+r)/2;
            check(rec,jobs,l,mid);check(rec,jobs,mid,r);return;
        }
        if(count>240000||pending.empty()){
            fprintf(stderr,"UNRESOLVED %d %d %.12g %.12g %.12g %d\n",l,r,u,L,R,count);
            rec.include(l,r,u);return;
        }
        int end=count+max(5,min(300,count/8));
        while(count<end && !pending.empty()){
            auto v=pending.top();pending.pop();
            L=up(L-v.value.left);R=up(R-v.value.right);
            for(int a=0;a<2;a++)for(int b=0;b<2;b++)
                push(v.job,2*v.a+a,2*v.b+b,2*v.n);
            ++count;
        }
    }
}
Record piece(int k){
    Record rec;
    int l=k*100000,r=l+100000;
    if(l==0){
        // Bound all losses by initial hits over this tiny range, using p's distance to the lattice.
        I cost=rat(240*8,10000)/rt;
        double u=combined(checkpoints(0,100),cost.r,cost.r);
#ifdef MARKED
        assert(u<0);rec.include(0,100,u);l=100;
#else
        assert(u<target);rec.include(0,100,u);l=100;
#endif
    }
    auto jobs=makeJobs(l,r);
    int width=l<3000000?500:l<4000000?2000:l<8000000?5000:12500;
    for(int x=l;x<r;x+=width)check(rec,jobs,x,min(r,x+width));
    return rec;
}
int main(){
    initialize();read();setup();
    constexpr int start=0,end=600;
    vector<Record> data(600);
    #pragma omp parallel for schedule(dynamic)
    for(int k=start;k<end;k++)data[k]=piece(k);
    Record total;
    for(auto v:data){assert(v.segments>0);total.add(v);}
    printf("blocks %d..%d  intervals %d  boxes %lld  largest upper %.12g at %d..%d ppm\n",
            start,end-1,total.segments,total.boxes,total.best,total.l,total.r);
#ifdef MARKED
    if(total.best>=0)return 1;
    printf("CERTIFIED mixed adjusted upper < 0 over [0,60]\n");
#else
    if(total.best>=target)return 1;
    printf("CERTIFIED D+R < %.12g over [0,60]\n", target);
#endif
}
