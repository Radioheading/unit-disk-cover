#pragma once
#include "cert17_io.hpp"
#include <omp.h>

namespace angular {
using LL = long long;
constexpr int N=1<<22;
constexpr int Q=1<<27;
constexpr int QM=1<<30;
struct Edge {
    int x,y,s,d;
    int extent() const {return (abs(y)*4+2)/3+abs(s)+abs(d);}
    int lo() const {return x-extent();}
    int hi() const {return x+extent();}
    Edge shift(int n)const{return {x+n,y,s,d};}
    Edge operator-(Edge t)const{return {x-t.x,y-t.y,s-t.s,d-t.d};}
};
struct Span {
    Edge l,r;
    int mid=0,rad=0;
    bool safe=false;
    Span shift(int n) const {return {l.shift(n),r.shift(n)};}
    bool positive()const{return (r-l).lo()>=0;}
};
// Edges have angular coordinates x + y(Y-mean) + s S + d D.
// Upper minorants of the initial hits can be used via signed gaps.
using List=vector<Span>;
struct Sets {List upper,miss,loss;};
struct Tile {
    Domain box;
    int id;
    I mean;
    int high,lowB,lowC,stretch;
    Tile(int iy,int ix,int ny,int nx,int c,V speed,I wb,I wc,bool primary)
        :box(iy,ix,ny,{1,0},speed,nx),id(c){
        auto w=box.cornerWeight;
        mean=(w[1]-w[0])/(w[0]+w[1]);
        assert(mean.mag()<=1./3+1.e-7);
        stretch=min(1370,1024+int(ceil(mean.mag()*1024)));
        I mass=(w[0]+w[1])*2*rt/(256.*ny*nx);
        high=primary?int(ceil((mass*Q).r)):0;
        I b=(2-(box.y.middle+box.y.half))/rt-root(1-sq(box.y.middle+box.y.half));
        double factor=b.l>0?max(0.,(1-.8*sq(box.y.half)/b).l):0;
        auto down=[&](I u){return max(0,int(floor((mass*factor*u*QM).l)));};
        lowB=down(-wb);lowC=down(-wc/2);
    }
};
struct Mesh {
    vector<Tile> tiles;
    void init(const Cert17& p,int ny,int nx,bool losses){
        for(int c=0;c<256;c++){
            for(int i=0;i<ny;i++)for(int j=0;j<nx;j++){
                bool first=true;
                for(auto u:p.by_cell[c]){
                    V v=p.modes[u.mid].moved(0,0,p.inside).velocity;
                    tiles.emplace_back(c/16*ny+i,c%16*nx+j,ny,nx,c,v,losses?u.wB:I(0),losses?u.wC:I(0),first);
                    tiles.back().id=u.mid;
                    first=false;
                    if(!losses)break;
                }
            }
        }
    }
};
// For the triple scan, enclose acos by the mean value theorem.
inline I lookup(double u){
    constexpr int M=65536;
    struct Point{I value,derivative;};
    if(u<0||u>.999)return acosUnitPt(u);
    static const auto lut=[](){
        vector<Point> v(M);
        for(int i=0;i<M-1;i++){
            I x=I(i,i+1)/M;
            v[i]={acosUnitPt(double(i)/M),-recip(root(1-sq(x)))};
        }
        return v;
    }();
    int i=int(u*M);
    return lut[i].value+lut[i].derivative*(I(u)-double(i)/M);
}
inline I quick(I u){return {lookup(u.r).l,lookup(u.l).r};}

struct AngularDisk:Projection{
    I phi;
    AngularDisk(const Domain&b,const Disk&z):Projection(b,z){
        phi=arg(center.x,center.y);
        if(phi.mid()<0)phi=phi+two_pi;
    }
};
struct Geometry{
    vector<double> radius;
    vector<vector<AngularDisk>> data;
    vector<vector<int>> shifted;
    vector<vector<AngularDisk>> moved;
    void prepare(const Cert17& p,const Mesh& m,double limit){
        struct Lat {int i,j;Disk init;};
        vector<Lat> lat;
        for(int i=-22;i<=22;i++)for(int j=-36;j<=36;j++)if((i+j)%2==0){
            V z={rt*i,j};I x=(z-V{1,.25}).norm();
            if(x.l<=up(limit+2.1))lat.push_back({i,j,{z,zero,false,true}});
        }
        auto d=[](const Lat&u){return (u.init.z-V{1,.25}).norm().mid();};
        sort(lat.begin(),lat.end(),[&](const Lat&a,const Lat&b){return d(a)<d(b);});
        for(auto&v:lat){
            radius.push_back(d(v));
            assert((v.init.z-V{1,.25}).norm().wid()<1.e-6);
        }
        int n=m.tiles.size();
        data.resize(n);shifted.resize(n);moved.resize(n);
        #pragma omp parallel for schedule(dynamic)
        for(int i=0;i<n;i++){
            auto&t=m.tiles[i];auto&x=data[i];auto&y=moved[i];
            x.reserve(lat.size());
            for(auto &v:lat){
                x.emplace_back(t.box,v.init);
                int h=-1;
                if(t.lowC||t.lowB){
                    auto z=p.modes[t.id].moved(v.i,v.j,p.inside);
                    if(!z.stationary){
                        h=y.size();y.emplace_back(t.box,z);
                    }
                }
                shifted[i].push_back(h);
            }
        }
    }
};

struct Rings{
    List inner,outer;
    void add(Axis d,const AngularDisk& z,I mean,bool init,bool needouter,List *copy=nullptr){
        HalfAngle h;
        if(!h.init(z,d))return;
        static const I scale=N/two_pi;
        auto center=z.phi;
        auto make=[&](const Arc& b,bool outer){
            Span t;
            for(int sign:{-1,1}){
                auto &q=sign<0?t.l:t.r;
                auto& h=b.half;
                I dy=(z.rotY+sign*h.dy)*scale,ds=(z.rotS+sign*h.ds)*scale,dd=sign*h.dd*scale;
                I x=(center+sign*h.middle+pad(z.angularError))*scale+dy*mean;
                if(dy.mag()*1.334+ds.mag()+dd.mag()>N*.16||x.mag()>2*N)return false;
                q.y=int(round(dy.mid()));q.s=int(round(ds.mid()));q.d=int(round(dd.mid()));
                x=x+pad((I((dy-q.y).mag())*(1+I(mean.mag()))+I((ds-q.s).mag())+(dd-q.d).mag()).r);
                q.x=outer==(sign>0)?int(ceil(x.r)):int(floor(x.l));
            }
            if(outer||t.l.x<=t.r.x)(outer?this->outer:this->inner).push_back(t);
            return true;
        };
        Arc b;
        if(init){
            h.get(b,false,quick);
            if(b.half.middle.l>z.angularError)make(b,false);
        }
        if(needouter||copy){
            h.get(b,true,quick);
            if(!make(b,true))outer.push_back({{0,0,0,0},{N,0,0,0}});
            if(copy)copy->push_back(outer.back());
        }
    }
    static bool less(Span a,Span b){return a.l.x+a.r.x<b.l.x+b.r.x;}
    List gaps() {
        if(inner.empty())return {{{0,0,0,0},{N,0,0,0}}};
        std::sort(inner.begin(),inner.end(),less);
        List g;
        auto l=inner.back().r.shift(-N);
        for(auto &s:inner){
            g.push_back({l,s.l});
            l=s.r;
        }
        return g;
    }
};
// A linear bound for max(A,B) using the chord of the positive part.
Edge combine(Edge a,Edge b,int sg) {
    Edge d=b-a;
    if(sg*d.x>=d.extent())return b;
    if(-sg*d.x>=d.extent())return a;
    int h=d.extent();
    auto interp=[&](int x){return int(round(double(x)*(h+sg*d.x)/(2*h)));};
    Edge t{a.x,a.y+interp(d.y),a.s+interp(d.s),a.d+interp(d.d)};
    t.x=sg>0?max(a.x+(a-t).extent(),b.x+(b-t).extent()):min(a.x-(a-t).extent(),b.x-(b-t).extent());
    return t;
}
// Certified subsets of the complement of the outer arcs, clipped to
// the initial hit arcs for a loss column.
List gaps_lower(List &cover,const List *clip){
    static const Span all{{0,0,0,0},{N,0,0,0}};
    if(cover.empty())return clip?*clip:List{all};
    std::sort(cover.begin(),cover.end(),Rings::less);
    List out;
    int n=cover.size();
    for(int i=0;i<n;i++){
        Edge l=cover[i].r,r=i+1<n?cover[i+1].l:cover[0].l.shift(N);
        if(l.x>=r.x)continue;
        for(int j=0;j<n;j++){
            auto s=cover[j].shift(j>i?-N:0);
            if(s.r.hi()>l.lo())l=combine(l,s.r,1);
            if(s.l.lo()+N<r.hi())r=combine(r,s.l.shift(N),-1);
        }
        if(l.x>=r.x)continue;
        if(!clip){out.push_back({l,r});continue;}
        for(auto u:*clip){
            int off=(l.x+r.x-u.l.x-u.r.x+5*N)/(2*N)-2;
            auto v=u.shift(off*N);
            if(l.x>=v.r.x||r.x<=v.l.x)continue;
            Edge a=combine(l,v.l,1),b=combine(r,v.r,-1);
            if(a.x<b.x)out.push_back({a,b});
        }
    }
    return out;
}
using Column=vector<Sets>;
Column column(const Geometry&g,const Mesh&m,I d){
    Column col;col.reserve(m.tiles.size());
    int l=lower_bound(g.radius.begin(),g.radius.end(),d.l-2.05)-g.radius.begin();
    int r=upper_bound(g.radius.begin(),g.radius.end(),d.r+2.05)-g.radius.begin();
    Axis D{d.mid(),(d-d.mid()).mag()};
    for(int i=0;i<int(m.tiles.size());i++){
        auto&t=m.tiles[i];
        auto &u=col.emplace_back();
        Rings h,k;
        for(int j=l;j<r;j++){
            int n=g.shifted[i][j];
            bool need=t.lowC||t.lowB;
            h.add(D,g.data[i][j],t.mean,true,t.lowC>0,need&&n<0?&k.outer:nullptr);
            if(n>=0)k.add(D,g.moved[i][n],t.mean,false,true);
        }
        if(t.high)u.upper=h.gaps();
        if(t.lowC)u.miss=gaps_lower(h.outer,nullptr);
        if(t.lowB||t.lowC)u.loss=gaps_lower(k.outer,&h.inner);
        for(auto list:{&u.upper,&u.miss,&u.loss})for(auto &s:*list){
            assert(s.l.x<=s.r.x&&s.r.x-s.l.x<=N);
            int turns=(s.l.x+4*N)/N-4;
            s=s.shift(-turns*N);
            s.mid=(s.l.x+s.r.x)/2;
            s.rad=max(s.mid-min(s.l.lo(),s.r.lo()),max(s.l.hi(),s.r.hi())-s.mid);
            s.safe=s.positive();
            assert(s.rad>=0&&s.rad<=2*N);
            assert(s.l.x>=0&&s.l.x<N&&s.r.x<=2*N);
        }
    }
    return col;
}
struct Sum {
    LL value=0,slope=0,a=0,b=0;
    void add(const Sum& x){value+=x.value;slope+=x.slope;a+=x.a;b+=x.b;}
};
struct Bound{LL v,a,b,s;};
template<int B> struct Sweep {
    static constexpr int W=N/(2*B);
    static_assert(2*W*B==N);
    Sum base,jump[B+1];
    LL pad[B]{},pA[B]{},pB[B]{};
    int stretch;
    const int* distance=nullptr;
    bool needed(int t,int radius){
        int u=t&(N-1);
        return distance[(min(u,N-u)+W/2)/W]<=radius+W;
    }
    int edgeWidth(int a)const{return (LL(abs(a))*stretch+1023)/1024;}
    static int positive(int c,int H){
        if(c>=H)return c;
        if(c<=-H)return 0;
        return int((LL(H+c)*(H+c)+4*H-1)/(4*H));
    }
    LL budget=0;
    bool omitted=false;
    void edge(Edge p,Edge q,LL w){
        int x=p.x-q.x;
        // For t between 0 and half a turn, include copies -3..3.
        int n=(x+4*N)/N-4,rem=x-n*N;
        int l=4+n;
        base.value+=2*w*(LL(l)*(l-1)/2*N+LL(l)*rem);
        base.a+=2*w*l*p.d;base.b-=2*w*l*q.d;
        int sign=rem<=N/2?1:-1;
        int h=sign>0?rem:N-rem;
        int k=(h+W/2)/W;
        auto &j=jump[k];
        j.value-=w*h;j.slope+=w;
        j.a-=w*sign*p.d;j.b+=w*sign*q.d;
        if(w<0)return;
        int H=edgeWidth(p.y-q.y)+abs(p.s-q.s);
        int D=abs(p.d)+abs(q.d);
        if(H+D+W>=N/2){omitted=true;return;}
        if(distance&&distance[k]>H+D+W)return;
        auto penalty=[&](int i,int c,int step){
            for(;c+H>0;i+=step,c-=W){
                int u=i<0?-i-1:i<B?i:2*B-i-1;
                int e=positive(c,H);
                if(c>0&&D>0&&2*e>D){
                    int second=positive(c-2*D,H);
                    // Upper line of slope 1/2 on [c-2D,c], chosen only
                    // where its centre is better than the flat majorant.
                    if(2*(e-second)>D){
                        e=max(2*e-D,2*second+D);
                        LL l=w*sign*step;
                        pA[u]+=l*p.d;pB[u]-=l*q.d;
                        pad[u]+=w*e;
                        continue;
                    }
                }
                pad[u]+=2*w*e;
            }
        };
        penalty(k,D+h-k*W,1);penalty(k-1,D+k*W-h,-1);
    }
    void add(const List& a,const List& b,LL weight){
        if(!weight||omitted)return;
        assert(abs(weight)<=1000000&&a.size()<=512&&b.size()<=512);
        budget+=abs(weight)*a.size()*b.size();
        if(budget>24000000000LL){omitted=true;return;}
        for(auto &u:a)for(auto &v:b){
            if(weight<0&&!u.safe&&!v.safe)continue;
            if(distance&&!needed(u.mid-v.mid,u.rad+v.rad))continue;
            edge(u.l,v.l,-weight);edge(u.l,v.r,weight);
            edge(u.r,v.l,weight);edge(u.r,v.r,-weight);
        }
    }
    template<class Fn>void finish(Fn emit){
        for(int i=0;i<B;i++){
            base.add(jump[i]);
            auto a=pA[i],b=pB[i];
            emit(i,Bound{base.value+LL(i*W)*base.slope+(pad[i]+(a&1)+(b&1)+1)/2,base.a+a/2,base.b+b/2,base.slope*W});
        }
    }
};
template<int B> void build(const Mesh&m,const Column&a,const Column&b,Sweep<B>& high,Sweep<B>& neg){
    for(int i=0;i<int(m.tiles.size());i++){
        auto&t=m.tiles[i];auto&u=a[i];auto&v=b[i];
        high.stretch=neg.stretch=t.stretch;
        high.add(u.upper,v.upper,t.high);
        neg.add(u.loss,v.loss,-t.lowB);
        neg.add(u.loss,v.miss,-t.lowC);
        neg.add(u.miss,v.loss,-t.lowC);
    }
}
}
