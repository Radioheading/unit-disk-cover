#pragma once
#include "bounds17.hpp"
#include <omp.h>
#include <iostream>
#include <numeric>

// First pass only. Any two incident sides give a bound for a triple miss.
// Take the smaller of all available upper bounds.
namespace outer {
using LL=long long;
constexpr int N=1<<20,DEN=1<<22,B=2048,W=N/(2*B),P=512;
struct Tile{ V p;double hx,hy;int mass; };
vector<Tile> make(int ny,int nx){
    auto F=[](I y){return y*(4-y)-rt*(y*root(1-sq(y))+pi/2-acosUnit(y));};
    vector<Tile> t;
    LL sum=0;
    for(int i=0;i<ny;i++){
        I a=rat(i,2*ny),b=rat(i+1,2*ny);
        I l=root(1-sq(a)),r=root(1-sq(b)),w=(2-a)/rt-l,u=(2-b)/rt-r;
        I unit=(F(b)-F(a))*DEN/nx;
        assert(unit.l>0&&unit.r<DEN);
        for(int j=0;j<nx;j++){
            I L=r+u*j/nx,R=l+w*(j+1)/nx;
            int m=int(ceil(unit.r));sum+=m;
            t.push_back({{(L+R)*.5,(a+b)*.5},((R-L)*.5).r,((b-a)*.5).r,m});
        }
    }
    assert(sum<500000);
    return t;
}
struct Arcs{
    vector<int> x;
    bool full=false;
};
using Column=vector<Arcs>;
Column column(const vector<Tile>&tiles,I d){
    vector<V> disks;
    for(int i=-20;i<=20;i++)for(int j=-33;j<=33;j++)if(!((i+j)%2)){
        V q={rt*i,j};
        if(((q-V{1,.25}).norm()-d).lowabs()<1.5)disks.push_back(q);
    }
    Column data;
    I scale=N/two_pi;
    for(auto &t:tiles){
        vector<std::pair<int,int>> certain;
        for(auto q:disks){
            V v=q-t.p;
            if((v.norm()-d).lowabs()>(I(1)+t.hx+t.hy).r)continue;
            double L=-10,H=10;
            I phi=arg(v.x,v.y);
            for(int r:{-1,1})for(int s:{-1,1}){
                V a{v.x+r*t.hx,v.y+s*t.hy};
                I h=a.norm(),u=argNear(v.dot(a),v.det(a));
                auto cs=[&](I x){return (sq(h)+sq(x)-1)/(2*h*x);};
                double c=max(cs(d.l).r,cs(d.r).r);
                if(c>=1){L=H=0;break;}
                I w=acosUnit(max(c,0.));
                L=max(L,(u-w).r);H=min(H,(u+w).l);
            }
            if(L>=H)continue;
            int from=int(ceil(((phi+L)*scale).r)),to=int(floor(((phi+H)*scale).l));
            assert(abs(from)<2*N&&abs(to)<2*N);
            for(int k=-2;k<=2;k++){
                int l=max(0,from+k*N),r=min(N,to+k*N);
                if(l<r)certain.emplace_back(l,r);
            }
        }
        sort(certain.begin(),certain.end());
        auto& a=data.emplace_back();
        int p=0;
        for(auto [l,r]:certain){
            if(l>p){a.x.push_back(p);a.x.push_back(l);}
            p=max(p,r);
        }
        if(p<N){a.x.push_back(p);a.x.push_back(N);}
        assert(a.x.size()<=512);
    }
    return data;
}
struct Step{LL jump,delta,extra;};
using Row=array<uint16_t,P>;
inline int both(const vector<int>&a,const vector<int>&b){
    int k=0;
    for(size_t i=0,j=0;i<a.size()&&j<b.size();){
        int x=a[i+1],y=b[j+1];k+=max(0,min(x,y)-max(a[i],b[j]));
        if(x<=y)i+=2;
        if(y<=x)j+=2;
    }
    return k;
}
inline void compute(const vector<Tile>&tiles,const Column&A,const Column&Bc,Row&out){
    Step jump[B+1]{};
    LL v=0;
    for(size_t i=0;i<tiles.size();i++){
        auto &a=A[i].x,&b=Bc[i].x;
        LL w=tiles[i].mass;
        v+=2*w*both(a,b);
        for(int x:a){
            LL m=-w;
            for(int y:b){
                int diff=abs(y-x),t=min(diff,N-diff),h=t&(W-1);
                auto &s=jump[t/W];
                s.jump+=m;
                s.delta+=m*(W-h);
                s.extra+=max(-m,0LL)*h*(W-h);
                m=-m;
            }
            w=-w;
        }
    }
    LL slope=0;
    for(int i=0;i<P;i++){
        LL hi=0;
        for(int j=i*(B/P);j<(i+1)*(B/P);j++){
            auto a=jump[j];
            LL end=v+slope*W+a.delta;
            slope+=a.jump;
            hi=max(hi,max(v,end)+(a.extra+W-1)/W);
            v=end;
        }
        assert(hi>=0&&hi<(1LL<<52));
        double x=up(up(double(hi)*408000.)/(2.*N*DEN));
        assert(x>=0&&x<65535);
        out[i]=uint16_t(ceil(x));
    }
    assert(slope+jump[B].jump==0);
}
constexpr int last=29400000;
vector<int> lengths(){
    vector<int> a{2500};
    for(int x=25000;x<=last;x+=25000)a.push_back(x);
    return a;
}
void generate(const char*path,int ny,int nx){
    auto t0=omp_get_wtime();
    auto tiles=make(ny,nx);
    vector<int> cut=lengths();
    int k=cut.size()-1;
    vector<Column> col(k);
    #pragma omp parallel for schedule(dynamic)
    for(int i=0;i<k;i++)col[i]=column(tiles,I(cut[i],cut[i+1])/1000000);
    std::cout<<k<<" lengths, "<<tiles.size()<<" tiles in "<<omp_get_wtime()-t0<<" s"<<std::endl;
    std::ofstream os(path,std::ios::binary);
    for(int l=0;l<k;l+=32){
        int h=min(k,l+32);
        vector<vector<Row>> rows(h-l);
        #pragma omp parallel for schedule(dynamic)
        for(int i=l;i<h;i++){
            rows[i-l].resize(k-i);
            for(int j=i;j<k;j++)compute(tiles,col[i],col[j],rows[i-l][j-i]);
        }
        for(auto&v:rows)os.write((char*)v.data(),sizeof(Row)*v.size());
        if(l%128==0||h==k)std::cout<<"Through row "<<h<<" in "<<omp_get_wtime()-t0<<" s"<<std::endl;
    }
    os.close();assert(os);
}
}
