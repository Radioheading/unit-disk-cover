#include <bitset>
using Pair=array<int,2>;
struct Value{
    uint16_t h,j;
};
template<int M>struct Table{
    static constexpr int unit=128,neg=16384;
    Value v[M];
    template<int B>void build(const angular::Mesh&m,const angular::Column&a,const angular::Column&b,const std::bitset<M>& active){
        using namespace angular;
        Sweep<B> h{},j{};
        int d[B+1];
        if(active.count()<M/2){
            for(auto&v:d)v=N;
            for(int i=0;i<B;i++)if(active[i])d[i]=d[i+1]=0;
            for(int i=1;i<=B;i++)d[i]=min(d[i],d[i-1]+h.W);
            for(int i=B-1;i>=0;i--)d[i]=min(d[i],d[i+1]+h.W);
            h.distance=j.distance=d;
        }
        angular::build(m,a,b,h,j);
        static_assert(B%M==0);
        auto upper=[](Bound z,int q){
            long long u=z.v+abs(z.a)+abs(z.b)+max(0LL,z.s);
            double f=up((double)u);
            return up(up(f*4080.)/(2.*N*q));
        };
        for(auto&t:v)t={uint16_t(h.omitted?65535:0),uint16_t(j.omitted?0:65535)};
        if(!h.omitted)h.finish([&](int i,Bound z){
            auto&x=v[i/(B/M)].h;
            int k=int(ceil(std::clamp(upper(z,Q)*unit,0.,65535.)));
            if(k==65535)h.omitted=true;
            x=uint16_t(max(int(x),k));
        });
        if(h.omitted)for(auto&t:v)t.h=65535;
        if(!j.omitted)j.finish([&](int i,Bound z){
            auto&x=v[i/(B/M)].j;
            int k=int(floor(std::clamp(dn(-upper(z,QM)/3)*neg,0.,65535.)));
            x=uint16_t(min(int(x),k));
        });
        if(h.distance)for(int i=0;i<M;i++)if(!active[i])v[i]={65535,0};
    }
};
void initMotion(){
    auto rule=gauss();I mass[16]{};
    for(int k=0;k<3200;k++){
        int row=k/200;
        auto g=rule[k%10];I y=(2*(k/10)+1+g.t)/1280;
        I z=((2-y)/rt-root(1-sq(y)))/16;
        mass[row]=mass[row]+z*(g.w*rt/640);
    }
    for(auto&v:mass)v=v+pad(1.e-14);
    cert.verify_dual_and_consolidate(mass);
}
struct Row {
    // Rows are sparse. Each retained block spans 1/64 of a half-turn.
    uint16_t pos[64]{};
    vector<Value> data;
    template<int B>void pack(const Table<B>&t,const std::bitset<B>&used){
        constexpr int length=B/64;
        int count=0;
        for(int i=0;i<B;i++)if(used[i]&&!pos[i/length]){
            pos[i/length]=count+1;
            count+=length;
        }
        data.resize(count);
        for(int k=0;k<64;k++)if(pos[k])
            std::copy_n(t.v+k*length,length,data.begin()+(pos[k]-1));
    }
    void get(Angle t,int bins,double &h,double &j)const{
        int hi=0,lo=65535;
        int block=bins/64;
        for(int i=t.l/(R/bins);i<=t.r/(R/bins);i++){
            int p=pos[i/block];if(!p)return;
            auto a=data[p-1+i%block];
            hi=max(hi,int(a.h));lo=min(lo,int(a.j));
        }
        if(hi<65535)h=min(h,double(hi)/128);
        j=min(j,-double(lo)/16384);
    }
};
using Key=uint64_t;
Key code(int i,int j){return (Key(i)<<32)|Key(j);}
struct Layer{
    int bins;
    vector<int> parent;
    std::unordered_map<Key,int> index;
    vector<Row> rows;
    void get(int i,int j,Angle t,double&h,double&neg)const{
        auto k=index.find(code(parent[i],parent[j]));
        if(k!=index.end())rows[k->second].get(t,bins,h,neg);
    }
    // Mode 1 only bounds triple misses. Modes 0, 2, 3, 4 and 5 also use losses.
    template<int B>void tabulate(const vector<Tri>&left,int ny,int nx,int lower,int upper,int mode){
        const double start=omp_get_wtime();
        const int n=sides.size();bins=B;
        parent.resize(n);std::iota(parent.begin(),parent.end(),0);
        vector<int> last(n,-1);
        vector<Pair> jobs;
        auto add=[&](int i,int j){
            if(sides[j].l<lower||sides[j].l>=upper)return;
            if(index.emplace(code(i,j),jobs.size()).second){
                jobs.push_back({i,j});
                last[i]=max(last[i],j);last[j]=max(last[j],j);
            }
        };
        for(auto [i,j,k]:left){
            if(mode!=4&&mode!=5)add(i,j);
            if(mode!=3&&mode!=5)add(i,k);
            if(mode==0||mode==5)add(j,k);
        }
        int total=jobs.size();
        int count=0;double limit=0;
        for(int i=0;i<n;i++)if(last[i]>=0){++count;limit=max(limit,sides[i].d.r);}
        std::cout<<"Angles "<<B<<" divisions "<<ny<<" x "<<nx<<" mode "<<mode
                 <<" columns "<<count<<" pairs "<<total<<std::endl;
        if(!total)return;
        std::sort(jobs.begin(),jobs.end(),[](Pair a,Pair b){return a[1]==b[1]?a[0]<b[0]:a[1]<b[1];});
        for(int k=0;k<total;k++)index.at(code(jobs[k][0],jobs[k][1]))=k;
        vector<std::bitset<B>> mask(total);
        auto mark=[&](int i,int j,int k){
            auto it=index.find(code(i,j));if(it==index.end())return;
            Angle t=angle(sides[i].d,sides[j].d,sides[k].d);
            for(int r=t.l/(R/B);r<=t.r/(R/B);r++)mask[it->second].set(r);
        };
        for(auto [i,j,k]:left){mark(i,j,k);mark(i,k,j);mark(j,k,i);}
        rows.resize(total);
        angular::Mesh mesh;mesh.init(cert,ny,nx,mode!=1);
        angular::Geometry geom;geom.prepare(cert,mesh,limit);
        vector<angular::Column> col(n);
        vector<int> built(n,0);
        int steps=0;
        for(int l=0;l<total;){
            int step=limit>7.1?max(720,12000/(ny*nx)):24000;
            int end=min(l+step,total);
            vector<int> active;
            for(int k=l;k<end;k++)for(int i:jobs[k])if(!built[i]){
                active.push_back(i);built[i]=1;
            }
            #pragma omp parallel for schedule(dynamic)
            for(int i=0;i<int(active.size());i++){
                int j=active[i];col[j]=angular::column(geom,mesh,sides[j].d);
            }
            #pragma omp parallel for schedule(dynamic)
            for(int k=l;k<end;k++){
                auto [i,j]=jobs[k];
                Table<B> t;
                t.template build<B>(mesh,col[i],col[j],mask[k]);
                rows[k].pack<B>(t,mask[k]);
            }
            if(end<total)for(int i=0;i<n;i++)if(last[i]<jobs[end][1]&&!col[i].empty())
                angular::Column().swap(col[i]);
            l=end;
            if(++steps%4==0||l==total)
                std::cout<<l<<" rows in "<<omp_get_wtime()-start<<" s"<<std::endl;
        }
    }
};
vector<Layer> layers;

// All child boxes have the same certificate columns as their parents.
// Split only intervals used by the current list. Use smaller intervals
// around the tangency at 2, especially on the lower side.
void refine(vector<Tri>&left,int small,int mid,int far,int cusp){
    vector<int> cuts,starts,par;
    vector<unsigned char> active(sides.size());
    for(auto p:left)for(int i:p)active[i]=1;
    for(int i=0;i<int(sides.size());i++){
        auto &a=sides[i];starts.push_back(cuts.size());
        auto push=[&](int l){cuts.push_back(l);par.push_back(i);};
        push(a.l);
        if(!active[i])continue;
        int d=max({0,2000000-a.r,a.l-2000000});
        int target=a.l<4600000?small:a.l<7000000?mid:far;
        target=min(target,max(cusp,d/2));
        if(a.r-a.l<=target)continue;
        int half=(a.l+a.r)/2;
        if(a.l==2000000&&half-a.l>2*target)push(a.l+target);
        push(half);
        if(a.r==2000000&&a.r-half>2*target)push(a.r-target);
    }
    starts.push_back(cuts.size());cuts.push_back(outer::last);
    for(auto &surface:layers){
        vector<int> v;
        for(int i:par)v.push_back(surface.parent[i]);
        surface.parent.swap(v);
    }
    initSides(cuts);
    vector<Tri> next;
    Big mass=0;
    for(auto [a,b,c]:left){
        for(int i=starts[a];i<starts[a+1];i++)for(int j=max(i,starts[b]);j<starts[b+1];j++)
            for(int k=max(j,starts[c]);k<starts[c+1];k++)if(cuts[i+1]+cuts[j+1]>=cuts[k]){
                next.push_back({i,j,k});
                mass+=volume(next.back());
            }
    }
    assert(mass==leftVolume&&next.size()>=left.size());
    leaves+=next.size()-left.size();
    left.swap(next);
    std::cout<<"Refined to "<<sides.size()<<" lengths, "<<left.size()<<" candidates"<<std::endl;
}

bool better(int i,int j,int k,int detail){
    auto&a=sides[i],&b=sides[j],&c=sides[k];
    double y=up(up(up(shift+a.base)+b.base)+c.base);
    double w=((a.v+b.v+c.v)/3).r;
    auto t=angle(a.d,b.d,c.d),u=angle(a.d,c.d,b.d),v=angle(b.d,c.d,a.d);
    double h=min({H(a,b,t),H(a,c,u),H(b,c,v)});
    auto query=[&](int x,int z,Angle g){
        double best=0;
        for(auto &l:layers)l.get(x,z,g,h,best);
        y=up(y+best);
    };
    query(i,k,u);query(j,k,v);
    y=up(y+cross(a,c,u));y=up(y+cross(b,c,v));
    double base=y,hh=h;
    query(i,j,t);
    y=up(y+up(w*h));
    y=up(y+cross(a,b,t));
    if(up(up(up(y+a.global)+b.global)+c.global)<0)return true;
    double p=b.anchor(a,c,true),q=c.anchor(a,b,true);
    y=up(up(y+p)+q);
    double g=a.anchor(b,c,true);
    if(up(y+g)<0)return true;
    if(!a.anchorsHere.empty()||detail>=2){
        double fixed=up(up(base+p)+q);
        int stride=detail==0?8:detail==1?2:1;
        for(int f=t.l;f<=t.r;f+=stride){
            int e=min(f+stride,t.r+1);
            I X=b.d*hull(cs[f],cs[e])-a.d*.5;
            I s=hull(cs[abs(R/2-f)],cs[abs(R/2-e)]);
            if(f<=R/2&&e>=R/2)s.r=1;
            double an=min(g,a.at(X,b.d*s,true));

            h=hh;y=fixed;
            query(i,j,{f,e-1});
            y=up(y+up(w*h));y=up(y+cross(a,b,{f,e-1}));
            if(up(y+an)>=0)return false;
        }
        return true;
    }
    return false;
}

void filter(vector<Tri>&left,int detail){
    LL n=left.size();evaluations+=n;
    vector<unsigned char> ok(n);
    #pragma omp parallel for schedule(dynamic,128)
    for(LL m=0;m<n;m++){
        auto [i,j,k]=left[m];
        ok[m]=better(i,j,k,detail);
    }
    LL to=0;
    for(LL i=0;i<n;i++)if(!ok[i])left[to++]=left[i];
    left.resize(to);
    report(left);
}

void run(vector<Tri>&left,std::ifstream&plan){
    initMotion();
    assert(plan);
    string cmd;
    while(!left.empty()&&plan>>cmd){
        if(cmd=="split"){
            int a,b,c,d;
            assert(plan>>a>>b>>c>>d);
            for(int k:{a,b,c,d})assert(1<=k&&k<=25000);
            refine(left,a,b,c,d);
        }else if(cmd=="check"){
            int detail;assert(plan>>detail&&detail>=0&&detail<=2);
            filter(left,detail);
        }else{
            int ny,nx,B,low,high,mode;
            assert(cmd=="bound"&&(plan>>ny>>nx>>B>>low>>high>>mode));
            assert(ny>=1&&ny<=32&&nx>=1&&nx<=32&&mode>=0&&mode<=5);
            auto&g=layers.emplace_back();
            auto make=[&](auto n){g.tabulate<decltype(n)::value>(left,ny,nx,low,high,mode);};
            if(B==1024)make(std::integral_constant<int,1024>{});
            else if(B==2048)make(std::integral_constant<int,2048>{});
            else if(B==4096)make(std::integral_constant<int,4096>{});
            else {assert(B==8192);make(std::integral_constant<int,8192>{});}
        }
    }
    std::sort(left.begin(),left.end());
}
