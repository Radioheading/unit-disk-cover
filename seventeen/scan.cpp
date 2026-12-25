#include "cert17_io.hpp"
#include "outer.hpp"
#include "angular.hpp"
#include "profile.hpp"
#include <iomanip>
#include <unordered_map>
using LL=long long;
using Tri=array<int,3>;
vector<outer::Row> rows;
int K;
int key(int i,int j){
    if(i>j)std::swap(i,j);
    return i*K-i*(i+1)/2+j;
}
double H(const Side&a,const Side&b,Angle t){
    auto &r=rows[key(a.bin,b.bin)];
    int hi=0;
    for(int k=t.l/(R/outer::P);k<=t.r/(R/outer::P);k++)hi=max(hi,int(r[k]));
    return up(hi/100.);
}
double shift;
vector<int> cuts(){
    auto g=outer::lengths();
    for(auto &a:cert.ancs)for(auto x:{a.aL_ppm,a.aR_ppm})if(x>2500&&x<outer::last)g.push_back(x);
    for(auto x:cert.knots_ppm)g.push_back(x);
    sort(g.begin(),g.end());g.erase(unique(g.begin(),g.end()),g.end());
    return g;
}
vector<Side> sides;
void initSides(const vector<int>&cut){
    sides.clear();
    for(int i=0;i+1<int(cut.size());i++)sides.emplace_back(cut[i],cut[i+1]);
}
using Big=__int128_t;
Big cube(Big x){return x>0?x*x*x:0;}
string str(Big x){
    string s;
    do{s.push_back(char('0'+x%10));x/=10;}while(x);
    reverse(s.begin(),s.end());return s;
}
Big volume(Tri p){
    auto [i,j,k]=p;
    auto &x=sides[i],&y=sides[j],&z=sides[k];
    int a=x.l,b=y.l,c=z.l,A=x.r,D=y.r,E=z.r;
    Big gross=Big(A-a)*(D-b)*(E-c);
    int sym=(i==k?6:(i==j||j==k?2:1));
    auto cap=[&](int u){return cube(u-a-b)-cube(u-A-b)-cube(u-a-D)+cube(u-A-D);};
    Big v=gross*(12/sym)-(cap(E)-cap(c))*(i==j?1:2);
    assert(v>=0);return v;
}
LL evaluations=0,leaves=0;
Big leftVolume;
const Big full=2*cube(outer::last-2500)-cube(outer::last-5000);
double t0;
void report(const vector<Tri>&left,bool final=false){
    Big v=0;
    LL positive=0,band[7]{};
    for(auto p:left){
        auto z=volume(p);positive+=z>0;
        v+=z;band[min(6,sides[p[2]].l/1000000)]++;
    }
    assert(v<=leftVolume);leftVolume=v;
    std::cout<<left.size()<<" remaining ("<<positive<<" positive volume), units "<<str(v)<<" / "<<str(full)
             <<" passed "<<std::setprecision(16)<<100*(1-(long double)v/full)<<"%\n";
    if(!left.empty()){
        std::cout<<"By longest side";
        for(auto n:band)std::cout<<" "<<n;
        std::cout<<std::endl;
    }
    std::cout<<std::setprecision(8)<<evaluations<<" box checks, "<<leaves<<" leaves, "
             <<omp_get_wtime()-t0<<" s"<<std::endl;
    if((final||left.size()<=4000000)&&!left.empty()){
        std::ofstream f(final?"remaining.txt":"current.txt");
        f<<sides.size()<<"\n";for(auto&s:sides)f<<s.l<<" ";f<<sides.back().r<<"\n";
        for(auto [i,j,k]:left)f<<i<<" "<<j<<" "<<k<<"\n";
        f.close();assert(f);
    }
}
bool coarse(const Side&a,const Side&b,const Side&c){
    double y=up(up(up(shift+a.base)+b.base)+c.base);
    double w=((a.v+b.v+c.v)/3).r;
    auto t=angle(a.d,b.d,c.d,false),u=angle(a.d,c.d,b.d,false),v=angle(b.d,c.d,a.d,false);
    double h=min({H(a,b,t),H(a,c,u),H(b,c,v)});
    y=up(y+up(w*h));
    y=up(y+cross(a,b,t));y=up(y+cross(a,c,u));y=up(y+cross(b,c,v));
    if(up(up(up(y+a.global)+b.global)+c.global)<0)return true;
    return up(up(up(y+a.anchor(b,c))+b.anchor(a,c))+c.anchor(a,b))<0;
}
vector<Tri> initial(const char*path){
    K=outer::lengths().size()-1;
    rows.resize(K*(K+1)/2);
    std::ifstream f(path,std::ios::binary);
    assert(f.read((char*)rows.data(),sizeof(outer::Row)*rows.size()));
    initSides(cuts());
    int n=sides.size();LL total=0;
    vector<vector<Tri>> bad(n);
    std::cout<<"Sides "<<n<<" ready at "<<omp_get_wtime()-t0<<std::endl;
    #pragma omp parallel for schedule(dynamic) reduction(+:total)
    for(int i=0;i<n;i++){
        auto &a=sides[i];
        for(int j=i;j<n;j++){
            auto &b=sides[j];
            for(int k=j;k<n&&sides[k].l<=a.r+b.r;k++){
                total++;
                if(!coarse(a,b,sides[k]))bad[i].push_back({i,j,k});
            }
        }
    }
    vector<Tri> left;
    for(auto&v:bad)left.insert(left.end(),v.begin(),v.end());
    std::cout<<total<<" checked in "<<omp_get_wtime()-t0<<" s\n";
    leaves=evaluations=total;leftVolume=full;report(left);return left;
}
#include "passes.hpp"
// Two nonnegative combinations of anchor and star inequalities. The second
// has extra knots. Lift the first piecewise-linear functions to their union.
void mix(std::ifstream& in){
    int p,d,n;
    assert((in>>p>>d>>n)&&0<p&&p<d&&d<=1000&&n==int(cert.ancs.size()));
    I first=rat(p,d),second=rat(d-p,d);
    auto read=[&](){return Cert17::dec9(in);};
    for(auto&a:cert.ancs){
        a.wt=first*a.wt+second*Cert17::dec9(in,true);assert(a.wt.l>0);
    }
    assert((in>>n)&&n>=0&&n<=128);
    for(int i=0;i<n;i++){
        AncCert17 a;
        assert((in>>a.aL_ppm>>a.aR_ppm>>a.closed_hi)&&2500<=a.aL_ppm&&
               a.aL_ppm<a.aR_ppm&&a.aR_ppm<=4500000&&!a.closed_hi);
        a.aL=rat(a.aL_ppm,1000000);a.aR=rat(a.aR_ppm,1000000);
        a.p1bx=read();a.p1by=read();a.p1sx=read();a.p1sy=read();
        a.ux=read();a.uy=read();a.r_avg=read();a.wt=second*read();
        assert(a.wt.l>0&&a.r_avg.l>.15&&a.r_avg.r<1);
        cert.ancs.push_back(a);
    }
    int m;assert((in>>n>>m)&&n>=2&&n<=64&&m>=1&&m<=512);
    vector<int64_t> cut(n);
    for(int i=0;i<n;i++){
        assert((in>>cut[i])&&cut[i]>=2500&&cut[i]<=outer::last);
        if(i)assert(cut[i-1]<cut[i]);
    }
    const auto &old=cert.knots_ppm;
    assert(cut.front()==old.front()&&cut.back()==old.back());
    assert(std::includes(cut.begin(),cut.end(),old.begin(),old.end()));
    for(auto&s:cert.stars){
        s.wt=s.wt*first;vector<I> v;
        for(auto x:cut){
            int r=std::lower_bound(old.begin(),old.end(),x)-old.begin();
            if(x==old[r])v.push_back(s.cvec[r]);
            else{
                I u=rat(x-old[r-1],old[r]-old[r-1]);
                v.push_back(s.cvec[r-1]+(s.cvec[r]-s.cvec[r-1])*u);
            }
        }
        s.cvec.swap(v);
    }
    cert.knots_ppm=cut;
    cert.knots.clear();for(auto k:cut)cert.knots.push_back(rat(k,1000000));
    for(int i=0;i<m;i++){
        StarCert17 s;assert((in>>s.order)&&s.order>=0&&s.order<=12);
        s.wt=second*read();assert(s.wt.l>0);
        for(int j=0;j<n;j++)s.cvec.push_back(read());
        cert.stars.push_back(s);
    }
    std::cout<<cert.ancs.size()<<" anchors, "<<cert.stars.size()<<" star squares, "<<n<<" knots"<<std::endl;
}

int main(int argc,char**argv){
    t0=omp_get_wtime();check_ieee_env();
    assert(argc==5);
    cert.load_moves("moves.txt");
    cert.load_cert(argv[1]);
    std::ifstream recipe(argv[4]);assert(recipe);
    mix(recipe);
    cert.validate_geometry();
    loadRadial(argv[2]);
    shift=(-cert.p0-cert.p1*mu17).r;
    prepareStars();prepareAnchors();
    auto left=initial(argv[3]);
    run(left,recipe);
    report(left,true);
    if(!left.empty()){
        std::cout<<"INCOMPLETE. No theorem claimed."<<std::endl;
        return 3;
    }
    std::cout<<"100.000% verified. 0 failed, 0 remaining."<<std::endl;
}
