#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using I=int64_t;
struct Term{ I x,y,w; };
#ifdef MARKED
constexpr int sites=16, radius=998750;
#else
constexpr int sites=17, radius=1000000;
#endif
int T,cut;
I total,scale,checks,errors,largest;
I sq(I x){return x*x;}
I wrap(I u,I t){return abs((u+9*t)%(2*t)-t);}
vector<Term> tmp[26];
// Closed square with center (a,b/sqrt(3))/l and half sizes 1/l,1/(l*sqrt(3)).
void tile(I a,I b,I l,I fixed,const vector<Term>& v,int k){
    if(a+2<b)return;
    checks++;
    const I z=l/T;
    I worst=fixed;
    auto& u=tmp[k]; u.clear();
    for(auto w:v){
        I x=wrap(a+w.x*z,l),y=wrap(b+w.y*z,3*l);
        bool inside=false,maybe=false;
        for(int i=0;i<2;i++){
            if(3*sq(x+1)+sq(y+1)<3*sq((radius*l)/1000000))inside=true;
            if(3*sq(max(I(0),x-1))+sq(max(I(0),y-1))<=3*sq((radius*l)/1000000))maybe=true;
            x=l-x; y=3*l-y;
        }
        if(inside)continue;
        worst+=w.w;
        if(!maybe)fixed+=w.w; else u.push_back(w);
    }
    if(sites*worst-total<cut*scale){
        largest=max(largest,worst);return;
    }
    if(sites*fixed-total>=cut*scale||k==18){
        if(errors<10000)printf("%lld %lld %lld %lld\n",(long long)a,(long long)b,(long long)l,(long long)worst);
        errors++;return;
    }
    for(int i:{-1,1})for(int j:{-1,1})tile(2*a+i,2*b+j,2*l,fixed,u,k+1);
}
int main(){
    int n,d;
    assert(scanf("%d %d %d %d",&T,&n,&cut,&d)==4);
    assert(T>=2 && T<=128 && n>=1 && n<5000 && cut==14 && d>0 && d<=100000000);
    scale=12LL*d;
    vector<Term> v{{0,0,scale}};
    for(int i=0;i<n;i++){
        int a,b,w;
        assert(scanf("%d %d %d",&a,&b,&w)==3);
        assert(0<=b&&b<=a&&a<=T&&a>0&&(a+b)%2==0&&0<w&&w<=d);
        total+=12LL*w;
        for(int j=0;j<2;j++){
            for(int r=0;r<6;r++){
                v.push_back({a,b,w});
                int x=(a-b)/2;b=(3*a+b)/2;a=x;
            }
            b=-b;
        }
    }
    assert(total<=sites*scale);
    for(int a=1;a<2*T;a+=2)for(int b=1;b<=a;b+=2)tile(a,b,2*T,0,v,0);
    fprintf(stderr,"cap test %d tiles %lld failures %lld largest numerator %lld denominator %lld\n",cut,(long long)checks,(long long)errors,(long long)(sites*largest-total),(long long)scale);
    if(errors)return 1;
    assert(sites*largest-total<cut*scale);
}
