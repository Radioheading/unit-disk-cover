#include "motions.hpp"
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
        if(u<target){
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
        assert(u<target);rec.include(0,100,u);l=100;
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
    if(total.best>=target)return 1;
    printf("CERTIFIED D+R < %.12g over [0,60]\n", target);
}
