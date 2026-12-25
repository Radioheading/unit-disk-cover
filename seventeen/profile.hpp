struct Lenses{
    double a[32769];
    double miss(V p)const{
        assert(p.x.mag()<20000&&p.y.mag()<20000);
        int m=int(round(p.x.mid())),n=int(round(p.y.mid()/rt.mid()));
        double h=1;
        for(int i=m-2;i<=m+2;i++)for(int j=n-1;j<=n+1;j++)if((i+j)%2==0){
            I dx=p.x-i,dy=p.y-rt*j;
            if(dx.mag()>=2||dy.mag()>=2)continue;
            double d=root(sq(dx)+sq(dy)).r;
            if(d<2)h=up(h-a[int(ceil(16384*d))]);
        }
        return h;
    }
    void build(I r){
        for(int i=0;i<=32768;i++)a[i]=(I(circle_inter_area_lo(i/16384.,r))/(pi*sq(r))).l;
    }
};
// Each array covers the rectangle [0,2] x [0,2 sqrt(3)] with periodic indices.
// Store upper bounds on the corner-translated dyadic squares.
struct Grid{
    static constexpr int D=512,stages=10;
    using Key=unsigned short;
    vector<Key> table;
    int key(int r,int i,int j)const{return (r*D+(i&(D-1)))*D+(j&(D-1));}
    void build(const Lenses &f,I radius){
        table.resize(stages*D*D);
        double err=(rat(2,D)*2/(pi*radius)).r;
        I inner=sq(1-radius),outer=sq(1+radius),area=pi*sq(radius);
        for(int i=0;i<D;i++)for(int j=0;j<D;j++){
            V p{(2*i+1.)/D,rt*(2*j+1)/D};
            double drift=err;
            if(radius.l>.6){
                // Enclose the gradient of the sum of lens areas.
                I gx=0,gy=0;
                for(int h=-2;h<=4;h++)for(int k=-2;k<=4;k++)if((h+k)%2==0){
                    I x=p.x-h+pad(1./D),y=p.y-rt*k+pad(rt.r/D);
                    I q=sq(x)+sq(y);
                    if(q.l>=outer.r||q.r<=inner.l)continue;
                    if(q.l<=0){gx=pad(100);continue;}
                    I t=root((outer-q)*(q-inner))/q;
                    gx=gx+t*x;gy=gy+t*y;
                }
                drift=min(drift,((I(gx.mag())+rt*gy.mag())/(D*area)).r);
            }
            double u=up(f.miss(p)+drift);
            assert(u>=0&&u<2);
            table[key(0,i,j)]=Key(ceil(u*32768));
        }
        for(int r=1;r<stages;r++){
            int m=1<<(r-1);
            for(int i=0;i<D;i++)for(int j=0;j<D;j++){
                auto at=[&](int x,int y){return table[key(r-1,x,y)];};
                table[key(r,i,j)]=max({at(i,j),at(i+m,j),at(i,j+m),at(i+m,j+m)});
            }
        }
    }
    double bound(V p)const{
        I x=p.x*(D/2),y=p.y*(D/2)/rt;
        assert(x.mag()<1.e7&&y.mag()<1.e7);
        int a=int(floor(x.l)),b=int(floor(x.r)),c=int(floor(y.l)),d=int(floor(y.r));
        int r=0;
        while(r<stages-1&&(2<<r)<=max(b-a,d-c))++r;
        int m=1<<r;
        auto at=[&](int x,int y){return table[key(r,x,y)];};
        int i=max(a,b+1-m),j=max(c,d+1-m);
        return max({at(a,c),at(a,j),at(i,c),at(i,j)})/32768.;
    }
};
vector<Grid> grid;

Cert17 cert;
vector<Lenses> lenses;

struct Anchor{
    V origin,axis,rate;
    double glob;
    I w,lip;
};
vector<Anchor> anchors;
void prepareAnchors(){
    int n=cert.ancs.size();
    grid.resize(n);lenses.resize(n);anchors.resize(n);
    #pragma omp parallel for schedule(dynamic)
    for(int i=0;i<n;i++){
        auto &a=cert.ancs[i];
        assert(a.r_avg.r<1&&a.closed_hi==0);
        lenses[i].build(a.r_avg);
        grid[i].build(lenses[i],a.r_avg);
        V axis{a.ux,a.uy};axis=axis*recip(axis.norm());
        anchors[i]={{a.p1bx,a.p1by},axis,{a.p1sx+axis.x*.5,a.p1sy+axis.y*.5},grid[i].table.back()/32768.,a.wt/3,2/(pi*a.r_avg)};
    }
}

constexpr int R=8192;
I cs[R+1];
struct Angle{int l,r;};
Angle angle(I x,I y,I z,bool exact=true){
    I t=recip(2*x*y);
    I c=(sq(x)+(y-z)*(y+z))*t;
    I d=1+(sq(x-y)-sq(z))*t;
    I e=(x+y-z)*(x+y+z)*t-1;
    double L=max({c.l,d.l,e.l}),U=min({c.r,d.r,e.r});
    if(exact){
        // cos decreases in z. Each one-variable stationary point
        // in x or y is a minimum. The joint minimum has x or y minimal.
        double low=2,high=-2;
        for(double a:{x.l,x.r})for(double b:{y.l,y.r}){
            I t=(sq(a)+sq(b)-sq(z))/(2*I(a)*b);
            low=min(low,t.l);high=max(high,t.r);
        }
        auto minimum=[&](double a,I b){
            I u=sq(a)-sq(z.r);
            if(u.r<=0)return;
            I v=root(u);
            if(v.r>=b.l&&v.l<=b.r)low=min(low,(v/a).l);
        };
        minimum(x.l,y);minimum(y.l,x);
        L=max(L,low);U=min(U,high);
    }
    assert(L<=U);
    auto index=[](double a,bool right){
        int lo=0,hi=R;
        while(hi-lo>1){
            int m=(lo+hi)/2;
            if(right?cs[m].r>=a:cs[m].l>a)lo=m;else hi=m;
        }
        return lo;
    };
    return {index(U,false),index(L,true)};
}
// For every pair of knots the cross term is a cosine polynomial.
struct Harmonic{
    array<I,13> b{};
    vector<double> u;
    void prepare(){
        I curvature;
        for(int i=1;i<=12;i++)curvature=curvature+i*i*b[i].mag();
        double err=(curvature*sq(pi/R)/8).r;
        u.resize(2*R);
        double prev=0;
        for(int i=0;i<=R;i++){
            I v=b[0];
            for(int j=1;j<=12;j++){
                int k=(i*j)%(2*R);
                v=v+b[j]*cs[min(k,2*R-k)];
            }
            if(i)u[R+i-1]=up(max(prev,v.r)+err);
            prev=v.r;
        }
        for(int k=R-1;k;k--)u[k]=max(u[2*k],u[2*k+1]);
    }
    double get(Angle t)const{
        double z=-1.e100;
        for(int i=t.l+R,j=t.r+R;i<=j;i/=2,j/=2){
            if(i&1)z=max(z,u[i++]);
            if(!(j&1))z=max(z,u[j--]);
        }
        return z;
    }
};
Harmonic star[64][64];
void prepareStars(){
    assert(cert.knots_ppm.front()==2500&&cert.knots_ppm.back()==outer::last);
    for(int i=0;i<=R;i++)cs[i]=cosine(pi*i/R);
    int n=cert.knots.size();
    #pragma omp parallel for schedule(dynamic)
    for(int i=0;i<n;i++)for(int j=i;j<n;j++){
        auto &s=star[i][j];
        for(auto&p:cert.stars){
            assert(p.order<=12);
            I &b=s.b[p.order];b=b+5*p.wt*p.cvec[i]*p.cvec[j];
        }
        s.prepare();
    }
}
struct Segment{int l,r;I a,b;};
vector<Segment> rad;
void loadRadial(const char *name){
    std::ifstream f(name);
    int n,l,r,k=2500;
    int64_t a,b;
    assert(f>>n);
    while(n--){
        assert(f>>l>>r>>a>>b);
        assert(l==k&&r>l&&r<=outer::last&&abs(a)<1LL<<38&&abs(b)<1LL<<38);
        rad.push_back({l,r,rat(a,100000000),rat(b,100000000)});
        k=r;
    }
    assert(k==outer::last);
}
struct Side{
    int l,r,bin,h;
    I d,v,t[2],diag[2];
    vector<int> anchorsHere;
    double base,global;
    Side(int L,int U):l(L),r(U),bin(l/25000),d(I(l,r)/1000000){
        assert(r<=(bin+1)*25000);
        assert((r<=100000||l>=100000)&&(r<=200000||l>=200000));
        v=-cert.g3-(l<200000?I():cert.v_pair[1])-(l<100000?rat(14,10000):I());
        assert(v.l>0);
        h=std::upper_bound(cert.knots_ppm.begin(),cert.knots_ppm.end(),l)-cert.knots_ppm.begin()-1;
        int a=cert.knots_ppm[h],b=cert.knots_ppm[h+1];assert(a<=l&&r<=b);
        global=0;
        for(int i=0;i<int(cert.ancs.size());i++){
            auto&p=cert.ancs[i];
            assert(l>=p.aL_ppm||r<=p.aL_ppm);
            assert(l>=p.aR_ppm||r<=p.aR_ppm);
            if(l>=p.aL_ppm&&l<p.aR_ppm){
                anchorsHere.push_back(i);
                global=up(global+((15*I(anchors[i].glob)-1)*anchors[i].w).r);
            }
        }
        for(int i:{0,1}){
            t[i]=rat((i?r:l)-a,b-a);
            for(auto &s:cert.stars){
                I f=s.cvec[h]+t[i]*(s.cvec[h+1]-s.cvec[h]);
                diag[i]=diag[i]+s.wt*sq(f);
            }
        }
        // Maximize a linear upper envelope plus a convex diagonal, segment by segment.
        auto p=std::lower_bound(rad.begin(),rad.end(),l,[](auto&s,int k){return s.r<=k;});
        double y=-1.e100;
        for(;p!=rad.end()&&p->l<r;p++){
            for(int k:{max(l,p->l),min(r,p->r)}){
                I u=rat(k-p->l,p->r-p->l),w=rat(k-l,r-l);
                I z=p->a+(p->b-p->a)*u;

                y=max(y,((z+diag[0]+(diag[1]-diag[0])*w)/3).r);
            }
        }
        assert(y>-100);base=y;
    }
    double anchor(const Side&b,const Side&c,bool fine=false)const{
        if(anchorsHere.empty())return 0;
        I X=(b.d-c.d)*(b.d+c.d)/(2*d);
        X={max(X.l,-.5*(b.d+c.d).r),min(X.r,.5*(b.d+c.d).r)};
        I Y=root((d+b.d+c.d)*(b.d+c.d-d)*(d+b.d-c.d)*(d+c.d-b.d))/(2*d);
        I t=sq(b.d)-sq(d*.5+X),u=(sq(b.d)+sq(c.d))*.5-sq(d*.5)-sq(X);
        I y=root({max(t.l,u.l),min(t.r,u.r)});
        Y={max(Y.l,y.l),min(Y.r,y.r)};
        return at(X,Y,fine);
    }
    double at(I X,I Y,bool fine)const{
        double total=0;
        for(int i:anchorsHere){
            auto &a=anchors[i]; V m=a.origin+a.rate*d;
            V A=a.axis*X,B=V{-a.axis.y,a.axis.x}*Y;
            double z=0;
            for(auto loc:{m+A+B,m+A-B,m-A+B,m-A-B}){
                double h=grid[i].bound(loc);
                if(fine){
                    V mid{loc.x.mid(),loc.y.mid()};
                    h=min(h,up(lenses[i].miss(mid)+(a.lip*(loc-mid).norm()).r));
                }
                z=up(z+h);
            }
            total=up(total+((I(z)*3.75-1)*a.w).r);
        }
        return total;
    }
};
double cross(const Side&a,const Side&b,Angle t){
    auto val=[&](int i,int j){return i<=j?star[i][j].get(t):star[j][i].get(t);};
    double f=val(a.h,b.h),g=val(a.h,b.h+1),p=val(a.h+1,b.h),q=val(a.h+1,b.h+1);
    double best=-1.e100;
    for(I x:a.t){
        I v=I(f)+x*(I(p)-f),w=I(g)+x*(I(q)-g);
        for(I y:b.t)best=max(best,(v+y*(w-v)).r);
    }
    return best;
}
