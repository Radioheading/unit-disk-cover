#include "cert17_io.hpp"
#include "outer.hpp"
#include <omp.h>
#include <queue>

constexpr int L_SM = 76, K_RAD = 176, M_COL = 2 * K_RAD + 1, PANELS = 320, J_GL = PANELS * 10;
static_assert(K_RAD >= 2 * L_SM && PANELS % 16 == 0);

struct PairRZ { I r, z; };
static I vertical_c[K_RAD + 1][J_GL];
static I areaCell[16];

inline I taper(int v) {
    int i = abs(v);
    if (i >= L_SM) return I(0.0);
    if (!i) return I(1.0);
    I a = pi / L_SM;
    return ((L_SM - i) * cosine(a * i) + sine(a * i) * cosine(a) / sine(a)) / L_SM;
}

struct Term1D { I f, c; };

// Reduce by the twelve lattice symmetries and sum shells of equal length.
void build_twoop_radial(Cert17& cert,
                        I& constant_op, vector<Term1D>& terms_op, double& tail_op) {
    auto rule = gauss();
    for (int r = 0; r < 16; ++r) areaCell[r] = I(0.0);

    // Precompute vertical cosines + exact areaCell[0..15]
    #pragma omp parallel for schedule(dynamic)
    for (int col = 0; col <= K_RAD; ++col) {
        for (int k = 0; k < J_GL; ++k) {
            auto v = rule[k % 10];
            I y = (2 * (k / 10) + 1 + v.t) / (4 * PANELS);
            vertical_c[col][k] = cosine((pi * col) * y);
            if (col == 0) {
                int row = k / (J_GL / 16);
                I h = root(1 - sq(y)), step = ((2 - y) / rt - h) / 16;
                I mass = v.w * rt / (2 * PANELS);
                areaCell[row] = areaCell[row] + step * mass;
            }
        }
    }
    for (int r = 0; r < 16; ++r) areaCell[r] = areaCell[r] + pad(1.e-14);
    I ap(0.0);
    for (int r = 0; r < 16; ++r) ap = ap + I(16) * areaCell[r];
    assert((ap - q_miss).lowabs() == 0.0);

    // Verify zero-LP dual feasibility & consolidate cell weights now that areaCell is enclosed!
    cert.verify_dual_and_consolidate(areaCell);

    // Build orbit list up to 176*pi
    struct Orbit { int i, j, v, mult; };
    vector<Orbit> orbs;
    for (int i = 1; i <= K_RAD; ++i)
        for (int j = 0; 2 * j <= i; ++j) {
            int v = i * i - i * j + j * j;
            if (4 * v <= 3 * K_RAD * K_RAD) orbs.push_back({i, j, v, (j == 0 || 2 * j == i) ? 6 : 12});
        }
    I Ctab[144];
    for (int i = 0; i < 144; ++i) Ctab[i] = cosine(pi * i / 72);

    constant_op = I(0.0);
    tail_op = 0.0;
    vector<I> coeff_op(3 * K_RAD * K_RAD / 4 + 1, I(0.0));
    for (size_t oi = 0; oi < cert.ops.size(); ++oi) {
        const auto& op = cert.ops[oi];
        vector<PairRZ> horiz((size_t)M_COL * J_GL);
        #pragma omp parallel for schedule(dynamic)
        for (int col = 0; col < M_COL; ++col) {
            I f = pi * col / rt;
            I inv = col ? recip(f) : I(0.0);
            for (int k = 0; k < J_GL; ++k) {
                int row = k / (J_GL / 16);
                auto v = rule[k % 10];
                I y = (2 * (k / 10) + 1 + v.t) / (4 * PANELS);
                I h = root(1 - sq(y)), step = ((2 - y) / rt - h) / 16;
                I mass = v.w * rt / (2 * PANELS);
                I old = col ? sine(f * h) : I(0.0);
                I R(0.0), Z(0.0);
                for (int i = 0; i < 16; ++i) {
                    I width = step;
                    if (col) {
                        I end = sine(f * (h + (i + 1) * step));
                        width = (end - old) * inv;
                        old = end;
                    }
                    R = R + width * op.r[row * 16 + i];
                    Z = Z + width * op.z[row * 16 + i];
                }
                horiz[(size_t)col * J_GL + k] = {R * mass, Z * mass};
            }
        }
        auto moment = [&](int i, int j) -> PairRZ {
            assert(abs(i) <= K_RAD && abs(j) < M_COL);
            const I* a = vertical_c[abs(i)];
            const PairRZ* c = &horiz[(size_t)abs(j) * J_GL];
            I R(0.0), Z(0.0);
            for (int k = 0; k < J_GL; ++k) { R = R + a[k] * c[k].r; Z = Z + a[k] * c[k].z; }
            return {R + pad(1.e-12), Z + pad(1.e-12)};
        };

        vector<I> m_coeff(orbs.size()), m_energy(orbs.size()), m_den(orbs.size());
        #pragma omp parallel for schedule(dynamic)
        for (size_t k = 0; k < orbs.size(); ++k) {
            int i = orbs[k].i, j = orbs[k].j;
            I R(0.0), Z(0.0), nu0(0.0), nu1(0.0), lam(0.0), rho(0.0);
            for (int rep = 0; rep < 3; ++rep) {
                PairRZ h = moment(i, 2 * j - i);
                R = R + h.r; Z = Z + h.z;
                int n = 0;
                for (int x = 0; x <= 24; ++x)
                    for (int y = 0; y <= x; ++y, ++n) {
                        I w = Ctab[abs(3 * i * x) % 144] * Ctab[abs((2 * j - i) * y) % 144];
                        if (n) nu0 = nu0 + w * op.nu[n - 1];
                        nu1 = nu1 + w * op.nu[n + 324];
                        lam = lam + w * op.alpha[n];
                        rho = rho + w * op.beta[n];
                    }
                int tmp = -j; j = i - j; i = tmp;
            }
            R = R / 3; Z = Z / 3;
            I p = taper(i), s = taper(j), t = taper(i - j);
            I sm = (p * s + p * t + s * t) / 9;
            I P = lam * sm, Qp = rho * sm;
            I den = 1 - P + 2 * Qp;
            assert(den.l > 0.0);
            m_den[k] = den;
            I f = 2 * pi * root(rat(orbs[k].v, 3));
            I H = -pi * bessel<1>(f) / (rt * f);
            I disk = pi * bessel<1>(f / 12) / (rt * f * 12);
            I F = (nu0 * H + nu1 * disk) * sm;
            I X = R + F, U = H + Z;
            I V_k = U - H / 12; // Exact cap=13 -> (13 - M)/12!
            m_coeff[k] = I(orbs[k].mult) * (sq(X + U + Qp * V_k) / den - sq(U) - 2 * U * R);
            m_energy[k] = I(orbs[k].mult) * sq(R);
        }

        I Er(0.0), Ez(0.0), Er2(0.0), EF(0.0), aa(0.0), bb(0.0);
        for (int c = 0; c < 256; ++c) {
            I h = areaCell[c / 16];
            Er = Er + op.r[c] * h;
            Ez = Ez + op.z[c] * h;
            Er2 = Er2 + sq(op.r[c]) * h;
        }
        for (int i = 0; i < SHIFTS17; ++i) {
            if (i) EF = EF + op.nu[i - 1] * (mu17 - 1);
            EF = EF + op.nu[324 + i] * 17 * pi / (144 * area_cell_tot);
            aa = aa + op.alpha[i];
            bb = bb + op.beta[i];
        }
        I X0 = 17 * Er + EF - op.b, U0 = mu17 - 2 + 17 * Ez;
        I V0 = U0 + 1 - (mu17 - 1) / 12, den0 = 1 - aa + 2 * bb;
        assert(den0.l > 0.0);
        double least = min(1.0, den0.l);
        I c_op = sq(X0 + U0 + bb * V0) / den0 - sq(U0) - 2 * U0 * (17 * Er - op.b);
        I residual = Er2 - sq(Er);
        I scale_op = op.wt / op.Omega;

        for (size_t k = 0; k < orbs.size(); ++k) {
            least = min(least, m_den[k].l);
            residual = residual - m_energy[k];
            coeff_op[orbs[k].v] = coeff_op[orbs[k].v] + scale_op * I(272) * m_coeff[k];
            c_op = c_op + I(17) * m_coeff[k];
        }
        assert(residual.l >= 0.0 && residual.r < 0.01);
        c_op = c_op + I(17) * residual;
        constant_op = constant_op + scale_op * c_op;
        tail_op = up(tail_op + (scale_op * I(272) * residual).r);
        std::printf("[TWO-OP %zu] wt=%.6f Omega=[%.8f,%.8f] ell_min=%.6f tail_272e=%.6e\n",
                    oi, op.wt.mid(), op.Omega.l, op.Omega.r, least, (scale_op * I(272) * residual).r);
    }

    for (int v=1;v<int(coeff_op.size());v++){
        if(coeff_op[v].mag()!=0)terms_op.push_back({2*pi*root(rat(v,3)),coeff_op[v]});
    }
    assert(orbs.size()==7139 && terms_op.size()==5058);
    std::printf("K=176, %zu orbits, %zu shells, weighted tail before decay <= %.10g\n",
                orbs.size(),terms_op.size(),tail_op);
}

struct Job1D {
    V speed;
    Disk before;
    vector<Disk> after;
    double factor;
    int row, col;
};

struct Contrib1D { double left, right, score; };

inline Contrib1D eval_job1d(const Job1D& job, int a, int b, int n, Axis d) {
    Domain B(a, b, n, d, job.speed);
    Arc src;
    if (!arc<true>(B, job.before, src)) return {0.0, 0.0, 0.0};
    double A[8], val[8];
    for (int k = 0; k < 8; ++k) {
        A[k] = max(0.0, src.half.value(k).r);
        val[k] = 2.0 * A[k];
    }
    double guess = 2.0 * src.hint;
    {
        for (const auto& disk : job.after) {
            Arc tgt;
            if (!arc<false>(B, disk, tgt)) continue;
            I m = arg(src.center.dot(tgt.center), src.center.det(tgt.center));
            Linear turn{m, tgt.rotY - src.rotY, tgt.rotS - src.rotS, 0};
            double err = up(src.angularError + tgt.angularError);
            double overlap[8], gain = 0.0;
            for (int k = 0; k < 8; ++k) {
                double R = tgt.half.value(k).l;
                double sep = up(turn.value(k).mag() + err);
                double len = dn(dn(A[k] + R) - sep);
                overlap[k] = min(2.0 * min(A[k], R), len);
                gain += overlap[k] * B.cornerWeight[k & 1].mid();
            }
            if (gain > 0.0) for (int k = 0; k < 8; ++k) val[k] = up(val[k] - overlap[k]);
            guess -= max(0.0, min(2.0 * min(src.hint, tgt.hint), src.hint + tgt.hint - abs(m.mid())));
        }
    }
    double mult = up(job.factor / (n * n));
    double totals[2] = {0.0, 0.0};
    for (int k = 0; k < 8; ++k) {
        double term = up(max(0.0, val[k]) * max(0.0, B.cornerWeight[k & 1].r));
        totals[k >> 2] = up(totals[k >> 2] + term);
    }
    double pri = 0.5 * (totals[0] + totals[1]) - max(0.0, guess) * B.w.mid();
    return {up(mult * totals[0]), up(mult * totals[1]), mult * max(pri, 0.0)};
}

// Upper chord of the weighted lost-hit probability on one mesh interval.
void bound_1d_spatial(const Cert17& cert, int l_ppm, int r_ppm,
                      double& L_out, double& R_out, double slack_target, int refine_budget) {
    I ds = I(l_ppm, r_ppm) / 1000000.0;
    Axis d_ax{rat(l_ppm + r_ppm, 2000000), rat(r_ppm - l_ppm, 2000000)};

    // Build all relevant jobs on [l_ppm, r_ppm]!
    vector<Job1D> jobs;
    constexpr int H_lat=21,J_lat=34;
    I mot_base_fac = (I(272) * rt) / (I(256) * two_pi);

    for (int i = -H_lat; i <= H_lat; ++i)
        for (int j = -J_lat; j <= J_lat; ++j)
            if ((i + j) % 2 == 0) {
                V z{rt * I(i), I(j)};
                I dist = (z - V{I(1.0), I(0.25)}).norm();
                if ((dist - ds).lowabs() > 1.35) continue;
                Disk before{z,zero,false,true};
                for (const auto& cm : cert.cell_mots) {
                    if (cm.wA.r <= 0.0) continue;
                    const auto& mode = cert.modes[cm.mid];
                    Disk moved = mode.moved(i, j, cert.inside);
                    if (moved.stationary) continue;
                    V speed = mode.moved(0, 0, cert.inside).velocity;
                    vector<Disk> final_d{moved};
                    for (int kk = -1; kk <= 1; ++kk)
                        for (int mm : {-1, 1}) {
                            int oi = i + kk, oj = j + (kk == 0 ? 2 : 1) * mm;
                            int u = mode.proj(oi, oj, kk == 0 ? 2 : (kk == mm ? 0 : 1), cert.inside);
                            if ((kk ? kk : mm) * u < 0) final_d.push_back(mode.moved(oi, oj, cert.inside));
                        }
                    jobs.push_back({speed, before, std::move(final_d), (mot_base_fac * cm.wA).r, cm.cell / 16, cm.cell % 16});
                }
            }

    struct Node {
        int j, a, b, n;
        Contrib1D v;
        bool operator<(const Node& o) const { return v.score < o.v.score; }
    };
    std::priority_queue<Node> pq;
    double L = 0.0, R = 0.0, est_slack = 0.0;
    auto push = [&](int j, int a, int b, int n) {
        auto c = eval_job1d(jobs[j], a, b, n, d_ax);
        L = up(L + c.left); R = up(R + c.right);
        if (c.score > 0 && n < 512) {
            est_slack += c.score;
            pq.push({j, a, b, n, c});
        }
    };
    for (int j = 0; j < (int)jobs.size(); ++j) push(j, jobs[j].row, jobs[j].col, 1);
    for (int it = 0; it < refine_budget && !pq.empty() && est_slack > slack_target; ++it) {
        auto v = pq.top(); pq.pop();
        est_slack -= v.v.score;

        L = up(L - v.v.left); R = up(R - v.v.right);
        for (int da = 0; da < 2; ++da)
            for (int db = 0; db < 2; ++db)
                push(v.j, 2 * v.a + da, 2 * v.b + db, 2 * v.n);
    }
    L_out=L;
    R_out=R;
}

// Lower affine bounds for the pair miss probability. The intersection area
// of two unit disks is convex and decreasing in their separation. Average
// over equal angular panels, majorizing the mean distance by its RMS.
constexpr int PANEL=1024, DEN=8192;
static I trig[31][PANEL];
static I tangent[2*DEN+1][2];
void init_lens(){
    for(int m=1;m<=30;m++){
        I h=pi/(2*m*PANEL);
        I sinc=sine(h)/h;
        for(int j=0;j<PANEL;j++)
            trig[m][j]=2*(1-cosine((2*j+1)*h)*sinc);
    }
    for(int i=0;i<=2*DEN;i++){
        I d=rat(i,DEN);
        I a=root(4-sq(d));
        tangent[i][0]=2*acosUnit(d/2)+d*a/2;
        tangent[i][1]=-a;
    }
}
std::pair<double,double> pair_lower(int l,int r){
    I a=rat(l,1000000),b=rat(r,1000000);
    I sL=0,sR=0;
    for(int i=0;i<=18;i++)for(int j=0;2*j<=i;j++){
        int v=i*i-i*j+j*j;
        I radius=2*root(I(v));
        if((radius-hull(a,b)).lowabs()>=2.)continue;
        if(!i)radius=0;
        int m=max(1,int(min(a.l,radius.l)));
        int n=i?PANEL:1;
        assert(m<=30);
        I x=0,y=0;
        for(int k=0;k<n;k++){
            I u=trig[m][k]*radius;
            I dl=root(sq(a-radius)+a*u);
            I dr=root(sq(b-radius)+b*u);
            int z=std::clamp(int((dl.mid()+dr.mid())*(DEN*.5)+.5),0,2*DEN);
            auto f=tangent[z];
            x=x+(f[0]+f[1]*dl);
            y=y+(f[0]+f[1]*dr);
        }
        int mult=i?((!j||2*j==i)?6:12):1;
        sL=sL+x*mult/(m*n);
        sR=sR+y*mult/(m*n);
    }
    return {(272*(2*q_miss-1+sL/area_cell_tot)).l,(272*(2*q_miss-1+sR/area_cell_tot)).l};
}

int main(int argc, char** argv) {
    if(argc==2){
        check_ieee_env();
        outer::generate(argv[1],32,8);
        return 0;
    }
    if (argc < 4) {
        std::fprintf(stderr, "Usage: radial17 <cert17.txt> <moves.txt> <y1d_17.dat>\n");
        return 1;
    }
    double t0 = omp_get_wtime();
    check_ieee_env();
    I worst=0;
    auto cap=[](I u){
        if(u.l>=1)return I(0);
        return (acosUnit(u)-u*root(1-sq(u)))/area_cell_tot;
    };
    for(int k=2;k<=9;k++){
        I b=rat(112*k-100,1000);
        I bound=(k+1)*q_miss+cap(b)+cap(b+rat(388,1000));
        assert(bound.r<.946);
        worst=hull(worst,bound);
    }
    std::printf("Projection check k=2..9, maximum upper %.12f < 0.946\n",worst.r);
    Cert17 cert;
    cert.load_moves(argv[2]);
    cert.load_cert(argv[1]);
    cert.validate_geometry();

    I constant_op;
    vector<Term1D> terms_op;
    double tail_op;
    build_twoop_radial(cert,constant_op,terms_op,tail_op);
    init_lens();
    vector<int> grid;
    auto range=[&](int start,int end,int step){
        assert(grid.empty() || grid.back()<start);
        for(int i=start;i<end;i+=step)grid.push_back(i);
    };
    range(2500,200000,500);
    range(200000,450000,750);
    range(450000,1950000,1250);
    range(1950000,1999500,500);
    range(1999500,2000500,50);
    range(2000500,2050000,500);
    range(2050000,3700000,1250);
    range(3700000,4600000,1250);
    range(4600000,11000000,2500);
    range(11000000,29400000,6250);
    grid.push_back(29400000);
    int n_pts=grid.size(),n_seg=n_pts-1;
    std::printf("%d radial intervals. Starting Bessel sums at %.3f s\n",n_seg,omp_get_wtime()-t0);std::fflush(stdout);
    auto eval_rad_pt = [&](int x_ppm, const I& c_base, const vector<Term1D>& trms) -> I {
        I x = rat(x_ppm, 1000000);
        I s = c_base;
        for (const auto& t : trms) s = s + t.c * bessel<0>(t.f * x);
        return s;
    };
    auto eval_rad_err = [&](int l_ppm, int step_ppm, const vector<Term1D>& trms, double tl) -> double {
        I d = rat(l_ppm, 1000000);
        I u = pi * K_RAD * d;
        I err = I(tl) * (u.l > 0.0 ? min(1.0, root(2 / (pi * u)).r) : 1.0);
        I sum(0.0);
        for (const auto& t : trms) {
            I a = t.f * d;
            double c = 0.5;
            if (a.l > 1.0) c = min(c, (root(2 / (pi * a)) * (1 + (1 + 0.5 / a) / a)).r);
            sum = sum + t.c.mag() * sq(t.f) * c;
        }
        return (err + sum * sq(rat(step_ppm, 1000000)) / 8).r;
    };

    vector<I> rad_op_val(n_pts);
    #pragma omp parallel for schedule(dynamic,16)
    for(int i=0;i<n_pts;i++)rad_op_val[i]=eval_rad_pt(grid[i],constant_op,terms_op);
    vector<double> YL(n_seg),YR(n_seg);
    std::printf("Starting loss integration at %.3f s\n",omp_get_wtime()-t0);std::fflush(stdout);
    for(int j=0;j<n_seg;j+=512){
        int end=min(j+512,n_seg);
        #pragma omp parallel for schedule(dynamic,1)
        for(int i=j;i<end;i++){
            int l=grid[i],r=grid[i+1];
            double e=eval_rad_err(l,r-l,terms_op,tail_op);
            double sL,sR;
            int budget=l<4500000?7100:3700;
            bound_1d_spatial(cert,l,r,sL,sR,.0005,budget);
            auto g=pair_lower(l,r);
            assert(r<=cert.pair_edge_ppm || l>=cert.pair_edge_ppm);
            I w=cert.g2+cert.u_pair[l>=cert.pair_edge_ppm];
            assert(l>=100000||r<=100000);
            if(l<100000)w=w-rat(14,1000);
            assert(w.l>0);
            YL[i]=(rad_op_val[i]+e+sL-w*g.first).r;
            YR[i]=(rad_op_val[i+1]+e+sR-w*g.second).r;
        }
        std::printf("Through %d ppm in %.3f s\n",grid[end],omp_get_wtime()-t0);std::fflush(stdout);
    }
    FILE* fp = std::fopen(argv[3], "w");
    assert(fp);
    std::fprintf(fp, "%d\n", n_seg);
    for (int i = 0; i < n_seg; ++i) {
        assert(abs(YL[i])<100&&abs(YR[i])<100);
        int64_t qL = (int64_t)std::ceil(up(YL[i] * 1.e8));
        int64_t qR = (int64_t)std::ceil(up(YR[i] * 1.e8));
        assert(std::fprintf(fp, "%d %d %lld %lld\n", grid[i], grid[i + 1], (long long)qL, (long long)qR) > 0);
    }
    assert(!std::ferror(fp) && std::fclose(fp) == 0);
    std::printf("[DONE radial17] %d 1D intervals enclosed in %.2fs -> %s\n", n_seg, omp_get_wtime() - t0, argv[3]);
    return 0;
}
