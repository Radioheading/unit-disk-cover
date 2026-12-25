#pragma once
#include "bounds17.hpp"

constexpr int CAP17 = 13;
constexpr int SHIFTS17 = 325;

struct Mode17 {
    int v[98];
    int proj(int i, int j, int k, const int inside[7][13]) const {
        auto lbl = [&](int a, int b) {
            if (abs(a) <= 3 && abs(a) + abs(b) <= 6) return inside[a + 3][b + 6];
            for (int h = 0; h < 6; ++h) {
                if (a > 0 && -a <= b && b < a) return 37 + 2 * h + (b != -a);
                int t = (a + b) / 2; b = (b - 3 * a) / 2; a = t;
            }
            std::abort();
        };
        int h = lbl(i, j);
        return k == 0 ? v[h] : (k == 1 ? v[49 + h] : v[h] - v[49 + h]);
    }
    void validate(const int inside[7][13]) const {
        for (int z : v) assert(-1140 <= z && z <= 1140);
        for (int h = 0; h < 49; ++h) assert(abs(v[h] - v[h + 49]) <= 1140);
        assert(proj(0, 0, 0, inside) + proj(0, 0, 1, inside) == 1440);
        assert(abs(proj(0, 0, 2, inside)) <= 480);
        for (int i = -9; i <= 9; ++i)
            for (int j = -18; j <= 18; ++j)
                if ((i + j) % 2 == 0) {
                    assert(proj(i, j, 0, inside) <= proj(i + 1, j + 1, 0, inside));
                    assert(proj(i, j, 1, inside) <= proj(i + 1, j - 1, 1, inside));
                    assert(proj(i, j, 2, inside) <= proj(i, j + 2, 2, inside));
                }
    }
    Disk moved(int i, int j, const int inside[7][13]) const {
        int u = proj(i, j, 0, inside), w = proj(i, j, 1, inside);
        return {{rt * I(i), I(j)}, {rat(u + w, 1440), rt * rat(u - w, 1440)}, !i && !j, !u && !w};
    }
};

struct OpCert17 {
    int64_t wt_raw;
    I wt;
    I b;
    I nu[2 * SHIFTS17 - 1];
    I r[256], z[256], weight[256];
    I alpha[SHIFTS17], beta[SHIFTS17];
    I aA, aB, aC;
    int cell_mid[256];
    // Filled by radial17 after enclosing areaCell:
    I Omega;
    I W_cell[256];
};

struct W2ACert17 {
    int64_t lam_raw;
    I lam;
    I aA, aB, aC;
    int cell_mid[256];
};

struct AncCert17 {
    int64_t aL_ppm, aR_ppm;
    I aL, aR;
    int closed_hi;
    I p1bx, p1by, p1sx, p1sy, ux, uy, r_avg, wt;
};

struct StarCert17 {
    int order;
    I wt;
    vector<I> cvec;
};

struct CellMotWt {
    int cell, mid;
    I wA, wB, wC;
};

struct Cert17 {
    int inside[7][13];
    vector<Mode17> modes;

    I p0, p1, g2, g3;
    int64_t raw[8];
    int64_t pair_edge_ppm; // 200000 (= 0.20)
    I u_pair[2], v_pair[2];


    vector<OpCert17> ops;
    vector<W2ACert17> w2as;
    vector<AncCert17> ancs;
    vector<int64_t> knots_ppm;
    vector<I> knots;
    vector<StarCert17> stars;

    // Consolidated per-(cell, mid) weights (computed after Omega is enclosed!)
    vector<CellMotWt> cell_mots;
    vector<vector<CellMotWt>> by_cell;

    static I dec9(std::ifstream& in, bool nonneg = false) {
        int64_t x;
        assert((in >> x) && x >= -100000000000LL && x <= 100000000000LL);
        if (nonneg) assert(x >= 0);
        return x ? rat(x, 1000000000LL) : I(0.0);
    }

    void load_moves(const string& moves_path) {
        int k = 0;
        for (int i = -3; i <= 3; ++i)
            for (int j = -6; j <= 6; ++j)
                if ((i + j) % 2 == 0 && abs(i) + abs(j) <= 6) inside[i + 3][j + 6] = k++;
        assert(k == 37);
        std::ifstream fm(moves_path);
        assert(fm.good());
        modes.clear();
        Mode17 m;
        while (fm >> m.v[0]) {
            for (int a = 1; a < 98; ++a) assert(fm >> m.v[a]);
            modes.push_back(m);
        }
        assert(!modes.empty());
    }

    void load_cert(const string& cert_path) {
        std::ifstream in(cert_path);
        assert(in.good());
        int n_pts, cap;
        assert((in >> n_pts >> cap) && n_pts == 17 && cap == CAP17);
        auto tick=[&](int k){
            assert((in>>raw[k])&&abs(raw[k])<10000000000LL);
            return rat(raw[k],1000000000);
        };
        p0=tick(0);p1=tick(1);g2=tick(2);g3=tick(3);
        assert((in >> pair_edge_ppm) && pair_edge_ppm == 200000);
        for(int i=0;i<2;i++){u_pair[i]=tick(4+2*i);v_pair[i]=tick(5+2*i);}

        int n_ops, n_w2a;
        assert((in >> n_ops >> n_w2a) && n_ops >= 0 && n_ops <= 8 && n_w2a >= 0 && n_w2a <= 32);
        assert(n_ops==2&&n_w2a==4);
        int64_t sum_lam = 0;
        ops.resize(n_ops);
        for (int i = 0; i < n_ops; ++i) {
            auto& op = ops[i];
            assert((in >> op.wt_raw) && op.wt_raw > 0 && op.wt_raw <= 1000000000LL);
            sum_lam += op.wt_raw;
            op.wt = rat(op.wt_raw, 1000000000LL);
            op.b = dec9(in);
            for (auto& v : op.nu) v = dec9(in, true);
            for (auto& v : op.r) { v = dec9(in); assert(v.mag() <= 2.5); }
            for (auto& v : op.z) { v = dec9(in, true); assert(v.r <= 1.0); }
            for (int c = 0; c < 256; ++c) {
                I f = 1 - op.z[c];
                op.weight[c] = f * (f + 2 * (op.b - op.r[c]));
                assert(op.weight[c].l > 0.0 && op.weight[c].r <= 12.0);
            }
            for (auto& v : op.alpha) v = dec9(in, true);
            for (auto& v : op.beta) v = dec9(in, true);
            op.aA = dec9(in, true);
            op.aB = dec9(in); assert(op.aB.r <= 0.0);
            op.aC = dec9(in); assert(op.aC.r <= 0.0);
            for (int c = 0; c < 256; ++c) {
                assert((in >> op.cell_mid[c]) && op.cell_mid[c] >= 0 && op.cell_mid[c] < (int)modes.size());
            }
        }
        w2as.resize(n_w2a);
        for (int j = 0; j < n_w2a; ++j) {
            auto& w = w2as[j];
            assert((in >> w.lam_raw) && w.lam_raw > 0 && w.lam_raw <= 1000000000LL);
            sum_lam += w.lam_raw;
            w.lam = rat(w.lam_raw, 1000000000LL);
            w.aA = dec9(in, true);
            w.aB = dec9(in); assert(w.aB.r <= 0.0);
            w.aC = dec9(in); assert(w.aC.r <= 0.0);
            for (int c = 0; c < 256; ++c) {
                assert((in >> w.cell_mid[c]) && w.cell_mid[c] >= 0 && w.cell_mid[c] < (int)modes.size());
            }
        }
        // EXACT INTEGER CONVEXITY CHECK: sum(wt_op) + sum(lam_w2a) == 1.000000000!
        assert(sum_lam == 1000000000LL);

        int na;
        assert((in >> na) && na >= 0 && na <= 512);
        ancs.resize(na);
        for (int i = 0; i < na; ++i) {
            auto& a = ancs[i];
            assert((in >> a.aL_ppm >> a.aR_ppm >> a.closed_hi) && a.aL_ppm < a.aR_ppm);
            assert(2500<=a.aL_ppm&&a.aR_ppm<=4500000&&a.closed_hi==0);
            a.aL = rat(a.aL_ppm, 1000000LL);
            a.aR = rat(a.aR_ppm, 1000000LL);
            a.p1bx = dec9(in); a.p1by = dec9(in);
            a.p1sx = dec9(in); a.p1sy = dec9(in);
            a.ux = dec9(in); a.uy = dec9(in);
            a.r_avg = dec9(in, true); assert(a.r_avg.l >= 0.15);
            a.wt = dec9(in, true); assert(a.wt.l > 0.0);
        }

        int nk, ns;
        assert((in >> nk >> ns) && nk >= 2 && nk <= 64 && ns >= 0 && ns <= 512);
        knots_ppm.resize(nk); knots.resize(nk);
        for (int i = 0; i < nk; ++i) {
            assert(in >> knots_ppm[i]);
            if (i > 0) assert(knots_ppm[i] > knots_ppm[i - 1]);
            knots[i] = rat(knots_ppm[i], 1000000LL);
        }
        stars.resize(ns);
        for (int i = 0; i < ns; ++i) {
            assert((in >> stars[i].order) && stars[i].order >= 0 && stars[i].order <= 12);
            stars[i].wt = dec9(in, true); assert(stars[i].wt.l > 0.0);
            stars[i].cvec.resize(nk);
            for (int j = 0; j < nk; ++j) stars[i].cvec[j] = dec9(in);
        }
        string extra;
        assert(!(in >> extra) && in.eof());
    }

    // Validate EVERY active motion (integer monotonicity + contact inward crossing & tau*19/12 < 0.7)
    // and EVERY active smooth anchor (strict dist(p1, Lambda) + r_avg < 1 & dist(p2, Lambda) + r_avg < 1 over [aL, aR])!
    void validate_geometry() const {
        vector<bool> used_m(modes.size(), false);
        auto check_cell_mid = [&](int c, int mid) {
            if (!used_m[mid]) {
                modes[mid].validate(inside);
                used_m[mid] = true;
            }
            V speed = modes[mid].moved(0, 0, inside).velocity;
            Domain box(c / 16, c % 16, 1, {I(1.0), I(0.0)}, speed);
            (void)box;
        };
        for (const auto& op : ops)
            for (int c = 0; c < 256; ++c) check_cell_mid(c, op.cell_mid[c]);
        for (const auto& w : w2as)
            for (int c = 0; c < 256; ++c) check_cell_mid(c, w.cell_mid[c]);

        // Verify ALL active anchors strictly stay inside open unit disks over ALL of [aL, aR]!
        auto dist_lat_upper = [](I x, I y) -> double {
            int mf = (int)std::floor(y.mid() / rt.mid());
            int kf = (int)std::floor((x.mid() - y.mid() / rt.mid()) * 0.5);
            double best = 1e9;
            for (int dk = -1; dk <= 2; ++dk)
                for (int dm = -1; dm <= 2; ++dm) {
                    I cx = I(2 * (kf + dk) + (mf + dm));
                    I cy = rt * I(mf + dm);
                    I d = root(sq(x - cx) + sq(y - cy));
                    best = min(best, d.r);
                }
            return best;
        };
        for (const auto& a : ancs) {
            // The exact anchor uses a normalized direction.
            I unorm=root(sq(a.ux)+sq(a.uy));
            assert(unorm.l>.999&&unorm.r<1.001);
            I dx=a.ux/unorm,dy=a.uy/unorm;
            // Subdivide [aL, aR] into 400 subintervals
            int Nsub = 400;
            for (int s = 0; s < Nsub; ++s) {
                I t0 = rat(s, Nsub), t1 = rat(s + 1, Nsub);
                I bv = hull(a.aL + (a.aR - a.aL) * t0, a.aL + (a.aR - a.aL) * t1);
                I p1x = a.p1bx + bv * a.p1sx, p1y = a.p1by + bv * a.p1sy;
                I p2x = p1x + bv * dx, p2y = p1y + bv * dy;
                double d1 = dist_lat_upper(p1x, p1y);
                double d2 = dist_lat_upper(p2x, p2y);
                assert(up(d1 + a.r_avg.r) < 1.0);
                assert(up(d2 + a.r_avg.r) < 1.0);
            }
        }
    }

    // Check the count inequality without any optimization oracle.
    void verify_dual_and_consolidate(const I areaCell[16]) {
        // 1. Compute exact Omega and W_cell for every op!
        for (auto& op : ops) {
            I wp(0.0);
            for (int c = 0; c < 256; ++c) wp = wp + op.weight[c] * areaCell[c / 16];
            op.Omega = wp / q_miss;
            assert(op.Omega.l > 0.0);
            for (int c = 0; c < 256; ++c) {
                op.W_cell[c] = op.weight[c] / op.Omega;
            }
        }

        // 2. Consolidate per-(cell, mid) weights wA (>=0), wB (<=0), wC (<=0)!
        by_cell.assign(256, {});
        cell_mots.clear();
        for (int c = 0; c < 256; ++c) {
            // Merge identical mid in cell c
            vector<int> mids;
            for (const auto& op : ops) mids.push_back(op.cell_mid[c]);
            for (const auto& w : w2as) mids.push_back(w.cell_mid[c]);
            std::sort(mids.begin(), mids.end());
            mids.erase(std::unique(mids.begin(), mids.end()), mids.end());
            for (int mid : mids) {
                I wA(0.0), wB(0.0), wC(0.0);
                for (const auto& op : ops) {
                    if (op.cell_mid[c] == mid) {
                        I sc = op.wt * op.W_cell[c];
                        if (op.aA.r > 0.0) wA = wA + sc * op.aA;
                        if (op.aB.l < 0.0) wB = wB + sc * op.aB;
                        if (op.aC.l < 0.0) wC = wC + sc * op.aC;
                    }
                }
                for (const auto& w : w2as) {
                    if (w.cell_mid[c] == mid) {
                        if (w.aA.r > 0.0) wA = wA + w.lam * w.aA;
                        if (w.aB.l < 0.0) wB = wB + w.lam * w.aB;
                        if (w.aC.l < 0.0) wC = wC + w.lam * w.aC;
                    }
                }
                // Product of >=0 and <=0 is mathematically <=0; clip +denorm_min outward artifact
                wA.l = max(0.0, wA.l);
                wB.r = min(0.0, wB.r);
                wC.r = min(0.0, wC.r);
                assert(wA.l >= 0.0 && wB.r <= 0.0 && wC.r <= 0.0);
                CellMotWt cm{c, mid, wA, wB, wC};
                by_cell[c].push_back(cm);
                cell_mots.push_back(cm);
            }
        }
        // Every feasible local choice of the loss counts is covered by
        // independent minima. Each floor is taken before integer addition.
        int64_t least=1LL<<60;
        auto lower=[](I x)->int64_t{
            I y=x*1000000000.;
            assert(y.mag()<=1.e14);
            return int64_t(floor(y.l));
        };
        for(int c=0;c<256;c++)for(int m=1;m<=CAP17;m++){
            int64_t paid=0;
            for(auto &a:by_cell[c]){
                int64_t d=1LL<<60;
                for(int k=(m==1);k<=17-m;k++)
                    d=min(d,lower(a.wA*k+a.wB*(k*(k-1))+a.wC*(k*(m-1))));
                paid+=d;
            }
            if(m==1)for(auto &a:ops)paid+=lower(-a.wt*a.W_cell[c]);
            for(int i=0;i<3;i++){
                int j=4+2*(i==2);
                int64_t u=raw[j]-(i==0?14000000:0);
                int64_t v=raw[j+1]+(i==0?1400000:0);
                int64_t required=raw[0]+m*raw[1]+m*(m-1)*(raw[2]+u+(m-2)*(raw[3]+v));
                least=min(least,m*paid-required);
            }
        }
        std::printf("Count check: %zu motions, minimum surplus %lld ticks, deficit %lld ticks\n",
                     cell_mots.size(),(long long)least,max(0LL,-(long long)least));
        assert(least>=0);
    }
};
