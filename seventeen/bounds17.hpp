#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <cfenv>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <limits>
#include <string>
#include <utility>
#include <vector>

using std::abs;
using std::array;
using std::max;
using std::min;
using std::string;
using std::vector;

#ifdef NDEBUG
#error Keep assertions enabled for formal certification!
#endif
static_assert(std::numeric_limits<double>::is_iec559 && sizeof(double) == 8);

inline double up(double x) {
    assert(std::isfinite(x));
#ifdef STANDARD_NEXT
    return std::nextafter(x, std::numeric_limits<double>::infinity());
#else
    std::uint64_t bits;
    std::memcpy(&bits, &x, 8);
    if (x == 0.0) bits = 1;
    else if (x < 0.0) --bits;
    else ++bits;
    std::memcpy(&x, &bits, 8);
    return x;
#endif
}
inline double dn(double x) { return -up(-x); }

struct I {
    double l, r;
    constexpr I(double x = 0.0) : l(x), r(x) {}
    constexpr I(double a, double b) : l(a), r(b) {}
    double mid() const { return (l + r) * 0.5; }
    double mag() const { return max(abs(l), abs(r)); }
    double lowabs() const { return max({0.0, l, -r}); }
    double wid() const { return up(r - l); }
};

inline I operator-(I a) { return {-a.r, -a.l}; }
inline I operator+(I a, I b) { return {dn(a.l + b.l), up(a.r + b.r)}; }
inline I operator-(I a, I b) { return {dn(a.l - b.r), up(a.r - b.l)}; }
inline I operator*(I a, I b) {
    double p = a.l * b.l, q = a.l * b.r, s = a.r * b.l, t = a.r * b.r;
    return {dn(min(min(p, q), min(s, t))), up(max(max(p, q), max(s, t)))};
}
inline I recip(I a) { assert(a.l > 0.0); return {dn(1.0 / a.r), up(1.0 / a.l)}; }
inline I operator/(I a, I b) { return a * recip(b); }
inline I sq(I a) { return {dn(a.lowabs() * a.lowabs()), up(a.mag() * a.mag())}; }
inline I root(I a) {
    assert(a.r >= 0.0);
    return {a.l > 0.0 ? dn(std::sqrt(a.l)) : 0.0, up(std::sqrt(a.r))};
}
inline I rat(int64_t a, int64_t b) {
    assert(b > 0 && b<=9007199254740992LL && a>=-9007199254740992LL && a<=9007199254740992LL);
    return I(static_cast<double>(a)) / I(static_cast<double>(b));
}
inline I pad(double r) { assert(r >= 0.0); return {-r, r}; }
inline I hull(I a, I b) { return {min(a.l, b.l), max(a.r, b.r)}; }

inline I atSeries(I x) {
    assert(x.mag() < 0.42);
    static const auto a = []() {
        array<I, 16> t;
        for (int i = 0; i < 16; ++i) t[i] = rat((i & 1) ? -1 : 1, 2 * i + 1);
        return t;
    }();
    I y = sq(x), p = a[15];
    for (int i = 14; i >= 0; --i) p = p * y + a[i];
    return p * x + pad(1.e-13);
}

const I pi = 16 * atSeries(rat(1, 5)) - 4 * atSeries(rat(1, 239));
const I two_pi = 2 * pi;
const I rt = root(I(3.0));
const I area_cell_tot = 2 * rt;
const I q_miss = 1 - pi / area_cell_tot;
const I mu17 = 17 * q_miss;

inline I angle90(I x, I y) {
    if (y.l > x.l) return pi * 0.5 - 2 * atSeries(x / (y + root(sq(x) + sq(y))));
    return 2 * atSeries(y / (x + root(sq(x) + sq(y))));
}

inline I acosUnitPt(double v) {
    I x(std::clamp(v, 0.0, 1.0));
    return angle90(x, root((1 - x) * (1 + x)));
}

inline I acosUnit(I x) {
    double lo = std::clamp(x.l, 0.0, 1.0), hi = std::clamp(x.r, 0.0, 1.0);
    if (lo == hi) return acosUnitPt(lo);
    return {acosUnitPt(hi).l, acosUnitPt(lo).r};
}

inline I acosFull(I x) {
    double lo = std::clamp(x.l, -1.0, 1.0), hi = std::clamp(x.r, -1.0, 1.0);
    auto at_pt = [](double v) -> I {
        return (v >= 0.0) ? acosUnitPt(v) : (pi - acosUnitPt(-v));
    };
    if (lo == hi) return at_pt(lo);
    return {at_pt(hi).l, at_pt(lo).r};
}

inline I cosSmall(I x) {
    assert(x.mag() < 3.15);
    static const auto c = []() {
        array<I, 17> a;
        a[0] = 1;
        for (int i = 1; i <= 16; ++i) a[i] = -a[i - 1] / (2 * i * (2 * i - 1));
        return a;
    }();
    I u = sq(x), p = c[16];
    for (int i = 15; i >= 0; --i) p = p * u + c[i];
    return p + pad(1.e-19);
}

inline I cosine(I x) {
    static const auto table = []() {
        array<I, 256> a;
        for (int i = 0; i < 256; ++i) a[i] = cosSmall(pi * min(i, 256 - i) / 128);
        return a;
    }();
    assert(x.mag() < 100000.0);
    int k = int(std::nearbyint(x.mid() * (128.0 / pi.mid())));
    I h = x - k * (pi / 128);
    assert(h.mag() < 0.013);
    int j = (k % 256 + 256) % 256;
    I u = sq(h);
    static const I c2 = rat(1, 24), c3 = rat(-1, 720), s1 = rat(-1, 6), s2 = rat(1, 120), s3 = rat(-1, 5040);
    I c = 1 + u * (-0.5 + u * (c2 + u * c3));
    I s = h * (1 + u * (s1 + u * (s2 + u * s3)));
    return table[j] * c - table[(j + 192) % 256] * s + pad(1.e-19);
}
inline I sine(I x) { return cosine(pi * 0.5 - x); }

template <int order>
inline I bessel(I x) {
    assert(x.l >= 0.0);
    if (x.l < 12.0) {
        assert(x.r < 12.01);
        I u = -sq(x) / 4, p = 1;
        for (int k = 32; k >= 1; --k) p = 1 + p * u / (k * (k + order));
        if (order) p = p * x / 2;
        return p + pad(1.e-18);
    }
    I a = 1, c = 0, s = 0;
    int n = x.l < 20 ? 18 : x.l < 40 ? 10 : x.l < 100 ? 7 : 5;
    I inv = recip(x);
    for (int k = 0; k < n; ++k) {
        I v = (k & 2) ? -a : a;
        if (k & 1) s = s + v; else c = c + v;
        if (order) {
            I t = v * (k + 0.5) * inv;
            if (k & 1) c = c + t; else s = s - t;
        }
        a = a * sq(I(2 * k + 1)) * inv / (8 * (k + 1));
    }
    I angle = x - pi * (order ? 0.75 : 0.25);
    I err = order ? a * (1 + (n + 0.5) * inv) : a;
    return root(2 / (pi * x)) * (c * cosine(angle) + s * sine(angle) + pad(err.r));
}

struct Node10 { I t, w; };
inline array<Node10, 10> gauss() {
    auto leg = [](I t, int n) {
        I a = 1, b = t;
        for (int i = 2; i <= n; ++i) { I c = ((2 * i - 1) * t * b - (i - 1) * a) / i; a = b; b = c; }
        return b;
    };
    array<Node10, 10> a;
    int j = 0;
    for (double x : {0.1488743389816312, 0.4333953941292472, 0.6794095682990244,
                     0.8650633666889845, 0.9739065285171717}) {
        I t = x + pad(1.e-12);
        assert(t.l > 0 && t.r < 1 && (j == 0 || t.l > a[j - 2].t.r));
        assert((leg(I(t.l), 10) * leg(I(t.r), 10)).r < 0);
        I w = 2 * (1 - sq(t)) / (100 * sq(leg(t, 9)));
        a[j++] = {t, w};
        a[j++] = {-t, w};
    }
    return a;
}

inline void check_ieee_env() {
    assert(std::fegetround() == FE_TONEAREST);
    assert(up(0.0) == std::numeric_limits<double>::denorm_min() && dn(up(0.0)) == 0.0);
    assert(up(-1.0) == std::nextafter(-1.0, 0.0) && up(1.0) == std::nextafter(1.0, 2.0));
    I atanErr = recip(I(33.0)), cosErr = 1;
    for (int k = 1; k <= 33; ++k) atanErr = atanErr * 0.42;
    for (int k = 1; k <= 34; ++k) cosErr = cosErr * 3.15 / k;
    assert(atanErr.r < 1.e-13 && cosErr.r < 1.e-19);
    assert((4 / (3 * rt)).r < 0.8 && root(sq(I(0.16)) + sq(I(0.25))).r < 0.3125);
}

// =========================================================================
// 2D Interval Vector, Contact Time, and One-Sided Arc Enclosures (from Proof16)
// =========================================================================
struct V {
    I x, y;
    V operator+(V b) const { return {x + b.x, y + b.y}; }
    V operator-(V b) const { return {x - b.x, y - b.y}; }
    V operator*(I s) const { return {x * s, y * s}; }
    I dot(V b) const { return x * b.x + y * b.y; }
    I det(V b) const { return x * b.y - y * b.x; }
    I norm() const { return root(sq(x) + sq(y)); }
};
const V east{1, 0}, zero{0, 0};

inline I argNear(I x, I y) {
    assert(x.l > 0.0);
    return 2 * atSeries(y / (root(sq(x) + sq(y)) + x));
}
inline I arg(I x, I y) {
    if (x.mag() >= y.mag()) return x.l > 0 ? argNear(x, y) : pi + argNear(-x, -y);
    return y.l > 0 ? pi * 0.5 + argNear(y, -x) : -pi * 0.5 + argNear(-y, x);
}

struct Linear {
    I middle, dy, ds, dd;
    I value(int code) const {
        return (middle + ((code & 1) ? dy : -dy)) + (((code & 2) ? ds : -ds) + ((code & 4) ? dd : -dd));
    }
    I deviation() const { return pad((I(dy.mag()) + ds.mag() + dd.mag()).r); }
};

struct Axis { I middle, half; };

struct Domain {
    Axis y, s, d;
    I l, w, lp, wp;
    V Q, Y, S;
    I tau, ty, ts;
    double ep, et;
    I cornerWeight[2];

    Domain(int a, int b, int n, Axis radial, V speed, int nx = 0)
        : y{rat(2 * a + 1, 64 * n), rat(1, 64 * n)},
          s{rat(2 * b + 1, 32 * (nx ? nx : n)), rat(1, 32 * (nx ? nx : n))},
          d(radial) {
        l = root(1 - sq(y.middle));
        w = (2 - y.middle) / rt - l;
        lp = -y.middle / l;
        wp = -recip(rt) - lp;
        I h = y.half;
        Q = {l + s.middle * w, y.middle};
        Y = {(lp + s.middle * wp) * h, h};
        S = {w * s.half, 0};
        ep = (0.8 * sq(h) * (1 - s.middle) + h * s.half * (wp.mag() + 0.8 * h)).r;
        I dotv = Q.dot(speed), A = speed.dot(speed), c = Q.dot(Q) - 1;
        I det = sq(dotv) - A * c;
        assert(dotv.l > 0.0 && det.l > 0.0);
        tau = c / (dotv + root(det));
        V z = Q - speed * tau;
        I den = z.dot(speed);
        ty = z.dot(Y) / den;
        ts = z.dot(S) / den;
        I rad = (Y - speed * ty).norm() + (S - speed * ts).norm() + ep;
        I err = (ep + 0.5 * sq(rad)) / den;
        double trial = (2 * err).r;
        et = ((ep + 0.5 * sq(rad + speed.norm() * trial)) / den).r;
        assert(et <= trial && (den - speed.norm() * (rad + speed.norm() * trial)).l > 0.0);
        I high = tau + I(ty.mag()) + ts.mag() + et;
        assert((high * rat(19, 12)).r < 0.7);
        auto width = [](I Yc) { return (2 - Yc) / rt - root(1 - sq(Yc)); };
        I L = width(y.middle - y.half), R = width(y.middle + y.half);
        cornerWeight[0] = (2 * L + R) / 12;
        cornerWeight[1] = (L + 2 * R) / 12;
    }
};

struct Disk {
    V z, velocity;
    bool origin, stationary;
};
struct Arc {
    V center;
    I rotY, rotS;
    double angularError;
    Linear half;
    double hint;
};

// The geometry is independent of the distance to the second site.
struct Projection {
    V center;
    I rotY,rotS,r,ry,rs,drErr,dx;
    double angularError;
    Projection(const Domain& B, const Disk& disk){
    V v = disk.velocity;
    V z = disk.z - B.Q + v * B.tau;
    r = z.norm();
    V Y = v * B.ty - B.Y, S = v * B.ts - B.S;
    double rho = disk.stationary ? B.ep : (B.ep + v.norm() * B.et).r;
    ry = z.dot(Y) / r; rs = z.dot(S) / r;
    I ty = z.det(Y) / r, ts = z.det(S) / r;
    I along = I(ry.mag()) + rs.mag() + rho, cross = I(ty.mag()) + ts.mag() + rho;
    I floor_r = r - along;
    assert(floor_r.l > 0.0);
    drErr = I(-rho, rho) + (I(0.0, sq(cross).r) / (2 * floor_r));
    if (disk.origin) { r = 1; ry = rs = drErr = 0; }
    dx = pad((I(ry.mag()) + rs.mag()).r) + drErr;
    center = z;
    rotY = ty / r;
    rotS = ts / r;
    I t = cross / floor_r;
    angularError = ((rho + t * along) / r + t * sq(t) / 3).r;
    }
};
struct HalfAngle {
    I c,dy,ds,dd,residual;
    double L,U;
    bool tangent;
    bool init(const Projection& p,Axis D){
        const auto &r=p.r,&ry=p.ry,&rs=p.rs,&drErr=p.drErr,&dx=p.dx;
        I d=D.middle,e=D.half;
    if ((r + dx - d - pad(e.r)).lowabs() > 1.0) return false;
    c = (sq(r) + sq(d) - 1) / (2 * r * d);
    I a = recip(d) - c / r, b = recip(r) - c / d;
    dy = a * ry; ds = a * rs; dd = b * e;
    I u = pad(e.r);
    residual = ((sq(d) - 1) / sq(r) * sq(dx) + (sq(r) - 1) / sq(d) * sq(u)
                  - ((sq(r) + sq(d) + 1) / (r * d) + 2 * (a * dx + b * u)) * dx * u)
                 / (2 * (r + dx) * (d + u)) + a * drErr;
    I range = c + Linear{c, dy, ds, dd}.deviation() + residual;
    if (range.l >= 1.0) return false;
    L = max(0.0, range.l); U = min(1.0, range.r);
    assert(U >= L);
        tangent=range.r<=1.0&&c.r<1.0;
        return true;
    }
    template<class F>void get(Arc& out,bool outer,F angle)const{
    I centerWidth = angle(c);
    out.hint = centerWidth.mid();
    if (outer) {
        if (!tangent) out.half = {angle(I(L)), 0, 0, 0};
        else {
            I k = -recip(root(1 - sq(c)));
            out.half = {centerWidth + k * residual.l, k * dy, k * ds, k * dd};
        }
    } else {
        if (U - L < 1.e-10) out.half = {angle(I(U)), 0, 0, 0};
        else {
            I left = angle(I(L)), right = angle(I(U)), k = (right - left) / (I(U) - L);
            out.half = {left + k * (c + residual.r - L), k * dy, k * ds, k * dd};
        }
    }
    }
};
template<bool outer>
inline bool arc(const Domain&B,const Disk&disk,Arc&out){
    Projection p(B,disk);
    HalfAngle h;
    if(!h.init(p,B.d))return false;
    h.get(out,outer,acosUnit);
    out.center=p.center;out.rotY=p.rotY;out.rotS=p.rotS;out.angularError=p.angularError;
    return true;
}

// =========================================================================
// Rigorous Outward-Rounded Upper Bound on Analytic Disk-Smoothed Anchor hex_hbar(x, y, r)
// Uses monotonicity of circle-circle intersection area + exact Lipschitz 2/(pi*r)!
// =========================================================================
inline double circle_inter_area_lo(I d, I r) {
    // Strictly decreasing in d -> evaluate at upper endpoint d.r for rigorous lower bound!
    I du(d.r);
    if (du.r >= (1 + r).l) return 0.0;
    if (du.r <= (1 - r).l) return (pi * sq(r)).l;
    I r2 = sq(r), d2 = sq(du);
    I c1 = (d2 + r2 - 1) / (2 * du * r);
    I c2 = (d2 + 1 - r2) / (2 * du);
    I term = (-du + r + 1) * (du + r - 1) * (du - r + 1) * (du + r + 1);
    I sqt = root(I(max(0.0, term.l), max(0.0, term.r)));
    I res = r2 * acosFull(c1) + acosFull(c2) - 0.5 * sqt;
    return max(0.0, res.l);
}

