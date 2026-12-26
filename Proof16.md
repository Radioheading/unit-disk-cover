# Sixteen sites covered by pairwise disjoint open unit disks

**Theorem (computer-assisted).** Every set of at most sixteen points in the Euclidean plane can be covered by a finite collection of open unit disks whose centers are at mutual distances at least two. Thus \(\sigma\ge16\).

The proof uses a triangular lattice, with a motion of its centers chosen according to the location of a single missed site. The main estimate pairs two nonnegative functions of the translated configuration. One counts weighted excess misses. The other uses the upper bound of thirteen misses from four half-period translations. Their correlation allows a larger coefficient on the first function's autocorrelation. A Fourier square completion then reduces the necessary inequality to a function of one pair distance. The verifier certifies a strict contradiction on the entire closed interval \([0,60]\).

From this directory run the following commands separately, in order.

    bash verify.sh
    bash verify.sh audit

The only certificate data are **weights.txt** and **motions.txt**. Each command builds both C++17 programs and regenerates the radial bounds. The audit command uses std::nextafter, UBSan and library assertions. The proof needs no LP solver, earlier covering result or sampling assumption. The interval arithmetic model is in Section 7.

## 1. A per-site inequality

Assume a smallest counterexample among sets of size at most sixteen. Its graph joining sites at distance at most four is connected. Otherwise cover each component by minimality and discard centers covering no site of that component. Centers from different components are then more than two apart. A spanning tree gives diameter at most 60. Repeat a site if necessary to get sixteen indices.

Use the lattice
\[
 \Lambda=\{(a,\sqrt3 b):a,b\in\mathbb Z,\ a+b\text{ even}\},\qquad A=2\sqrt3 .
\]
Its minimum spacing is two and its fundamental area is \(A\). Rotate the sites by a common uniform angle and translate by an independent uniform torus point \(x\) modulo \(\Lambda\). Write \(p_i\) for the resulting torus positions. The miss indicator \(H\) is one at distance at least one from the lattice and zero elsewhere. With probability measure on the torus, put
\[
 q=\int H=1-\pi/A,\qquad \mu=16q,\quad m=\mu-1,\qquad
 M=\sum_i H(p_i),\quad N=M-1,\quad S=\mathbf1_{\{M=1\}}.
\]
Every pose has \(M\ge1\), as otherwise the inverse isometry and removal of unused disks give a cover. In particular \(N\ge0\) with mean \(m\).

**Four translations.** At any fixed rotation, \(M\le13\) for almost every translation. To see this, tile the plane by side-two lattice triangles and subdivide each into four side-one triangles. The three corner triangles lie in the corresponding closed unit disks by convexity. Apart from null boundaries, a miss must therefore be in a central triangle. On the torus the finer tiling has four triangles of each orientation, of which exactly one is central. The four shifts in \((\Lambda/2)/\Lambda\) permute the four triangles of each orientation transitively, since they translate their vertices through the four half-period classes. Each site is consequently missed in at most one of the four poses, outside the union of the finitely many null exceptions. The four miss counts sum to at most sixteen. Three counts are at least one, proving the bound on the fourth.

For any bounded torus function \(v\) write
\[
 Z_v=\sum_i v(p_i),\qquad S_v=S Z_v .
\]
Use two bounded measurable real functions \(r,z\) vanishing off the miss region with \(0\le z\le H\). Define
\[
 h=H-z,\qquad U=M-2+Z_z,\qquad T=U+S_h,\qquad V=U+1-N/12.
\]
The key facts, valid almost everywhere, are
\[
                  T\ge0,\qquad V-T=1-S_h-N/12\ge0 .
\]
When \(M=1\) and site \(i\) is missed, \(T=0\) and \(V-T=z(p_i)\). When \(2\le M\le13\), the two quantities are \(M-2+Z_z\) and \((13-M)/12\), respectively. This makes both available for products with translates of one another.

Choose a real constant \(b\), a nonnegative bounded pose function \(F\), and set
\[
 C=Z_r-b,\qquad \omega=h\big(h+2(b-r)\big).
\]
The certificate checks \(\omega\ge0\). Expanding \(T=U+S_h\) gives a pointwise identity
\[
 T^2-2T(C+U)=S_\omega-U^2-2UC .
\]
Indeed \(S_h^2-2S_h C=S_\omega\) because at a singleton only the missed site contributes to \(Z_r\) and \(Z_h\).

Let \(P,Q\) be translation averages with finite, symmetric, nonnegative measures on the torus. Work at fixed rotation and let the inner product use torus probability. Write \(\lambda_k,\gamma_k\) for the real Fourier multipliers of \(P,Q\). The measures in Section 2 satisfy
\[
 \mathcal L=I-P+2Q,\qquad \ell_k=1-\lambda_k+2\gamma_k>0
\]
for every frequency, including zero, and \(\ell_k=1\) outside a finite set. Thus \(\mathcal L^{-1}\) is bounded. Set \(B=C+U+F+QV\). By expansion and the pointwise identity,
\[
\begin{split}
 &\int (S_\omega-U^2-2UC)+\langle B,\mathcal L^{-1}B\rangle \\
 &=\langle T-\mathcal L^{-1}B,\mathcal L(T-\mathcal L^{-1}B)\rangle
    +2\langle T,F\rangle+\langle T,PT\rangle+2\langle T,Q(V-T)\rangle\ \ge0.
\end{split}
\]
The first term is a sum of squares weighted by \(\ell_k\). The other three are nonnegative by positivity of the functions and measures. Translation invariance and Fubini allow the almost-everywhere bounds in each of these products. In particular the last term permits the total mass of \(P\) to exceed one, provided the combined multipliers of \(\mathcal L\) stay positive. Parseval and the rotation average yield
\[
 \boxed{0\le E S_\omega-E(U^2+2UC)+
 E_\theta\sum_k \frac{|\widehat B(k)|^2}{\ell_k}.}                 \tag{1}
\]
Here the hat is a Fourier coefficient in the translation variable at the indicated rotation.

## 2. Weights and translation measures

Read **weights.txt** in order, in units of \(10^{-9}\) except for counts and frequency indices. The entries are \(b\), 649 coefficients \(\nu\), 256 values of \(r\), 256 values of \(z\), 325 weights \(\alpha\), 325 weights \(\beta\), then a count and pairs of frequency index and weight. Frequencies are the indices divided by 20. The program checks \(|r|\le2\), \(0\le z\le1\) and \(0<\omega\le8\) on each miss cell. It also checks nonnegativity of the \(\nu,\alpha,\beta\) and frequency weights.

For the cells, interchange the two Cartesian axes to work with centers \((\sqrt3 i,j)\) of equal index parity. Fold a miss about its nearest center by the twelve lattice symmetries, using that center as origin. Up to null boundaries the sector is
\[
 0\le y\le1/2,\quad l=\sqrt{1-y^2},\quad w=(2-y)/\sqrt3-l,\qquad
 p=(l+s w,y),\quad 0\le s\le1 .
\]
Indeed the limiting Voronoi edge is \(\sqrt3 p_x+y=2\) between the horizontal ray and the 30 degree ray. The circle bound gives \(p_x\ge l\ge\sqrt3 y\) in this range. The unconditioned probability element for the twelve copies is \(d\eta=\sqrt3 w\,d(2y)\,ds\). Use a 16 by 16 equal subdivision of \((2y,s)\), in increasing order of the first index, then of the second. Off this miss region set \(r=z=0\). Choices on ties have no effect. Write \(\bar v=\int v\).

For translations return to the original axes. The 325 vectors are
\[
 t_{uv}=(u/24,v/(24\sqrt3)),\qquad 0\le v\le u\le24,
\]
ordered by increasing \(u\), then \(v\), starting at index zero. Use each translation averaged over its twelve rotations and reflections with multiplicity, followed by the same smoothing convolution described below. Denote these probability averaging operators by \(P_j\). Set
\[
 D_0(z)=\mathbf1_{\operatorname{dist}(z,\Lambda)<1/12},
 \qquad L_0=\sum_i D_0(p_i),
\]
\[
 F=\sum_{j=1}^{324}\nu_{j-1}P_j N+
   \sum_{j=0}^{324}\nu_{324+j}P_j L_0,
\]
\[
 P=\sum_{j=0}^{324}\alpha_jP_j,\qquad Q=\sum_{j=0}^{324}\beta_jP_j .
\]
All coefficients in these averages are nonnegative. In a counterexample \(N\) and \(L_0\) are nonnegative, so \(F\ge0\). Its mean is
\(\bar F=m\sum_{j=1}^{324}\nu_{j-1}+
 [16\pi/(144 A)]\sum_{j=0}^{324}\nu_{324+j}\).
For each fixed rotation,
\[
 \bar C=16\bar r-b,\quad \bar U=\mu-2+16\bar z,\quad
 \bar V=\bar U+1-m/12,\quad
 \bar B=\bar C+\bar U+\bar F+\gamma_0\bar V,
\]
with \(\lambda_0=\sum\alpha_j\), \(\gamma_0=\sum\beta_j\).

### A finite smoothing convolution

The characters have wave vectors \(k=\pi(i,(2j-i)/\sqrt3)\), with integer \(i,j\). This follows by pairing with \((2,0),(1,\sqrt3)\). In the two angle coordinates of the characters of indices \((1,0),(0,1)\), take the product of two copies of the probability density
\[
 \frac{2}{L}\left|\sum_{h=1}^{L-1}\sin(\pi h/L)e^{ih\theta}\right|^2
 \quad\text{relative to }d\theta/(2\pi),\qquad L=76.
\]
Average this product over the twelve lattice symmetries. Its positivity and unit mass are immediate by orthogonality and the sum of squared sines. For \(u=|n|<L\) the one-dimensional Fourier coefficient is
\[
 p_n=\frac{(L-u)\cos(\pi u/L)+\sin(\pi u/L)\cot(\pi/L)}{L}.
\]
It is zero for \(u\ge L\). This formula follows by multiplying the two finite sums, using twice the sine product as the difference of two cosines and summing the resulting cosine progression. Symmetry averaging gives
\[
 \mathcal K_{ij}=(p_i p_j+p_i p_{i-j}+p_j p_{i-j})/3 .
\]
Indeed the six rotations use successive applications of \((i,j)\mapsto(-j,i-j)\) and their negatives, and reflection gives the same three products. Thus all multipliers of both \(P\) and \(Q\) and all nonconstant Fourier coefficients used in \(F\) vanish for \(|k|>2\pi L\). For any two indices out of \(i,j,i-j\) of absolute value below \(L\), the norm form \(i^2-ij+j^2\) is at most \(3L^2\).

At frequency \((i,j)\) the multiplier of \(P_d\) for vector \(t_{uv}\) is \(\mathcal K_{ij}\) times
\[
 \tfrac13\sum_{(i',j')}\cos(\pi i'u/24)\cos(\pi(2j'-i')v/72),
\]
where the three terms start at \((i,j)\) and iterate the above map. Reflection and inversion turn exponentials into the indicated product. Call the resulting multipliers \(p_d(k)\). The verifier forms
\[
 \lambda_k=\sum_d\alpha_d p_d(k),\qquad
 \gamma_k=\sum_d\beta_d p_d(k),\qquad \ell_k=1-\lambda_k+2\gamma_k .
\]
For every orbit up through \(176\pi\) and for the constant it requires a strictly positive lower endpoint for \(\ell_k\). At all higher frequencies \(\ell_k=1\) by the support bound.

## 3. Reduction to radial functions

For a radial function \(g\), use \([g]\) for the average of \(g(d_{ij})\) over the 240 ordered pairs of distinct indices. Set \(J_0(z)=(2\pi)^{-1}\int_0^{2\pi}\cos(z\cos t)\,dt\) and \(J_1=-J_0'\). At each wave vector of length \(f>0\), the squared modulus of the sum of the sixteen site characters, averaged over rotation, is
\[
 16+240[J_0(f\,\cdot)] .
\]
Hence \(1/15+J_0(f d)\) has nonnegative pair average even at frequencies outside the reciprocal lattice. Let \(W(d)\) be the sum of these functions with the nonnegative frequency weights in the file.

At a nonzero reciprocal vector use the real Fourier coefficients
\[
 H_k=-\frac{\pi J_1(f)}{\sqrt3 f},\qquad
 D_k=\frac{\pi J_1(f/12)}{12\sqrt3 f},\qquad
 r_k=\widehat r(k),\quad z_k=\widehat z(k).
\]
The disk formula follows by polar integration using \((tJ_1(t))'=tJ_0(t)\), also obtained from the series in Section 5. Here and below, the subscripted coefficients of pose functions omit the common factor \(\sum_i\exp(i k\cdot R_\theta p_i^{\rm orig})\) where \(p_i^{\rm orig}\) are the original sites. Put
\[
 F_k=H_k\sum_{d=1}^{324}\nu_{d-1}p_d(k)
      +D_k\sum_{d=0}^{324}\nu_{324+d}p_d(k),
\]
\[
 U_k=H_k+z_k,\quad V_k=U_k-H_k/12,\qquad
 B_k=r_k+U_k+F_k+\gamma_k V_k ,
\]
\[
 c_k=B_k^2/\ell_k-U_k^2-2U_k r_k .
\]
In the last expression \(r_k\) is also the nonconstant coefficient of \(C\) with the same character sum suppressed. Parseval in the torus variable followed by the angular average turns the last two terms of (1) plus the nonnegative pair average \([W]\) into \([R]\), where
\[
 R(d)=\bar B^2/\ell_0-\bar U^2-2\bar U\bar C+W(d)+
      \sum_{k\ne0} c_k(16+240J_0(|k|d)).                       \tag{2}
\]
Every vector occurs individually. Beyond the finite smoothing cutoff \(F_k=\lambda_k=\gamma_k=0\), so \(c_k=(r_k+U_k)^2-U_k^2-2U_k r_k=r_k^2\). This proves absolute convergence since \(r\) is square integrable.

## 4. Repairing a singleton

Given a designated miss, its torus location is independent of rotation. Folding the location therefore leaves each partner direction individually uniform. For \(d=0\) the displacement is zero. The following motions use the interchanged axes of Section 2. All displacements are linear in time.

**motions.txt** starts with the number of motions. Each motion gives two successive lists of 49 integers, which after division by 720 give projections \(u,v\). The velocity is
\[
 V=((u+v)/2,\sqrt3(u-v)/2).
\]
The first 37 labels are individual centers with \(|i|\le3\), \(|i|+|j|\le6\), in lexicographic order with equal parity. The exterior has six rays and the six open sectors between them. For zero-based label \(37+2h+e\), iterate \((i,j)\mapsto((i+j)/2,(j-3i)/2)\) until \(i>0,-i\le j<i\). Here \(h\) is the number of iterations and \(e\) is zero on \(j=-i\), one otherwise. The operation rotates by minus 60 degrees, so these cases exhaust the exterior.

The dot products with steps \((\sqrt3,1),(\sqrt3,-1),(0,2)\) are \(\sqrt3\) times \(u,v,u-v\). The code checks by integers that each is nondecreasing along its own step. To see completeness write \(a'=(i+j)/2,b'=(i-j)/2\). The interior patch is \(\max(|a'|,|b'|,|a'+b'|)\le3\). Each step changes each of these three signed coordinates by at most one. Every edge touching the patch is tested. Exterior labels depend only on their three signs, counting zero separately. With neither endpoint on a ray the signs cannot change. With one endpoint on a ray one can replace it by the point at axial radius five (the maximum of the three absolute coordinates) on the same ray and take the same directed step, or reverse the step if that endpoint comes second. The two nonzero coordinates retain their signs and the remaining coordinate still changes from zero by the original increment. This gives the same pair of labels among the tested edges. The test rectangle for starting indices is \(|i|\le9, |j|\le18\).

On every contact, \(|z+t\Delta V|^2=4+2t z\cdot\Delta V+t^2|\Delta V|^2\ge4\) for \(t\ge0\). The checks \(|u|,|v|,|u-v|\le19/12\) imply \(|V|\le19/12\), by maximizing \(u^2-uv+v^2\) on this hexagon at its vertices. All noncontacts start at least \(2\sqrt3\) apart, so remain strictly over two for \(19t/12\le0.7\).

For each policy cell the remainder of the file gives a count and pairs of zero-based motion indices and weights in billionths, checked to be nonnegative and sum to one. For every selected motion let \(V_0\) be the velocity of the origin. Stop at the first inward solution \(\tau\) of \(|p-\tau V_0|=1\). Section 6 verifies an inward crossing and slack in the displacement test throughout each cell. If this was a singleton and all partners were still strictly covered at contact, a small further increase of time would cover the designated site too, while preserving all finitely many strict partner hits. This would give a cover by the moved centers after inverse isometry. Thus some initial hit is lost by contact. No strict interior is assumed at the instant the designated point reaches the boundary.

The torus coordinate selects the repair. All partners retain their planar positions relative to the designated site. Choose the common lattice translate and symmetry that put the designated point in its sector. Apply that same isometry to all the sites, retaining the full partner displacements. Only the initial packing is periodic.

For each designated index \(i\), condition on its folded location \(p\) in the miss sector. For any of the prescribed motions \(e\), the indicator of the event that all other sites are initially hit is bounded by the number of partners hit initially and missed at contact. When the event fails the bound is automatic. Average over the partner directions and then the prescribed probabilities \(\rho_e(p)\). With \(L_e(p,d)\) denoting the fraction of directions at distance \(d\) initially hit and missed at contact, summing the resulting inequalities with weight \(\omega(p)\) gives
\[
 E S_\omega\le[D],\qquad
 D(d)=240\int \omega(p)\sum_e\rho_e(p)L_e(p,d)\,d\eta .
\]
This uses the unconditioned measure on the sector. Uniformity of direction holds given the designated location alone. We never condition on the hits of the remaining sites when computing \(L_e\). No independence between partners is required. A counterexample therefore forces
\[
                        0\le [D+R].                             \tag{3}
\]
The verifier checks \(D(d)+R(d)<-3/64\) on the full closed interval \([0,60]\).

## 5. Enclosing the radial function

### Orbits and spatial coefficients

The code in radial.cpp takes the 30 degree sector \(i>0,0\le2j\le i\), with \(v=i^2-ij+j^2\), \(f=2\pi\sqrt{v/3}\) and \(4v\le3(176)^2\). This sector is between angles minus 30 degrees and zero. The multiplicity is six on its two rays and twelve in the interior. In this sector \(v\ge3i^2/4\), so \(i\le176\) suffices.

For \(r_k,z_k\), take \(v=r,z\) respectively and fold the spatial integral exactly as in Section 2. After the axis interchange the integrand in one of the three terms of the orbit average is
\[
 2\sqrt3\cos(\pi i' y)
  \int_{l(y)}^{l(y)+w(y)}v(X,y)\cos\big(\pi(2j'-i')X/\sqrt3\big)\,dX.
\]
Average these terms over the same three successive index pairs as before and integrate in \(y\) from 0 to \(1/2\). The inner integral splits into sixteen constant-weight intervals and uses sine differences, or lengths at zero frequency. The values called areaCell are the corresponding integrals for single cells with constant one at zero frequency. They depend only on the row.

For the outer integral use 320 equal panels aligned with the rows, with the ten-point Gauss–Legendre rule on each. In special.hpp, the Legendre three-term recurrence encloses the endpoint signs in ten disjoint brackets, proving that these contain all ten roots. We use the Gauss–Legendre formula, exact through degree 19 with positive weights \(2(1-t^2)/(100 P_9(t)^2)\) at roots of \(P_{10}\) on \([-1,1]\). The code encloses these weights by evaluating on the brackets.

Here is a direct remainder estimate. Continue the formula from each panel to the complex disk of radius \(1/128\) about its midpoint, retaining the row weights. On it \(|y|<0.51\), the square root is analytic and \(|l'|<0.6\). For fixed real \(s\in[0,1]\), \(X=(1-s)l+s(2-y)/\sqrt3\) therefore has \(|\Im X|\le0.6/128\), and \(|w|<3\). Both component frequencies are below 704 in absolute value. Writing the inner integral in the variable \(s\), the product of cosines has modulus at most \(\exp(704\cdot1.6/128)<10^4\). The input bounds give \(|v|\le2\). Thus \(2\cdot10^6\) bounds the full analytic integrand. The panel half-length is \(1/1280\), so the Cauchy estimate for the Taylor remainder after degree 19 is at most \(2\cdot10^6\,10^{-20}/0.9\). Both integration and the positive rule have total mass \(1/2\) over all panels. The code pads the sum for a moment by \(10^{-12}\). For an area cell the integrand is just \(2\sqrt3 w/16\), bounded by 1, and padding \(10^{-14}\) suffices.

### Bessel enclosures and bounds

For small positive \(x\) we evaluate
\[
 J_j(x)=(x/2)^j\sum_{n=0}^{\infty}
          \frac{(-x^2/4)^n}{n!(n+j)!},\qquad j=0,1.
\]
These series follow by integrating the exponential series and differentiating. The implementation uses Horner evaluation through \(n=32\). In the small branch \(x<12.01\) for these inputs. The remainder is bounded by \(7\cdot37^{33}/(33!)^2<10^{-18}\) by alternation. At zero the radial sum uses \(J_0(0)=1\).

For clarity we derive the large-argument enclosures. The representation
\[
 J_0(x)=\frac1\pi\int_{-1}^{1}\frac{e^{ixt}}{\sqrt{1-t^2}}\,dt
\]
can be deformed to the vertical half-lines from the two endpoints into the upper half-plane for \(x>0\). Use the branch positive inside the base interval. The top integral vanishes by exponential decay, and the little arcs at the endpoints vanish by the inverse square root bound. The left contribution is conjugate to the right. On the right, \(t=1+iu\) and \(1-t^2=-2iu(1+iu/2)\). Including the downward orientation on that side of the deformed path gives
\[
 J_j(x)=\frac{\sqrt2}{\pi}\Re\left[
 e^{i(x-\pi/4-j\pi/2)}
 \int_0^\infty e^{-xu}u^{-1/2}(1+iu)^j(1+iu/2)^{-1/2}\,du\right],
 \qquad j=0,1 .
\]
The second case follows by negative differentiation. In particular, with \(B(x)=\sqrt{2/(\pi x)}\),
\[
 |J_0(x)|\le B(x),\qquad |J_1(x)|\le B(x)(1+1/(2x)).
\]
The original angular representation also gives \(|J_0|\le1\), \(|J_0''|\le1/2\).

Expand only the inverse square root in powers of \(u\) through degree \(n-1\). The Taylor remainder is bounded by the modulus of its degree \(n\) term, since \(|1+iu/2|\ge1\) along the real integration ray and hence the modulus of each derivative is largest at zero. Integrating the powers with the gamma integral gives
\[
 J_j(x)= B(x)\Re\left[
 e^{i(x-\pi/4-j\pi/2)}
 \sum_{k=0}^{n-1}(-i)^k a_k\big(1+ij(k+1/2)/x\big)\right]+E,
\quad
 a_0=1,\quad a_{k+1}=a_k\frac{(2k+1)^2}{8(k+1)x}.
\]
The integrated remainder satisfies \(|E|\le B(x)a_n(1+j(n+1/2)/x)\). These are the terms and remainders in special.hpp. The number of terms can be chosen independently at each argument.

### Infinite tail and interpolation

The tail energy is enclosed by Parseval,
\[
 e=\int r^2-\left(\int r\right)^2-
      \sum_{0<|k|\le176\pi}r_k^2 .
\]
The first two integrals use the computed cell areas and the subtracted sum uses orbit multiplicities. For higher frequencies \(F_k=\lambda_k=\gamma_k=0\), so the constant term in the omitted part of (2) is exactly \(16e\). On a distance interval with left end \(d_0\), the remaining part is bounded above by
\[
 240e\min\{1,B(176\pi d_0)\},
\]
taking the minimum as one at zero. The tail factor and the interpolation allowance are both multiplied in interval arithmetic. The printed tail is an upper endpoint for \(240e\), rounded for display.

The finite part groups equal lengths and includes the extra plane waves. On an interval of length \(h\) use its linear interpolant between upper enclosures at the two ends, raised by the tail bound and by
\[
 \frac{h^2}{8}\sum_{(f,c)} |c|f^2 U(f d_0)
\]
for terms \(cJ_0(fd)\). Use \(U(x)=1/2\) up to 1. Above 1 also take the minimum with \(B(x)(1+(1+1/(2x))/x)\), using \(J_0''=-J_0+J_1/x\). These are decreasing bounds on the second derivative in the argument. The standard linear interpolation remainder gives the stated error. The radial widths are 0.00025 up to 3, 0.002 from 3 to 8 and 0.005 from 8 to 60. The output radial.dat gives the extremes in millionths and the two raised upper endpoints rounded up to multiples of \(10^{-8}\).

## 6. Interval bounds for one angular loss

Except for the short interval at zero treated below, \(d>0\). An initial disk contributes an arc on the circle of radius \(d\) about \(p\), with center at the argument of its offset from \(p\). The same is true at contact. In both packings the offset length \(r\) is at least one, at contact by separation from the designated disk which touches \(p\). Thus the half-width is
\[
 \arccos\left(\min\{1,(r^2+d^2-1)/(2rd)\}\right).
\]
Endpoints do not affect arc lengths. Sum initial lengths and subtract intersections with final arcs. A stationary initial disk contributes no loss. For each moving initial disk the code retains its own final arc and may use some neighboring final arcs. Omitting a subtraction only enlarges the bound. The selected neighboring arcs are distinct, and disjoint in their interiors by final clearance.

The initial center enumeration \(|i|\le37, |j|\le63\) suffices because \(d\le60\) and \(|p|\le2/\sqrt3\). Any omitted center has distance greater than 61 from \(p\). Also \(|p-(1,1/4)|<0.3125\) since \(|p_x-1|<0.16\) and \(|y-1/4|\le1/4\). This justifies the preliminary block filter in motions.hpp.

### Contact time and offsets

A box consists of a subcell of \((2y,s)\) and a distance interval. Below, midpoint values are unmarked and linear changes have the two or three normalized box variables in \([-1,1]\) as arguments. Write \(h,k\) for the physical half-lengths in \(y,s\). At the midpoint the two coefficient vectors of the change of \(p\) are
\[
 P_y=((l'+sw')h,h),\qquad P_s=(wk,0).
\]
The position error has norm at most
\[
 e_p=0.8(1-s)h^2+hk(|w'|+0.8h)
\]
since \(|l''|/2\le4/(3\sqrt3)<0.8\) and \(w''=-l''\).

Write \(V=V_0\), \(c=|p|^2-1\), \(B=p\cdot V\). The file checks imply \(V_x=1, |V_y|\le\sqrt3/4\), so \(B>0\). The midpoint has positive discriminant, checked directly, and the smaller root is
\[
 \tau=c/(B+\sqrt{B^2-|V|^2c}).
\]
Let \(z=p-\tau V\), \(D=z\cdot V>0\), \(t_i=z\cdot P_i/D\) for the two coefficients. Put
\[
 R=\sum_i |P_i-t_iV|+e_p,\qquad
 U=2(e_p+R^2/2)/D,\qquad
 e_t=(e_p+(R+|V|U)^2/2)/D.
\]
The code takes an upper value of \(U\) and checks \(e_t\le U\) and \(D>|V|(R+|V|U)\). Indeed, at the perturbed point write the time as the affine prediction plus \(u\). Expanding the squared contact equation and dividing by two gives
\[
 -Du+z\cdot E_p+|\Delta p-V(\Delta t_{\rm lin}+u)|^2/2=0 .
\]
Here \(E_p\) is the position remainder. At \(u=\pm U\) the last two terms together have modulus at most \(D e_t\). This brackets a root with \(|u|\le e_t\), and the second check ensures inward crossing throughout the bracket. Since the actual \(p\) is outside or on the unit circle and has positive projection on \(V\), the inward root is nonnegative. The upper bound for time times \(19/12\) is checked below 0.7 on the assigned cells. These checks are performed in setup even if all jobs for that cell were later discarded.

For an offset with disk velocity \(v\) the linear coefficients are \(v t_i-P_i\) and the error is at most \(\rho=e_p+|v|e_t\). Use zero velocity for every initial disk. For midpoint offset of length \(r\), resolve the changes into longitudinal and transverse components, using dot product and determinant divided by \(r\). Let \(A,B\) bound the absolute longitudinal and transverse changes including \(\rho\), and put \(f=r-A>0\). The change of length equals the linear longitudinal part plus a remainder
\[
 E_r\in[-\rho,\rho]+[0,B^2/(2f)] .
\]
This follows by rationalizing the square root. The phase change equals the linear transverse part divided by \(r\), with error bounded by
\[
 \rho/r+AB/(rf)+(B/f)^3/3 ,
\]
using the arctangent of transverse over the new longitudinal component. At the final origin disk the length is identically one, so only the phase needs this estimate.

### One-sided bounds and integration

With \(C=(r^2+d^2-1)/(2rd)\), set \(a=1/d-C/r\), \(b'=1/r-C/d\). For length change \(x\) and distance change \(u\), take the affine cosine change \(a(x-E_r)+b'u\). Direct subtraction gives the residual
\[
 a E_r+
 \frac{(d^2-1)x^2/r^2+(r^2-1)u^2/d^2-
 [(r^2+d^2+1)/(rd)+2(ax+b'u)]xu}{2(r+x)(d+u)} .
\]
This is enclosed using intervals. A wholly absent arc is skipped. Clip the cosine range to \([L,U]\subset[0,1]\). The decreasing concave arccosine gives the following one-sided affine bounds.

* For the initial half-width use the tangent at \(C\) with the lower residual. When the derivative may be singular or the range may exceed one, use the constant \(\arccos L\).
* For a final half-width use the secant on \([L,U]\) with the upper residual. Extrapolation past 1 when \(U=1\) gives a nonpositive value and remains valid. A short interval can instead use the constant \(\arccos U\).

Use nonnegative trilinear interpolation weights on the eight corners, reproducing affine functions. At each corner let \(A_j\) be an initial upper half-width, increased to zero if negative, and \(B_j\) a final lower half-width. Their interpolants bound the actual half-widths. Enlarge the initial arc on the line to its interpolated radius about its true lifted center. For each final arc choose a lift of its relative phase using midpoint dot product and determinant. Add the linear phase difference to obtain \(c\), with error at most the sum \(E\) of the two phase errors. A lower bound on the intersection length is the interpolation of
\[
 \min(2A_j,2B_j,A_j+B_j-|c_j|-E).
\]
In fact the minimum is concave in the affine data, and the interval intersection formula gives the claim whenever this bound is positive. Negative lower values may be retained. One chosen lift per final arc gives disjoint interiors on the line because the circular arcs have disjoint interiors. Thus subtracting any fixed subset of these interpolated bounds from twice the enlarged initial radius majorizes the loss. Only after summing these subtractions do we increase negative loss corners to zero. The heuristic choice of subset in arcs.hpp does not affect validity.

Since the resulting corners are nonnegative, replace \(w\) by its upper chord in \(y\) by convexity. The means of this chord times a bilinear basis function in \(y,s\) are \((2w_L+w_R)/12\) or \((w_L+2w_R)/12\), according to the \(y\) endpoint. These give the integrated upper endpoints in distance. For a subcell of side ratio \(1/n\) inside its policy cell the multiplying factor is
\[
 \frac{240\sqrt3\,\omega\,\rho_e}{256\cdot2\pi n^2}.
\]
The contribution remains a linear majorant over the distance interval.

On \(0\le d\le10^{-4}\), any loss requires an initial miss at the designated index and a hit at its partner. For fixed displacement the area of one unit disk outside a translated copy is at most \(2d\), by slicing along the displacement. The difference of the two torus projections is contained in the projection of the planar difference. Hence this event has probability at most \(2d/A\), giving \(D(d)\le240\cdot8\cdot 10^{-4}/\sqrt3\). This includes repetitions.

## 7. Arithmetic and adaptive subdivision

The verifier assumes IEEE 754 binary64 with gradual underflow, round-to-nearest, correctly rounded basic operations and square root. Compile without fast math or contraction as in verify.sh and keep assertions enabled. bounds.hpp rounds outward by the adjacent representable number for each inexact basic operation. The main build steps the binary64 bit representation, with zero handled separately. The audit build instead uses std::nextafter. Negation, exactly representable integer conversions, comparisons and exact doublings need no padding. Interval squares use absolute endpoint bounds. Square roots can clip the lower end at zero for known nonnegative quantities. All denominators passed to recip have strictly positive lower bounds. Selection of a convenient integer in argument reduction and the priorities in adaptive refinement may use ordinary floating arithmetic, since the enclosures are verified independently of these choices.

Machin's identity gives \(\pi=16\arctan(1/5)-4\arctan(1/239)\), by the tangent addition formula. The arctangent series through degree 31 has remainder at most \(0.42^{33}/33<10^{-13}\) on the checked arguments. Phase computations use a dominant coordinate, a quadrant adjustment and the half-angle formula. Cosines for the multiples of \(\pi/128\) use the even series through degree 32 on \([-3.15,3.15]\), with remainder at most \(3.15^{34}/34!<10^{-19}\). To evaluate a cosine at other arguments, subtract a multiple of \(\pi/128\) using intervals and check that the remainder has magnitude below 0.013. The cosine and sine polynomials of degrees six and seven there have combined remainder at most \(0.013^8/8!+0.013^9/9!<10^{-19}\). The bounds use the actual binary64 padding constants with room to spare.

The proof inputs are small enough for exact integer conversion before scaling. The motion test uses integers of magnitude at most 1140 for projections before scaling. Subdivision doubles the spatial resolution up to \(n=8192\) with indices below \(16n\), so the index formulas and \(n^2\) fit signed 32-bit integers. Distance endpoints are integers up to 60 million. Policy sums and the box count use 64-bit integers. The file-to-integer conversion of radial endpoints is checked before taking the ceiling.

The second program checks contiguous coverage of radial.dat. It divides the distance range into 600 blocks of length 0.1, with the special initial segment in Section 6. Starting distance steps, clipped at block ends, are 0.0005 below 3, 0.002 to 4, 0.005 to 8, and 0.0125 above 8. For each distance interval the queue starts with one spatial box per relevant disk, cell and motion. A replacement removes a parent and inserts its four children. The interval endpoint sums stay upper bounds on the sums of the stored values by subtracting the stored parent endpoints and adding child endpoints with upward rounding. A wide distance interval can itself be split, in which case both parts are checked from scratch. A failure at the refinement limit or on an empty queue is recorded as an unresolved interval and prevents success.

On each overlap of a motion interval with a radial interval, the motion and radial upper bounds are linear. Their sum is checked at both ends of the overlap. Coverage therefore includes every real distance, even at tangencies and between radial knots. Every block has its own output record, and only the maximum over all blocks can certify the bound.

## 8. Result and conclusion

There are 80 velocity fields, 275 positive cell and motion choices, 15 nonzero entries of \(z\) and four plane wave terms. Both stages use the exact dyadic target \(-3/64\) from bounds.hpp. The normal run produced

    conditional weight [3.04923779728,3.04923780825], normalized upper 0.496419737448
    operator masses 2.793341819 and 0.906670913, minimum denominator lower 0.0151184334297
    spectrum 7139 orbits, 5062 terms, tail 0.05088695018 constant [-1.62232200809,-1.62232190268]
    24900 radial intervals enclosed
    blocks 0..599  intervals 11461  boxes 180717100  largest upper -0.0468750681262 at 303000..303500 ppm
    CERTIFIED D+R < -0.046875 over [0,60]

The printed decimals are rounded for display. The actual comparisons use the binary upper endpoints before printing. Adaptive refinement stops as soon as the target is reached. Thus the reported interval need not contain a maximizer of the actual function.

It follows that \([D+R]<-3/64\), contradicting (3). This proves the theorem under the stated arithmetic assumptions.

### Comparison with the search objective

Write \(\Omega=\bar\omega/q\) for the mean weight conditional on a miss. To put the search objective on the same scale as the miss threshold use
\[
 \mathcal C(d)=2-\mu+\frac{10}{11}\frac{D(d)+R(d)}{\Omega}.
\]
The factor \(10/11\) is a convention for numerical comparison. Because \(\Omega>0\), the comparison with \(2-\mu\) is equivalent to the comparison of \(D+R\) with zero. In radial.cpp the program evaluates the upper bound
\[
  2-\mu-\frac{30}{11\cdot64\,\Omega}
\]
by intervals and checks that it is below \(499/1000\). Its upper endpoint, printed above to twelve significant digits, gives \(\mathcal C(d)<0.496420\) throughout the closed interval. The threshold \(2-\mu\) exceeds \(0.510394\).

SciPy linprog gave a numerical optimum of 0.4940499083 on a restricted table of 5,911 distances from zero to 60, 758 cell and motion combinations, 85 choices of inequality parameters and 1,191 plane wave rows. For each trial choice \(j\), scale each cell weight to \(W_{ju}=\omega_{ju}/\Omega_j\). For a convex mixture \(c\) of choices impose \(\sum_e p_{ue}=\sum_j c_j W_{ju}\) on the nonnegative motion coefficients. These equations allow the radial choices and the motion policy to be optimized together. A separate trial using a single averaged parameter vector gave 0.4940497977. It can improve on the finite optimum because the averaged vector defines an additional nonlinear choice outside the original list. There is no claim of global optimality. The verifier checks the rounded parameters and policy directly over the continuum.

### Reproduction notes

Each C++ build regenerates radial.dat and then checks it against the motions. To compare the builds, save a copy of radial.dat before running the audit. The optional check_independent.py uses NumPy and SciPy after verification. It enumerates all 84,228 nonzero reciprocal vectors in the cutoff, uses a different integration rule and verifies the two endpoints and an interior point on every radial panel numerically. It also computes exterior labels by polar angles, checks all three contact projections and evaluates angular losses at 60 distances, including 60. These numerical checks have no role in the proof.

The two-operator inequality, the weights and the policy in this certificate were developed for this round. The geometric repair bounds, elementary function enclosures and adaptive interval subdivision use the earlier sixteen-site implementation. The proof is self-contained. It has since been formalized in Lean 4: `lean/Sixteen.lean` proves the reduction with the three numerical bounds as hypotheses, and `lean/uncond16/UncondSixteen.lean` proves `DiskCover.Universal 16` with no hypotheses, using one `native_decide` to evaluate the interval checker (see `lean/README.md`).
