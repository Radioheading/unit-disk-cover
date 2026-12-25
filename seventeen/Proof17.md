# Seventeen sites and disjoint open unit disks

**Theorem.** Every set of at most seventeen points of the Euclidean plane can be covered by pairwise disjoint open unit disks. In the notation of the problem this is \(\sigma\ge17\). Center distance two is allowed. A site exactly one unit from a center is missed by that disk.

The argument is a proof by contradiction with finite interval checks. The order of the checks is as follows.

1. Appendix A proves the ordinary sixteen-site statement. Appendix B handles a pair at distance at most \(1/400\). Appendix C rules out diameter at least \(147/5\).
2. Sections 1–4 produce an expression whose average over triangles of a counterexample must be nonnegative.
3. Sections 5–8 give a finite upper bound on that expression throughout the closed side domain. The required final test is strict negativity on **every** box. Any surviving box, even of zero volume, means that this proof is incomplete.

Run both commands in this directory with Bash, GNU C++17, its standard library and its OpenMP runtime.

```sh
bash verify.sh
bash verify.sh audit
```

Each run rebuilds from the six text inputs, executes in a fresh directory and removes its generated tables on exit. No optimization program, special-function library, external certificate or precomputed bound is needed. The audit uses `std::nextafter`, undefined-behavior and float-cast-overflow sanitizers with no recovery, and libstdc++ assertions. Use the supplied flags. In particular do not disable assertions. The arithmetic hypotheses of Appendix A, Section 7 apply throughout. All digits printed for diagnostics are rounded for display. Exit status zero and the final `0 failed, 0 remaining` message are required. The source uses GNU 128-bit integers for the volume diagnostic.

## 1. Poses, loss counts and a finite inequality

Assume there is a counterexample. By the appendices it has exactly seventeen sites and all its distances lie in the interval \([0.0025,29.4]\). We check the endpoints too. Apply a uniform random rotation and an independent uniform translation on the triangular lattice torus of Appendix A, with area \(A_0=2\sqrt3\). Let \(H\) be the indicator of a miss, \(M\) the number missed, \(q=1-\pi/A_0\), and \(\mu=17q\). Then \(EM=\mu\) and \(M\ge1\) at every pose. The integer tile argument in Appendix B, now with seventeen sites and radius one, bounds \(M\) by \(16799054509/1200000000<14\). This is the ordinary build of `cap.cpp`. In particular \(1\le M\le13\).

For each missed root fold the lattice and all displacements as in Appendix A, Sections 2 and 4. In axes with centers \((\sqrt3 i,j)\), \(i+j\) even, the root is
\[
 p=(l+s w,y),\qquad l=\sqrt{1-y^2},\quad w=(2-y)/\sqrt3-l,
 \quad 0\le 2y,s\le1,\quad d\eta=\sqrt3 w\,d(2y)\,ds .
\]
Its unconditioned mass is \(q\). There are \(16^2\) cells in the coordinates \((2y,s)\). A motion is a row of 98 integers in `moves.txt`, indexed from zero. The labels and velocity formula are those of Appendix A, Section 4. In terms of the two raw entries \(u,v\) at a label the velocity is \((u+v,\sqrt3(u-v))/1440\). `cert17_io.hpp` verifies all active fields on the integer test rectangle. The sign argument in Appendix A extends the verification to the infinite lattice. `Domain` in `bounds17.hpp` verifies the first inward contact with the origin disk and the strict displacement margin on each entire cell, as derived in Appendix A, Section 6. Thus all centers still have mutual distances at least two, even for a sufficiently short continuation after contact.

Given the pose, root and motion \(e\), let \(K_e\) count the other sites hit initially and missed by **all** disks at contact. Let \(X=M-1\). We have \(0\le K_e\le17-M\). When \(M=1\) we have \(K_e\ge1\), since otherwise continuation covers all sites strictly. At other values of \(M\) no repair assumption is needed.

Define the pose function
\[
 D=\sum_{\text{missed roots}}\sum_e
      \{A_eK_e+B_eK_e(K_e-1)+C_eK_eX\}.
\]
The coefficients depend on the root cell. There are two operators and four other lists of motions. Each operator has the data \(b,\nu,r,z,\alpha,\beta\) of Appendix A, Section 2 with \(|r|\le2.5\). Its cell weight and normalization are
\[
 \omega=(1-z)(1-z+2(b-r)),\qquad
 \Omega=q^{-1}\int\omega\,d\eta,\qquad W=\omega/\Omega .
\]
Each of the six lists selects one motion in each cell and gives a coefficient triple. Multiply this triple by the list weight \(\lambda\) and, for the two operators only, by \(W\). Add the triples selecting the same motion in the same cell. The exact weights \(\lambda\) sum to one. The checks give \(A_e\ge0,\ B_e,C_e\le0\) throughout. Only the marginal, one-distance term can have a positive motion coefficient. There are no joint positive motion terms and no additional cone constraints.

At a singleton let \(T_1\) be the sum of \(\lambda W\) of the two operators at the missed cell. Else put \(T_1=0\). The constants \(p_0,p_1,g_2,g_3\) in order are
\((2559763731,-1672961227,290410516,-19546916)\) in units of \(10^{-9}\). The pair corrections \((u(d),v(d))\) in the same units are
\[
 \begin{cases}
 (-14000000,1400000)&d<0.1,\\
 (0,0)&0.1\le d<0.2,\\
 (102537463,-16375571)&d\ge0.2.
 \end{cases}
\]
The finite assertion is
\[
 D-T_1\ \ge\ p_0+p_1 M+
 \sum_{\substack{i\ne j\\i,j\ {\rm missed}}}
   \{g_2+u(d_{ij})+(M-2)(g_3+v(d_{ij}))\}.                 \tag{I}
\]
For every cell and \(M=m\) the code minimizes each motion summand separately over the indicated integer range of \(K_e\). It rounds each lower endpoint down in billionths before adding, including separate negative singleton debits. Multiply the sum by \(m\) and compare by signed integer arithmetic against the right side with \(m(m-1)\) pairs all in one of the three bins. These \(256\cdot13\cdot3\) tests suffice. Each root payment is at least the minimum over cells, and a mixture of pair bins cannot exceed the largest of the three right sides. The test is done twice, when generating the radial bounds and when building the angular bounds. For the 410 cell and motion combinations the smallest surplus is 262683 ticks. No deficit is allowed.

## 2. The two operators and the one-distance function

Apply Appendix A, Sections 1–3 separately to each operator, using 17 in place of 16 for the number of sites and 272 in place of 240 for the number of ordered distinct pairs. The cap still has denominator 12. Keep the 16 by 16 cell grid. In equation (2) omit the extra plane-wave function \(W(d)\) of that appendix. Call the resulting radial function \(R_\lambda\). Equation (1), multiplied by \(\lambda/\Omega\) and summed, gives
\[
 O(d)=\sum_{\rm operators}(\lambda/\Omega)R_\lambda(d),
 \qquad [O]_2\ge-E T_1,
\]
where brackets with a subscript mean a uniform average over ordered tuples of that many distinct sites. In particular \(E D+[O]_2\) majorizes the expectation of the right side of (I).

The constant term for each operator uses
\[
 \bar C=17\bar r-b,\quad \bar U=\mu-2+17\bar z,\quad
 \bar V=\bar U+1-(\mu-1)/12,\quad
 \bar B=\bar C+\bar U+\bar F+\gamma_0\bar V .
\]
Here \(\bar F\) uses the mean \(\mu-1\) and disk contribution \(17\pi/(144 A_0)\). At each nonzero wave vector \(k\) the coefficient of \(17+272J_0(|k|d)\) is precisely
\[
 c_k=\frac{(r_k+F_k+U_k+\gamma_k V_k)^2}{1-\lambda_k+2\gamma_k}
           -U_k^2-2U_k r_k ,
 \qquad U_k=H_k+z_k,\quad V_k=U_k-H_k/12 .
\]
The indexed \(\lambda_k,\gamma_k\) here are the multipliers, independent of the list weights. `radial17.cpp` checks a positive lower denominator at zero and on every orbit through \(176\pi\). The smoothing kernel with \(L=76\) makes all higher denominators one and \(c_k=r_k^2\). The 7139 nonzero orbits give 5058 distinct shells. The omitted sum for each operator is enclosed using the exact Parseval identity
\[
 e=\int r^2-\bar r^2-\sum_{0<|k|\le176\pi} r_k^2 .
\]
Include \(17e\) in the constant. For an interval starting at \(a\) add the upper endpoint of \(272e\min(1,\sqrt{2/(\pi^2 176a)})\) with the same list scaling. The combined coefficient before decay is below \(0.002591\). The quadrature and Bessel bounds are proved in Appendix A, Section 5. The analytic integrand bound \(2\cdot10^6\) there also works with \(2.5\) since \(2\sqrt3\cdot3\cdot2.5\cdot10^4<2\cdot10^6\).

For an initially missed root, write \(L_e(x)\) for the indicator that a partner with displacement \(x\) is an initial hit and a miss at contact, and \(H_p(x)=H(p+x)\). Write \(\langle\cdot\rangle\) for integration in \(d\eta\) and the uniform partner angle, using the current cell's coefficients. Define
\[
 G(d)=272\langle H_p(x)\rangle,\quad
 Y(d)=O(d)+272\left\langle\sum_e A_e L_e(x)\right\rangle
                     -(g_2+u(d))G(d),\qquad |x|=d .
\]
The radial calculation of \(Y\) is described in Section 5.

## 3. Triangle terms and their normalization

There are \(17\cdot16\cdot15=4080\) ordered triples. At a vertex with incident lengths \(a,b\) and opposite length \(c\), let \(x,y'\) be partner displacements of lengths \(a,b\). Use a uniform direction for \(x\) and the angle between them with either sign equally likely. Rotation is independent of the root position. The twelve symmetry copies of that position include each orientation equally often, so this rule also works for the nonsymmetric motions. Put
\[
 \begin{split}
 H_3&=4080\langle H_p(x)H_p(y')\rangle,\\
 J_{ab}&=4080\left\langle\sum_e
 \left(B_e L_e(x)L_e(y')+
 \frac{C_e}{2}\{ L_e(x)H_p(y')+H_p(x)L_e(y')\}\right)\right\rangle .
 \end{split}
\]
\(H_3\) is the same at all three vertices by translation invariance of the initial lattice. \(J_{ab}\le0\) is specific to this root. The factor \(1/2\) symmetrizes the two orders of the partners. The two events in \(K_e X\) are disjoint for the same partner, so this product also uses distinct indices.

Taking expectations in (I) and averaging over vertex choices, the following function must have nonnegative triangle average.
\[
 \Phi_0=-p_0-\mu p_1+
 \frac13\sum_{d=a,b,c}Y(d)+
 \left(-g_3-\frac{v(a)+v(b)+v(c)}3\right)H_3+
 \frac13\sum_{\rm vertices}J_{ab}.                         \tag{II}
\]
Every sum counts multiplicities even at equal sides. Indeed each ordered missed pair has \(M-2\) possible additional missed sites, and the pair marginal of the uniform ordered triple is uniform. The coefficient of \(H_3\) is positive. We can independently minimize its upper bound over vertices, and independently use zero for any \(J_{ab}\) for which we have no sharper bound.

## 4. Star squares and two-site placements

Each star consists of a positive weight \(\rho\), a real piecewise linear function \(f\) specified by its knot values, and an order \(o\in\{0,\ldots,12\}\). If \(\theta_{ij}\) is the direction from site \(i\) to site \(j\), expand
\[
 \frac{\rho}{272}\sum_i\left|\sum_{j\ne i}f(d_{ij})
                            e^{\,\mathrm i o\theta_{ij}}\right|^2\ge0.
\]
Its triangle representative is
\[
 \frac{\rho}{3}\sum_{d=a,b,c} f(d)^2
       +5\rho\sum_{\rm vertices} f(a)f(b)\cos(o\phi_{ab}),
\]
where \(\phi_{ab}\) is the angle at the vertex. The diagonal uses the pair average. The off-diagonal ratio is \(4080/272=15\), divided among three vertices. These are the coefficients used in `profile.hpp`.

An anchor is active on base length \(a\in[a_L,a_R)\). In the original axes let \(p_1=b_0+a b_1\), \(e=u/|u|\), \(p_2=p_1+a e\). The verifier encloses this exact normalization and checks both points strictly within \(1-r\) of lattice centers on each of 400 closed base intervals. Translate both by a common uniform displacement in the disk of radius \(r\). They remain covered. Isometrically place the configuration with the ordered base on these points, allowing both choices of reflection. At least one of the other fifteen sites must then be missed at every translation. For the third point write
\[
 m=p_1+ae/2,\quad X=(b^2-c^2)/(2a),\quad
 Y_*=\frac{\sqrt{(a+b+c)(b+c-a)(a+b-c)(a+c-b)}}{2a}.
\]
Averaging the two base orders and the two reflections gives the four positions \(m\pm eX\pm e^\perp Y_*\). Let \(h_r\) be the mean miss indicator under the disk translation and \(\bar h\) its average at those four positions. For anchor weight \(\rho\), add
\[
  \frac{\rho}{3}\sum_{\rm active\ bases}(15\bar h-1)
\]
to (II). This has nonnegative triangle average by conditioning on the ordered base. Inactive bases contribute zero.

Denote (II) plus all these contributions by \(\Phi\). We have proved \([\Phi]_3\ge0\) under the counterexample assumption. This is the sole direction of the implication needed for the computation.

## 5. Radial upper envelopes

On each of 9691 consecutive intervals produce two upper endpoints whose chord bounds \(Y(d)\) everywhere. The Bessel sum uses Appendix A's second derivative interpolation error at the actual interval width, plus the tail just derived.

For \(A_e L_e\) use the affine angular enclosure and concavity argument of Appendix A, Section 6. Here the multiplier for the initial cell is \(272\sqrt3 A_e/(256\cdot 2\pi)\). Subdividing each coordinate by \(n\) divides this by \(n^2\). Initial disks have their true initial radii from \(p\), including the initial origin. Only the **final** origin has known distance one at contact. Initial stationary disks contribute zero loss. All other possible initial hits are included by \(|i|\le21,|j|\le34\) and the distance filter of width 1.35 about \((1,1/4)\), since \(|p-(1,1/4)|<0.3125\). Any selection of disjoint final overlap subtractions is valid. In adaptive refinement remove the identical earlier upper contribution before adding its children, rounding both operations upwards.

Here is the lower bound used because \(g_2+u>0\). For separation \(x\) the overlap of two unit disks is
\[
 L(x)=2\arccos(x/2)-x\sqrt{4-x^2}/2 \quad (0\le x\le2)
\]
and zero beyond two. It is convex and decreasing, with derivative \(-\sqrt{4-x^2}\) up to two. Inclusion-exclusion and unfolding one disk on the torus give
\[
 G(d)/272=2q-1+A_0^{-1}\sum_{z\in\Lambda}
           \operatorname{avg}_\theta L(|d e_\theta-z|).
\]
By symmetry the average for a vector of length \(r\) is over \([0,\pi]\). Use the origin and the orbits \(r=2\sqrt{i^2-ij+j^2}\), \(1\le i\le18,\ 0\le2j\le i\), with ray multiplicity six and interior multiplicity twelve. Omitted terms are nonnegative. For positive \(r\) use 1024 equal panels in \([0,\pi/m]\), for the positive integer \(m\) chosen by the code, discarding the rest. The origin needs just one panel with \(m=1\). On a panel of midpoint \(t\) and half-length \(h\) Jensen's inequality and the root mean square bound give
\[
 E L(|d e_\theta-z|)\ge L\!\left(\sqrt{(d-r)^2+2dr(1-\cos t\sin(h)/h)}\right).
\]
The square root is convex in \(d\), being an \(L^2\) norm of an affine displacement. Compose it with one common supporting line of \(L\) at a multiple of \(1/8192\). This is a concave lower bound, so use its endpoint chord. The panel weight is \(1/(1024m)\) for positive \(r\). Combining the three parts and rounding each upper endpoint up to \(10^{-8}\) gives `radial17.dat`. The reader verifies contiguous endpoints over the full domain.

## 6. Star and anchor enclosures

A common integer mesh in millionths includes every star knot, anchor activation endpoint and pair cut. On a side interval a squared linear spline is convex. Use its endpoint chord, add it to each intersecting radial chord and maximize at the endpoints of each intersection. This bounds the diagonal and \(Y\) jointly.

For each pair of knots, collect the cross coefficients of the same order as \(b_o\). On \([0,\pi]\) take \(R=8192\) equal angle intervals. Bound the polynomial \(\sum b_o\cos(o\phi)\) on each by its larger endpoint upper plus
\((\pi/R)^2\sum o^2|b_o|/8\). A maximum tree gives the bound on any consecutive union. At a fixed angle the cross expression is bilinear in the two interpolation fractions. The four knot upper bounds can be interpolated with nonnegative weights, then maximized at the four corners of the actual side rectangle.

The cosine law is enclosed in three algebraically equivalent forms, intersecting the results. For the finer bounds use also the following extrema of \((x^2+y^2-z^2)/(2xy)\) for positive sides. It decreases in \(z\). As a function of one incident length with the other fixed any stationary point is a minimum. A joint interior stationary point in \(x,y\) would imply \(z=0\). At a minimum on an edge with one variable stationary the derivative in the other is positive, so its lower endpoint suffices. Thus add the edge candidates \(y=\sqrt{x^2-z^2}\) at the lower \(x\), and the exchanged case, to the corner tests for the minimum. The cosine there is \(y/x\) or \(x/y\), respectively. Searching the interval cosine table retains all possible bins, including the limiting angles zero and \(\pi\).

To bound \(h_r(p)\), subtract from one the sum of intersection areas of the disk \((p,r)\) with unit lattice disks, divided by \(\pi r^2\). Disjoint interiors justify the sum. An omitted disk can only increase this upper bound. For center distance \(d\) the area in partial intersection is
\[
 r^2\arccos\frac{d^2+r^2-1}{2dr}
 +\arccos\frac{d^2+1-r^2}{2d}
 -\tfrac12\sqrt{(1+r-d)(d+r-1)(d+1-r)(d+r+1)} .
\]
Use \(\pi r^2\) for containment and zero for separation. The formula follows by subtracting the kite area from the sectors. Rounding \(d\) up to a multiple of \(1/16384\) gives a lower area bound by monotonicity. The global Lipschitz constant \(2/(\pi r)\) follows by slicing parallel to a translation of length \(s\). One disk loses area at most \(2rs\) on one side, which bounds the change of the integral of any indicator. This also covers changes in the set of intersecting centers.

On the periodic rectangle of dimensions \(2,2\sqrt3\) use a \(512\times512\) grid with center-to-corner radius \(2/512\). Bound each cell by its center upper plus the Lipschitz error. For \(r>0.6\) we also enclose the gradient on the cell. For vector \(v\) from a center and \(q_v=|v|^2\), its contribution in partial overlap is
\[
 v\,\frac{\sqrt{((1+r)^2-q_v)(q_v-(1-r)^2)}}{\pi r^2 q_v},
\]
by differentiation, and zero elsewhere. It tends to zero at the two transitions since \(r<1\). The index range \([-2,4]^2\) includes all possible centers within two. For intervals straddling a transition include zero by clipping the radicand below at zero. If division might meet zero the deliberately large horizontal uncertainty leaves the global bound in force. Integrate the gradient enclosure against the two coordinate half-widths.

Round cell upper bounds up in units of \(2^{-15}\). Larger periodic dyadic squares take maxima of four smaller ones. A rectangular query is covered by the four corner squares of the largest dyadic size at most the longer cell count, capped at one full period. The global query is a full-period square. For fine queries also use the Lipschitz bound from the actual query midpoint. The positions use interval versions of Section 4 and intersections with equivalent height formulas. For an optional further angle split use \(X=b\cos\phi-a/2,\ Y_*=b\sin\phi\) at the vertex incident to \(a,b\). Take the minimum of two valid upper bounds for the same anchor sum.

## 7. Bounding the two joint angular terms

### A coarse triple-miss majorant

`outer.hpp` uses 32 by 8 sector tiles. The mass in a row with \(y\)-ends \(a,b\) per column is \((F(b)-F(a))/8\), where
\[
 F(y)=y(4-y)-\sqrt3\{y\sqrt{1-y^2}+\arcsin y\}.
\]
Round up with denominator \(2^{22}\). Both \(l\) and \((2-y)/\sqrt3\) decrease, giving a bounding rectangle in physical coordinates. For each initial disk intersect the hit arcs for the rectangle's four corners and the two distance endpoints. Convexity of the disk ensures each retained direction works everywhere in this product. Arc endpoints are moved inward to integer turn coordinates of period \(N=2^{20}\). The complement of the union is a miss majorant. Any omitted hits are safe. Throughout the angular integrations isolated boundary directions have measure zero for each fixed positive distance, including at tangency.

For two such sets sum their circular overlap at angles \(t,-t\) and divide by \(2N\). This sum is piecewise linear. At zero it is twice the length of the intersection. Label left endpoints \(+1\), right endpoints \(-1\). Endpoints of labels \(u,v\) produce a slope jump \(-uv\) at their difference folded into \([0,N/2]\). This follows by differentiating an overlap length or from the ramp formula below. At zero this jump is the right slope contribution since the doubled function is even. Sweep 2048 bins of width \(W=N/4096\). For a jump at offset \(h\) the added endpoint increment is the jump times \(W-h\). A negative jump of magnitude \(m\) can lift the function above its chord by at most \(m h(W-h)/W\). Add these errors to the larger endpoint. Sum with the tile masses, multiply by 4080 and take maxima over groups of four bins, rounding upwards in hundredths. The closed angle endpoint \(N/2\) is included in the last bin. The sum of tile numerators is checked below 500000, each list has at most 512 endpoints, and even \(500000\cdot512^2 W^2<2^{63}\).

### Spatial density and affine edges

For finer bounds `angular.hpp` subdivides each policy cell by \(n_y,n_s\). On a tile let \(Y,S\) be coordinates normalized to \([-1,1]\). Let \(L,U\) be the values of \(w\) at the left and right \(y\)-ends, and \(h_y\) the half-width. Since \(0\le w''=(1-y^2)^{-3/2}<1.6\), the chord is an upper bound and exceeds \(w\) by at most \(0.8 h_y^2\). Since \(w\) decreases, multiply the chord by
\(\max(0,1-0.8h_y^2/U)\) for a lower density, using zero if positivity of \(U\) is uncertain. The constant 0.8 in the program is rounded above the exact derivative bound divided by two.

The chord mass is \(\sqrt3(L+U)/(512 n_y n_s)\). After normalization \(S\) is uniform and independent of \(Y\), whose density is \((1+3mY)/2\) with \(m=(U-L)/(3(U+L))\). Thus \(E Y=m\). Use this mass rounded up with denominator \(2^{27}\) once per tile for \(H_3\). For \(J\) round the lower mass times \(-B_e\) and \(-C_e/2\) down separately with denominator \(2^{30}\). When using a lower density the true product is nonnegative before the negative coefficient is applied.

Use the affine radius and direction estimates of Appendix A, Section 6 at each incident length. Grid-normalized distance deviations \(D_1,D_2\) belong to \([-1,1]\). In addition to the arccosine routine there, a lookup on spacing \(1/65536\) uses the exact interval value at the left endpoint plus the interval derivative times displacement, only up to 0.999. For each edge the period is now \(N=2^{22}\). Write the affine endpoint in turns scaled by \(N\) as
\[
                 x+y(Y-m)+sS+dD_j .
\]
Round the three slopes to integers and add their full possible errors to the constant uncertainty before rounding \(x\) outwards for outer hits or inwards for inner hits. If the width tests fail one may take a full outer hit or no inner hit. Absolute deviation is bounded above by \(\lceil4|y|/3\rceil+|s|+|d|\). The factor \(4/3\) follows from the exact \(|m|\le1/3\).

All relevant initial and moved disks are covered by \(|i|\le22, |j|\le36\). A center contributing at distance \(d_0\) must have initial distance from \((1,1/4)\) within \(1+0.7+0.3125\) of \(d_0\). The filters 2.05 and 2.1 include this range, with room for the checked distance enclosure widths below \(10^{-6}\) and ordinary rounding of the filter thresholds.

### Oriented spans

An interval from \(l\) to \(r\) means its indicator on the line with sign reversed if \(r<l\), periodized by summing translates. All identities below are up to endpoints of measure zero. A forward inner hit lies in an actual hit arc. The secant may give a negative width beyond tangency, in which case reversal is harmless. Forward inner hits from distinct disks have disjoint interiors.

* For an upper miss list sort the inner hits by nominal center and use the gaps from the preceding right end to the next left end, with one turn at wraparound. The oriented sum telescopes to one minus the sum of oriented inner hits for every fixed choice of the variables, even if their order changes. It majorizes the nonnegative miss indicator. Therefore the product of two such sums majorizes the joint miss.
* For a lower miss list use outer hits. At a cut between consecutive nominal arcs, lift one copy of every arc into the preceding cycle. Start the gap after **all** those right ends and stop before **all** the left ends in the next cycle. `combine` gives an affine majorant of a maximum, or minorant of a minimum. For either chosen slope the constant is moved by the full deviation of the difference from each competitor. Thus the gap, when forward, avoids the entire outer union. The forward gaps are disjoint on the circle since successive cuts move one outer arc forward by a turn. To obtain a loss list use final gaps clipped to initial inner hits by the same max and min bounds. Keeping only one lift of each clip, or discarding a candidate, is safe.
* The sum of the positive parts of the lower list therefore minorizes the desired indicator. For two lower spans keep their oriented product only if at least one is proved forward on the entire domain. In that case the product never exceeds the product of positive parts. If both can reverse, use zero. This is used only with nonpositive joint coefficients.

This explains why the upper and lower lists use different rules. No independence of the sector coordinates of two partners has been introduced.

### The affine overlap sweep

Here are details of `Sweep`. They apply to both signs of the total coefficient. Write \(R_+(x)=\max(x,0)\). For two oriented spans with endpoint labels \(u,v\) as above and coefficient \(c\), sum the terms
\[
  w R_+(p-q+kN\pm t),\qquad w=-cuv
\]
over endpoint pairs, both signs and integers \(k\). This follows from integrating two interval indicators, or by taking two finite differences of \(R_+\). For a fixed copy all four endpoint differences cancel if all ramps are linear. Normalize nominal left endpoints to \([0,N)\) with nominal lengths at most \(N\). Each edge has deviation less than \(0.161N\) by the slope cutoff, even after rounding. Thus \(-3\le k\le3\) suffices on \(0\le t\le N/2\). The exact same formulas work for reversed spans.

Let the nominal endpoint difference be \(x=nN+r\), \(0\le r<N\). Write \(\Delta=p_dD_1-q_dD_2\) and let \(Z\) be the centered random part of the difference. The sum at zero obtained by continuing the nominal branches, after averaging \(Z\), is
\[
 2w\{N l(l-1)/2+l(r+\Delta)\},\qquad l=4+n .
\]
This accounts for copies with nonnegative nominal argument. For \(B\) bins let \(W=N/(2B)\), \(h=\min(r,N-r)\), \(\sigma=1\) if \(r\le N/2\) and \(-1\) otherwise. The switch in the half-turn is rounded to \(k_0 W\), with \(k_0=\lfloor h/W+1/2\rfloor\). At that node add
\(w(t-h-\sigma\Delta)\) to the affine branch. The reflected switches are at \(-h\) and \(N-h\). At a boundary coincidence the two signs give two switches. Choosing the nominal branch for each sign still gives the stated base formula. The following corrections account for any discrepancy, including a switch just outside the half-turn.

For \(w<0\) each branch (zero or the argument) already gives an upper bound after multiplication since the positive part dominates both. For \(w>0\) the missing term divided by \(w\) is the expected positive part of
\[
 \begin{cases}
 h-t+\sigma(\Delta+Z),& t\ge k_0 W,\\
 t-h-\sigma(\Delta+Z),& t<k_0 W .
 \end{cases}
\]
Each formula works on its closed bin, including the chosen endpoint of a switch. Errors from the reflected switches use the same formulas at the reflected bin. The test below limits their reach to less than half a turn.

Here is a bound on the centered noise. The law of \(Y-m\) is smaller in convex order than uniform on \([-1-|m|,1+|m|]\). Indeed the difference of the densities, tilted minus uniform, has successive signs minus, plus, minus, allowing empty or zero portions. Its mass and first moment vanish. Subtract from a convex test function the line joining its values at the two sign changes to obtain the inequality. The case \(m=0\) is equality. For a sum of two scaled uniform variables, convexity applied with weights proportional to the half-widths bounds any convex expectation by that for a single uniform of the summed half-width. Reflection does not change a uniform law. Consequently for either sign the expectation of \(R_+(z\pm Z)\) is at most
\[
 F_H(z)=\max(0,z)+\frac{\max(0,H-|z|)^2}{4H},\qquad
 H=\left\lceil |p_y-q_y|\,(1024+\lceil1024|m|\rceil)/1024\right\rceil+|p_s-q_s|.
\]
For \(H=0\) use \(R_+\). Enlarging a centered uniform interval preserves this upper bound by convexity. The stretch cap 1370 cannot bind because \(|m|\le1/3\).

Put \(D=|p_d|+|q_d|\). If \(H+D+W\ge N/2\) the row of that sweep is discarded. Otherwise in bin \(i\ge k_0\) use the larger argument at the left endpoint, with maximum \(z_*=D+h-iW\). In earlier bins the analogous maximum is \(D+(i+1)W-h\). Thus \(z\) varies over \([z_*-2D,z_*]\) at the selected endpoint. A constant upper is \(F_H(z_*)\) rounded up. Alternatively use the line of slope \(1/2\) raised to dominate both rounded endpoint values. Convexity makes this an upper throughout. In twice the units, with rounded values \(e_+,e_-\), its center intercept is \(\max(2e_+-D,2e_-+D)\). Its linear correction is \(+\sigma\Delta\) after the switch and \(-\sigma\Delta\) before. This explains `pad`, `pA` and `pB`. Move away from the switch until \(z_*+H\le0\), reflecting indices outside \([0,B)\) by \(i\mapsto-i-1\) or \(i\mapsto 2B-i-1\). These are precisely the other angular images because the two signs were summed. Only one reflection per side is needed.

Add all branches and all upper corrections **before** taking absolute values of the remaining two distance coefficients. Integer division by two of a correction coefficient loses at most half a unit for an odd numerator. The code compensates for both parities and rounds the constant up. Maximize the remaining affine angular term at one of the two bin edges. Divide by \(2N\) and the mass denominator, multiply by 4080, and store the \(H_3\) upper in units of \(1/128\) rounded up. Overflow of this representation discards that upper. Store the magnitude of the improvement over zero for \(J_{ab}/3\) in units of \(1/16384\), rounded down and saturated downwards. Missing entries always give no improvement.

Several implementation details matter for this argument.

* A sparse row marks all bins requested by the current triangles and the grid nodes bounding those bins. The node-distance array gives the distance to the nearest marked node. An interval pair cannot overlap on any marked bin if the nearest node to the folded midpoint difference has distance to the marked nodes exceeding the sum of interval radii plus \(W\). Rounding to the nearest node and moving to a bin endpoint each cost at most \(W/2\). Likewise a switch correction can be skipped at distance above \(H+D+W\). Unmarked sparse bins are invalidated. Later queries must find a full block for each required bin. A layer may always be ignored.
* The exact signed sums use 64-bit integers. Each span-pair weight has magnitude at most \(10^6\). A sweep stops using the row if the sum of absolute span-pair weights would exceed \(T=24\cdot10^9\). Completed quartets in the nominal constant are ordinary overlaps at zero, bounded by \(2NT\). During a quartet each endpoint adds at most \(42N\cdot10^6\) since \(l\le6\). The base distance coefficients are each bounded by \(8\cdot6\cdot0.161NT\). For each of the four endpoint pairs the jump constant and evaluated slope cost at most \(N\) together per unit weight, and each distance jump at most \(0.161N\). A bin receives at most two folded corrections per endpoint pair, each with doubled constant at most \(2N\) and each doubled distance coefficient at most \(0.161N\). In particular even the final sum with both absolute values is bounded by \(60NT<2^{63}\), allowing for integer rounding. The integer squared numerator in `positive` uses 64 bits. The volume counter uses 128 bits. These bounds are for the provided data and mesh schedule.

## 8. Exhaustion and reproducibility

All distance integers are millionths. The first mesh starts at 2500, uses multiples of 25000 through 29400000 and inserts all required cuts. The exact bin rules at a discontinuity select the interval on the right, with the last endpoint included. Bounds on either side are tested over the **closure** with that side's fixed coefficients. Thus no point is skipped at a discontinuity. This proof is for the supplied data. In particular, the fourth line of `cert.txt` is `0 0`. The scanner uses the fixed value zero for the raw \(v\) in that bin. The two additional corrections below 100000 are made in the count and the corresponding radial and triangle formulas.

After sorting, a metric triple belongs to a product of intervals with indices \(i\le j\le k\). `scan.cpp` enumerates exactly these products up to the test \(\ell_k\le r_i+r_j\) on the integer lower and upper endpoints. Products failing the test contain no triangle. Equality is retained, as are ties, collinear sites and the two extremes of the domain. The three incident-pair bounds use the opposite side to constrain the angle. Every deletion requires an upward-rounded upper for (II) with all star and anchor contributions strictly below zero. The optional subdivision of the first angle requires success on **all** the subranges. Earlier angular bounds remain valid on children through the stored parent map.

`passes.hpp` subdivides all active side intervals selected by a split, recording the integer breakpoints. Cartesian products of the children of each unresolved parent are enumerated subject only to the same ordering and triangle tests. Shared faces are covered. Hence by induction every possible triple is either certified or still on the list. As an independent diagnostic, the code adds the exact volumes in units of \(10^{-18}/12\), checking conservation at every split. In a box the part violating \(z\le x+y\) has volume given by the difference at the two \(z\)-ends of
\[
 \{(z-l_x-l_y)_+^3-(z-r_x-l_y)_+^3-
 (z-l_x-r_y)_+^3+(z-r_x-r_y)_+^3\}/6 .
\]
Divide the whole box volume by the multiplicity factorials of tied index blocks to impose ordering. For the subtracted cap only the \(x,y\) tie needs a factor of two, since \(z>x+y\) already puts \(z\) last. For the full domain the volume counter is \(2(29400000-2500)^3-(29400000-5000)^3=25412182897593750000000\). The termination criterion is an empty list, independent of volume or rounded percentages.

### Input map

* `cap.txt`, `weights.txt` and `motions.txt` are described in the appendices. `moves.txt` has just the rows described in Section 1.
* `cert.txt` starts with the site count, cap, four count constants, pair cut and two pairs of raw corrections, then the two list counts. Each operator gives its weight, \(b,\nu,r,z,\alpha,\beta\) in Appendix A order, three motion coefficients and 256 motion indices. Each uniform list gives its weight, three coefficients and 256 indices. The remaining records are a count and anchors, then knot count, star count, knots and stars. An anchor has two endpoints, a zero closed-high flag, four entries of \(b_0,b_1\), two direction entries, radius and weight. A star has order, weight and knot values. Except for counts, indices, flags, orders and distance cuts, the tokens here are integers in billionths.
* `recipe.txt` begins with a fraction and anchor count. Give the first profile weight \(1/4\), the supplementary profile \(3/4\). Read supplementary weights for the original 45 anchors, then three extra anchors with their count, then a knot and star section. Interpolate the original 333 splines on the union grid before adding the other 300 squares. The result has 48 anchors and 633 squares on 51 knots. Both profiles use the same count and operator data. Weighting two valid families of inequalities this way preserves nonnegativity. The penultimate square in the second profile has order 12 and raw weight 7500000 in billionths. Its spline is one from 11.4 to 11.7, zero below 11.1 and above 11.9, and linear on the two ramps. In particular the contribution at two lengths near 11.5 with opposite side near 2 has negative cross term, while the full square still has nonnegative average. The last square has order zero, raw weight 4200000, and opposite signs at the two plateaus from 15.5 to 15.65 and 17.25 to 17.4. Each plateau tapers to zero over 0.2 on either side. Both squares use exactly the same verification as the others.
* The remaining lines specify computational effort. `bound ny ns B low high mode` adds an angular layer for incident pairs whose larger side starts in the indicated band. Mode 0 uses all pairs. Modes 1 and 2 use the two pairs containing the shortest side, with mode 1 omitting motion losses. Modes 3, 4 and 5 select the first two, outer two or last two sides respectively. `split small medium far cusp` bisects long active intervals with threshold selected at 4.6 and 7, also grading the mesh near 2. `check detail` reevaluates all survivors with the accumulated bounds. Higher detail allows finer angular subdivision. The schedule cannot assert any result on its own.

If the complete scan terminates with no survivors, \(\Phi<0\) for every triangle of the supposed counterexample and hence for their finite average. This contradicts Section 4 and proves the claim.

## 9. Certificate result

Both the normal and audit runs exited with status zero. They produced identical counts and residual volumes at every checkpoint. The generated radial and coarse angular tables agreed byte for byte. These counts refer to the closed three-distance scan and its inputs.

| Check | Result |
|---|---:|
| Cells times miss counts times bins | 9,984 |
| Minimum integer surplus | 262,683 |
| Deficit ticks | 0 |
| Radial intervals for seventeen sites | 9,691 |
| Initial side intervals | 1,199 |
| Initial sorted triangle products | 139,089,460 |
| Subdivision rounds | 8 |
| Final side intervals | 11,086 |
| Terminal products | 150,507,622 |
| Total box checks including reevaluations | 160,437,660 |
| Failed or remaining products | 0 |

In the last round 1,825 parents yielded 11,048 candidates. Inherited enclosures left 3,151 products. The layer with 8 by 4 spatial subdivisions per cell and 8,192 angular bins used 1,839 distinct incident pairs and certified all 3,151. The final residual volume numerator was zero. More importantly, the list was empty. This gives the contradiction in Section 8 and proves \(\sigma\ge17\) under the stated arithmetic assumptions.

## Appendix A. The ordinary sixteen-site theorem and the common estimates

The lemma says that sixteen planar sites admit a cover by disjoint open unit disks. The two programs in this appendix are `spectrum16.cpp` and `repair16.cpp` compiled without `MARKED`. They share `sixteen.hpp`. References to numbered sections and equations in the appendices are local to Appendix A unless otherwise specified. We give the sixteen-site argument in full because it supplies both the projection reduction and the analytic estimates for the main verifier.

### 1. A per-site inequality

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

### 2. Weights and translation measures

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

#### A finite smoothing convolution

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

### 3. Reduction to radial functions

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

### 4. Repairing a singleton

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

### 5. Enclosing the radial function

#### Orbits and spatial coefficients

The code in `spectrum16.cpp` takes the 30 degree sector \(i>0,0\le2j\le i\), with \(v=i^2-ij+j^2\), \(f=2\pi\sqrt{v/3}\) and \(4v\le3(176)^2\). This sector is between angles minus 30 degrees and zero. The multiplicity is six on its two rays and twelve in the interior. In this sector \(v\ge3i^2/4\), so \(i\le176\) suffices.

For \(r_k,z_k\), take \(v=r,z\) respectively and fold the spatial integral exactly as in Section 2. After the axis interchange the integrand in one of the three terms of the orbit average is
\[
 2\sqrt3\cos(\pi i' y)
  \int_{l(y)}^{l(y)+w(y)}v(X,y)\cos\big(\pi(2j'-i')X/\sqrt3\big)\,dX.
\]
Average these terms over the same three successive index pairs as before and integrate in \(y\) from 0 to \(1/2\). The inner integral splits into sixteen constant-weight intervals and uses sine differences, or lengths at zero frequency. The values called areaCell are the corresponding integrals for single cells with constant one at zero frequency. They depend only on the row.

For the outer integral use 320 equal panels aligned with the rows, with the ten-point Gauss–Legendre rule on each. In `sixteen.hpp`, the Legendre three-term recurrence encloses the endpoint signs in ten disjoint brackets, proving that these contain all ten roots. We use the Gauss–Legendre formula, exact through degree 19 with positive weights \(2(1-t^2)/(100 P_9(t)^2)\) at roots of \(P_{10}\) on \([-1,1]\). The code encloses these weights by evaluating on the brackets.

Here is a direct remainder estimate. Continue the formula from each panel to the complex disk of radius \(1/128\) about its midpoint, retaining the row weights. On it \(|y|<0.51\), the square root is analytic and \(|l'|<0.6\). For fixed real \(s\in[0,1]\), \(X=(1-s)l+s(2-y)/\sqrt3\) therefore has \(|\Im X|\le0.6/128\), and \(|w|<3\). Both component frequencies are below 704 in absolute value. Writing the inner integral in the variable \(s\), the product of cosines has modulus at most \(\exp(704\cdot1.6/128)<10^4\). The input bounds give \(|v|\le2\). Thus \(2\cdot10^6\) bounds the full analytic integrand. The panel half-length is \(1/1280\), so the Cauchy estimate for the Taylor remainder after degree 19 is at most \(2\cdot10^6\,10^{-20}/0.9\). Both integration and the positive rule have total mass \(1/2\) over all panels. The code pads the sum for a moment by \(10^{-12}\). For an area cell the integrand is just \(2\sqrt3 w/16\), bounded by 1, and padding \(10^{-14}\) suffices.

#### Bessel enclosures and bounds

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
The integrated remainder satisfies \(|E|\le B(x)a_n(1+j(n+1/2)/x)\). These are the terms and remainders in `sixteen.hpp`. The number of terms can be chosen independently at each argument.

#### Infinite tail and interpolation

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

### 6. Interval bounds for one angular loss

Except for the short interval at zero treated below, \(d>0\). An initial disk contributes an arc on the circle of radius \(d\) about \(p\), with center at the argument of its offset from \(p\). The same is true at contact. In both packings the offset length \(r\) is at least one, at contact by separation from the designated disk which touches \(p\). Thus the half-width is
\[
 \arccos\left(\min\{1,(r^2+d^2-1)/(2rd)\}\right).
\]
Endpoints do not affect arc lengths. Sum initial lengths and subtract intersections with final arcs. A stationary initial disk contributes no loss. For each moving initial disk the code retains its own final arc and may use some neighboring final arcs. Omitting a subtraction only enlarges the bound. The selected neighboring arcs are distinct, and disjoint in their interiors by final clearance.

The initial center enumeration \(|i|\le37, |j|\le63\) suffices because \(d\le60\) and \(|p|\le2/\sqrt3\). Any omitted center has distance greater than 61 from \(p\). Also \(|p-(1,1/4)|<0.3125\) since \(|p_x-1|<0.16\) and \(|y-1/4|\le1/4\). This justifies the preliminary block filter in `repair16.cpp`.

#### Contact time and offsets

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

#### One-sided bounds and integration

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
In fact the minimum is concave in the affine data, and the interval intersection formula gives the claim whenever this bound is positive. Negative lower values may be retained. One chosen lift per final arc gives disjoint interiors on the line because the circular arcs have disjoint interiors. Thus subtracting any fixed subset of these interpolated bounds from twice the enlarged initial radius majorizes the loss. Only after summing these subtractions do we increase negative loss corners to zero. The heuristic choice of subset in `repair16.cpp` does not affect validity.

Since the resulting corners are nonnegative, replace \(w\) by its upper chord in \(y\) by convexity. The means of this chord times a bilinear basis function in \(y,s\) are \((2w_L+w_R)/12\) or \((w_L+2w_R)/12\), according to the \(y\) endpoint. These give the integrated upper endpoints in distance. For a subcell of side ratio \(1/n\) inside its policy cell the multiplying factor is
\[
 \frac{240\sqrt3\,\omega\,\rho_e}{256\cdot2\pi n^2}.
\]
The contribution remains a linear majorant over the distance interval.

On \(0\le d\le10^{-4}\), any loss requires an initial miss at the designated index and a hit at its partner. For fixed displacement the area of one unit disk outside a translated copy is at most \(2d\), by slicing along the displacement. The difference of the two torus projections is contained in the projection of the planar difference. Hence this event has probability at most \(2d/A\), giving \(D(d)\le240\cdot8\cdot 10^{-4}/\sqrt3\). This includes repetitions.

### 7. Arithmetic and adaptive subdivision

The verifier assumes IEEE 754 binary64 with gradual underflow, round-to-nearest, correctly rounded basic operations and square root. Compile without fast math or contraction as in verify.sh and keep assertions enabled. `sixteen.hpp` rounds outward by the adjacent representable number for each inexact basic operation. The main build steps the binary64 bit representation, with zero handled separately. The audit build instead uses std::nextafter. Negation, exactly representable integer conversions, comparisons and exact doublings need no padding. Interval squares use absolute endpoint bounds. Square roots can clip the lower end at zero for known nonnegative quantities. All denominators passed to recip have strictly positive lower bounds. Selection of a convenient integer in argument reduction and the priorities in adaptive refinement may use ordinary floating arithmetic, since the enclosures are verified independently of these choices.

Machin's identity gives \(\pi=16\arctan(1/5)-4\arctan(1/239)\), by the tangent addition formula. The arctangent series through degree 31 has remainder at most \(0.42^{33}/33<10^{-13}\) on the checked arguments. Phase computations use a dominant coordinate, a quadrant adjustment and the half-angle formula. Cosines for the multiples of \(\pi/128\) use the even series through degree 32 on \([-3.15,3.15]\), with remainder at most \(3.15^{34}/34!<10^{-19}\). To evaluate a cosine at other arguments, subtract a multiple of \(\pi/128\) using intervals and check that the remainder has magnitude below 0.013. The cosine and sine polynomials of degrees six and seven there have combined remainder at most \(0.013^8/8!+0.013^9/9!<10^{-19}\). The bounds use the actual binary64 padding constants with room to spare.

The proof inputs are small enough for exact integer conversion before scaling. The motion test uses integers of magnitude at most 1140 for projections before scaling. Subdivision doubles the spatial resolution up to \(n=8192\) with indices below \(16n\), so the index formulas and \(n^2\) fit signed 32-bit integers. Distance endpoints are integers up to 60 million. Policy sums and the box count use 64-bit integers. The file-to-integer conversion of radial endpoints is checked before taking the ceiling.

The second program checks contiguous coverage of radial.dat. It divides the distance range into 600 blocks of length 0.1, with the special initial segment in Section 6. Starting distance steps, clipped at block ends, are 0.0005 below 3, 0.002 to 4, 0.005 to 8, and 0.0125 above 8. For each distance interval the queue starts with one spatial box per relevant disk, cell and motion. A replacement removes a parent and inserts its four children. The interval endpoint sums stay upper bounds on the sums of the stored values by subtracting the stored parent endpoints and adding child endpoints with upward rounding. A wide distance interval can itself be split, in which case both parts are checked from scratch. A failure at the refinement limit or on an empty queue is recorded as an unresolved interval and prevents success.

On each overlap of a motion interval with a radial interval, the motion and radial upper bounds are linear. Their sum is checked at both ends of the overlap. Coverage therefore includes every real distance, even at tangencies and between radial knots. Every block has its own output record, and only the maximum over all blocks can certify the bound.

### 8. Result and conclusion

There are 80 velocity fields, 275 positive cell and motion choices, 15 nonzero entries of \(z\) and four plane wave terms. Both stages use the exact dyadic target \(-3/64\) from `sixteen.hpp`. The normal run produced

    conditional weight [3.04923779728,3.04923780825], normalized upper 0.496419737448
    operator masses 2.793341819 and 0.906670913, minimum denominator lower 0.0151184334297
    spectrum 7139 orbits, 5062 terms, tail 0.05088695018 constant [-1.62232200809,-1.62232190268]
    24900 radial intervals enclosed
    blocks 0..599  intervals 11461  boxes 180717100  largest upper -0.0468750681262 at 303000..303500 ppm
    CERTIFIED D+R < -0.046875 over [0,60]

The printed decimals are rounded for display. The actual comparisons use the binary upper endpoints before printing. Adaptive refinement stops as soon as the target is reached. Thus the reported interval need not contain a maximizer of the actual function.

It follows that \([D+R]<-3/64\), contradicting (3). This proves the theorem under the stated arithmetic assumptions.

## Appendix B. Excluding a close pair

The extra clearance argument uses `cap.cpp`, `spectrum16.cpp` and `repair16.cpp` compiled with `MARKED`. It covers any seventeen sites having a pair at distance at most \(1/400\).

### One site with extra clearance

Replace the close pair by its midpoint. Require this marked site to be covered at distance strictly below \(s=799/800\), with the usual strict unit threshold at the other fifteen sites. Center separation remains at least two. The triangle inequality gives the asserted result. It suffices to prove this stronger sixteen-index statement independently of any remaining seventeenth site.

In a smallest counterexample with at most sixteen indices and at most one marked index, the graph joining distances at most four is connected. Otherwise take separate covers, keep only centers used to cover the corresponding component, and combine them. If necessary repeat an ordinary index to reach sixteen. A single index is trivial, and an ordinary counterexample is excluded by Appendix A. We may thus assume one marked index and diameter at most 60.

Use the notation of Sections 1–4 of Appendix A. Write \(H_s\) for the miss indicator at radius \(s\), and \(J=H_s-H\) for the added annulus. At the marked index replace
\[
 (H,z,r)\longmapsto(H+J,z+J,r).
\]
Define all sums with the appropriate index functions. In particular \(M\) counts these misses, \(N=M-1\), and the translated counts used in \(F\) use this same \(N\). Since \(h=H-z\) and \(r\) stay unchanged, so do the singleton weight and all the ordinary motion probabilities. On a singleton in the extra annulus the weight is zero. This removes the need for any additional motion policy there.

#### Miss cap

A counterexample has \(M\ge1\) in every pose. With the nonnegative translation weights in cap.txt let \(W=\sum w_t\). Then
\[
 M(x)\le M(x)+\sum_t w_t M(x+t)-W
 \le16\sup_p\big(H_s(p)+\sum_t w_t H_s(p+t)\big)-W.
\]
An input triple \(a,b,w\) represents each of the twelve symmetries of \((a/T,b/(T\sqrt3))\), with multiplicities and individual weight \(w/(12d)\), for header \(T,n,14,d\). The lattice is in the original axes of Section 1. By symmetry the torus reduces to \(0\le y\sqrt3\le x\le1\). Indeed the Voronoi hexagon has a perpendicular bisector at \(x=1\) and the sector spans zero to thirty degrees. In coordinates \((x,\sqrt3 y)\) the translated lattice has periods 2 and 6 and two parity classes. The folded distances to those classes are \((u,v)\) and \((1-u,3-v)\) with \(0\le u\le1,0\le v\le3\).

The integer program `cap.cpp` tests boxes of half-width \(1/l\) in each scaled coordinate and centers \((a,b)/l\). The initial half-plane grid covers the sector. Terms are dropped only when a single parity class satisfies
\(3(lu+1)^2+(lv+1)^2<3\lfloor sl\rfloor^2\).
This guarantees a strict hit throughout the box. A term put into the fixed sum is charged its entire weight on all descendants, always safe even with the floor. The recursion subdivides into four boxes. The largest denominator \(l\) for these inputs is at most \(156\cdot2^{18}\), fitting all products in signed 64 bits. The resulting upper bound \(16798972080/1200000000<14\) proves \(M\le13\).

Thus the two nonnegative functions \(T,V-T\), the identity at a singleton and the square completion with \(I-P+2Q\) in Section 1 still apply. All functions used in the nonnegative convolutions retain the required signs.

#### Fourier changes

Use the ordinary notation at a nonconstant frequency of length \(f\). Write \(Y=r_k+F_k+U_k+Q_k V_k\) and \(\ell=1-P_k+2Q_k\) after factoring out the ordinary character sum. At the marked index the extra coefficient of \(M\) is
\[
 j=-\pi s J_1(fs)/(\sqrt3 f)-H_k.
\]
The extra coefficient of \(U\) is \(t=2j\). For \(Y\) it is
\[
 g=t+j\sum_{a=1}^{324}\nu_{a-1}p_a(k)+Q_k(t-j/12).
\]
There is no change to \(C\). In the expansion of the quadratic form, the ordinary ordered-pair coefficient \(c_k\) of Section 3 therefore changes by
\[
 e_k=Yg/\ell-t(U_k+r_k)
\]
on each ordered pair touching the marked index. The single marked diagonal changes by \(2e_k+g^2/\ell-t^2\). The code includes orbit multiplicity in coeff, cross and diag. At zero use the ordinary *full* means of \(Y,U,C\), \(j=\pi(1-s^2)/(2\sqrt3)\) and unit shift multipliers. The constant change is \((2Y+g)g/\ell-t(2U+t+2C)\). Denote the sum of this and the nonconstant diagonal changes by \(\Delta\). Above the smoothing support \(g=t,\ Y=U_k+r_k,\ \ell=1\), so both changes vanish identically. The original Parseval bound for the tail applies. No additional infinite sum is estimated.

#### Mixed losses and final comparison

Let \(D_o,R_o\) denote the ordinary functions in Appendix A. Define \(R_m\) by replacing \(c_k\) by \(c_k+e_k\) only in the off-diagonal Bessel terms. Keep all ordinary constants and the same auxiliary waves. For \(D_m\) use two integrals with factor 120 each. One moves a marked root to threshold \(s\) and tests an ordinary partner. The other moves an ordinary root to threshold 1 and tests the marked partner at threshold \(s\), both initially and finally. As before, if all partners remain strictly hit, a small further motion covers the root. Each integral is over the ordinary miss sector because the added annulus has weight zero.

There are 210 ordinary and 30 mixed ordered pairs. Write brackets with the appropriate subscript for the means on these classes. The necessary inequality becomes
\[
 0\le \tfrac78[D_o+R_o]_o+\tfrac18[D_m+R_m]_m+\Delta.
\]
The standard code verifies \(D_o+R_o<\tau=-3/64\). The marked build of `spectrum16.cpp` adds \(7\tau+8\Delta\) to the constant of the mixed table. The marked build of `repair16.cpp` proves
\(D_m+R_m+7\tau+8\Delta<0\) throughout \([0,60]\). Together these are a contradiction. The printed conditional-weight comparison from `spectrum16.cpp` refers to the ordinary normalization only.

#### Changes to the interval integration

Sections 5–7 of Appendix A apply with the following replacements.

* In the time equation for the root use \(|p|^2-c_r^2\) instead of \(|p|^2-1\), where \(c_r\) is its threshold. The Taylor remainder and inward derivative checks are identical. The center offset at the final origin has exact length \(c_r\).
* In the angular cosine use \((r^2+d^2-c_p^2)/(2rd)\) for partner threshold \(c_p\). The same residual formula holds with every unit squared radius in its numerator replaced by \(c_p^2\). Initial offsets have length at least one. At a marked final origin, the partner circle can extend through more than a semicircle or even be wholly covered. For the lower half-width only, restrict that hit to the arc about the center direction with half-width at most \(\pi/2\). If the cosine interval reaches below zero use the constant lower bound at its upper endpoint clipped to \([0,1]\). This deliberately underestimates final hits. All other final centers are at least \(2-c_r\) away. Omitting any final subtraction remains safe.
* The tiny-distance loss estimate still holds because positive root weight requires an ordinary miss, and every initial partner hit is an ordinary hit. The angular enumeration, input scales and arithmetic checks are as in Appendix A. The mixed sum uses half the usual factor for each of the two directions.

The upper endpoint for \(\Delta\) was below 0.022621068. The largest adjusted upper was below \(-8.05\cdot10^{-6}\) over 11,461 distance intervals with 288,667,800 spatial evaluations. Refinement stops at the first strictly negative upper for each interval. The smallest recorded slack need not be close to the actual extremal value.

## Appendix C. Excluding a large diameter

Here and throughout this appendix suppose the seventeen sites form a counterexample. Every proper subset is coverable by Appendix A. The final scalar cap inequalities below are verified by `radial17.cpp`.

### A prefix bound

In any fixed unit direction, sort the projected coordinates as \(0=x_0\le\ldots\le x_{16}=D\), translating the configuration. Set \(e_i=x_i-2i\). We claim
\[
              e_{16}\le e_i\le 0.
\]
More precisely every proper prefix through \(i\) can be covered with all centers projected at or below \(2i-1+\epsilon\) for any small \(\epsilon>0\). For \(i=0\) take a center displaced by \(-1+\epsilon\) along the projection. If the prefix through \(i-1\) has this property and \(x_i>2i\), cover the suffix starting at \(i\) separately by the sixteen-site theorem. Discard unused centers. All its needed centers project strictly above \(x_i-1\), giving at least two units of separation for small enough \(\epsilon\). This would be a cover. Thus \(x_i\le2i\), including for the final site.

For \(i<16\), if \(x_i\le2i-2\) the sixteen-site theorem directly gives the prefix claim. Otherwise append a single center at projection \(2i-1+\epsilon\) and the site's transverse coordinate. It is at least two units from all earlier centers and covers the site strictly for small enough \(\epsilon\). This proves the induction. Reverse the direction to obtain the other inequality and the corresponding suffix covers.

### Diameter strictly below 29.4

Suppose \(D\ge29.4\). Then \(-2.6\le e_{16}\le e_i\le0\). Write \(a=0.75,\ p=1.888,\ w=2-p=0.112\). If every pair \(i<j\) has
\[
             e_i-e_j< 2a+(j-i)w,
\]
we can choose projected centers \(z_i\in[x_i-a,x_i+a]\) with consecutive gaps at least \(p\). Take \(z_i=\max_{h\le i}(x_h-a+(i-h)p)\). Give each center a transverse displacement of either sign and size 0.661, choosing the sign away from the previous center. Each displacement has norm below one. Adjacent squared distances are at least \(p^2+0.661^2>4\), and all other separations follow from the projected gaps. This would cover the configuration.

Choose a violating pair with least \(k=j-i\). Since \(1.5+10w>2.6\), we have \(1\le k\le9\). Put
\[
 r=1+e_i,\qquad s=1+e_{16}-e_j,\qquad b=1.5+kw+1-2.6.
\]
Both \(r,s\le1\), their sum is at least \(1+b\), and each is at least \(b>0\). It suffices to cover sites \(i,\ldots,j\) with centers in the open strip
\[
             x_i-r < x < x_j+s .
\]
Its edges are \(2i-1\) and \(2j+1+e_{16}\). After discarding unused centers, finitely many strict strip margins remain. Choose \(\epsilon\) smaller than those margins in the prefix and suffix assertions. Centers from the prefix through \(i-1\) and suffix from \(j+1\) have the required separation from the strip and from each other.

For \(k=1\) the projected gap is at most 0.388. Place a column of disks with centers at projection \(x_i\) and transverse spacing two. A uniform transverse shift gives at most \(2(1-\sqrt{1-0.388^2})<1\) expected misses.

For \(k\ge2\) translate the ordinary triangular lattice uniformly and discard centers outside the strip. In units of a lattice cell, a lost circular cap at distance \(u\ge0\) has area
\[
 C(u)=\frac{\arccos u-u\sqrt{1-u^2}}{2\sqrt3}\quad(0\le u\le1),
 \qquad C(u)=0\quad(u\ge1).
\]
Since lattice disks have disjoint interiors, the hit probability equals the retained area in the site's unit disk divided by the lattice cell area. A point one step inward from either endpoint is more than 0.388 farther from the corresponding edge, by minimality of \(k\). A point at least two steps inward is at least \(4-2.6>1\) farther, by the bounds on \(e_i\). Consequently the expected misses are bounded by
\[
 (k+1)q+F(r)+F(s),\qquad F(u)=C(u)+C(u+0.388).
\]
The derivative of \(C\) below one is \(-\sqrt{1-u^2}/\sqrt3\). Thus \(F\) is decreasing and convex. The maximum under the constraints on \(r,s\) occurs at \((b,1)\) or \((1,b)\). The largest of the eight upper bounds on \((k+1)q+F(b)\) is below 0.946. In every case a placement with zero misses exists. This rules out the supposed projection span. Taking the direction of a diameter proves the claim.

