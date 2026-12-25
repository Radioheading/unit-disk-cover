import UncondCore.Num
import UncondCore.Data
/-!
# The adaptive checker for the repair cost D

Every `Float` below is only a hint (approximate angles and choices of neighbours).
The soundness theorem in `Uncond.Cover` holds for arbitrary hint values.
-/
namespace Cert

/-! ## Motions -/

def outerL (a b c : Int) : Nat :=
  if c = 0 then (if 0 < a then 41 else 47)
  else if 0 < c then
    if a = 0 then 37 else if a < 0 then 48 else
    if b = 0 then 39 else if b < 0 then 40 else 38
  else
    if a = 0 then 43 else if a > 0 then 42 else
    if b = 0 then 45 else if b > 0 then 46 else 44

def labelL (a b : Int) : Nat :=
  let i := a + b
  if iabs a ≤ 3 ∧ iabs b ≤ 3 ∧ iabs i ≤ 3 then
    let start : Nat := if i = -3 then 0 else if i = -2 then 4 else if i = -1 then 9
      else if i = 0 then 15 else if i = 1 then 22 else if i = 2 then 28 else 33
    min 36 (start + (a + 3 - max 0 i).toNat)
  else outerL a b i

def projL (n h : Nat) : Int := ((n / 4096 ^ h % 4096 : Nat) : Int) - 1140

/-- Velocity table of all motions: 49 pairs of projections for each. -/
def velT (_ : Nat) : Array (Array (Int × Int)) :=
  fieldsT.map fun p => Array.ofFn (n := 49) fun h => (projL p.1 h, projL p.2 h)

/-- The two projections of the velocity at node (i,j). -/
def vel (m : Array (Int × Int)) (i j : Int) : Int × Int :=
  m.getD (labelL ((i + j) / 2) ((i - j) / 2)) (0, 0)

/-! ## Constants and the angle table -/

/-- √3 and 1/√3. -/
def rt3 : Ball := (Ball.ofInt 3).sqrt
def irt3 : Ball := rt3.divN 3

/-- The table has step 1/1024 and covers [-angN/1024, angN/1024]. -/
def angN : Nat := 13000
def buildAngles (_ : Nat) : Array CS :=
  Array.ofFn (n := 2 * angN + 1) fun k => cosSin ⟨((k.val : Int) - angN) * 274877906944, 0⟩

/-- cos and sin of k/1024, if tabulated. -/
@[inline] def angle? (t : Array CS) (k : Int) : Option CS :=
  if 0 ≤ k + angN then t[(k + angN).toNat]? else none

@[inline] def toF (a : Int) : Float := Float.ofInt a / 281474976710656.0
@[inline] def ofF (x : Float) : Int := if x < 0 then -((-x).toUInt64.toNat : Int) else (x.toUInt64.toNat : Int)

/-! ## One box -/

/-- Data that depends on the box and the origin velocity but not on the node. -/
structure Dom where
  y : AF
  x : AF
  tau : AF
  d : AF
  dd : AF      -- d² - 1
  invd : AF
  wl : Int     -- corner weights
  wh : Int

/-- Quantities depending on the radius interval [l,r] only. -/
structure Rad where
  d : AF
  dd : AF
  invd : AF

def mkRad (l r : Int) : Rad :=
  let d : AF := ⟨(l + r) / 2, 0, 0, (r - l) / 2, 2⟩
  ⟨d, (d.mul d).addI (-one), d.inv⟩

/-- Upper bound for the width of the sector at height y. -/
def widthUp (y : Int) : Int :=
  let a := ((⟨2 * one - y, 0⟩ : Ball).mul irt3).hi
  let b := (Ball.sqrt ((Ball.ofInt 1).sub ((⟨y, 0⟩ : Ball).mul ⟨y, 0⟩))).lo
  pos (a - b)

/-- Box a/(32n) ≤ y ≤ (a+1)/(32n), b/(16n) ≤ s ≤ (b+1)/(16n), n = 2^k.
`diff` is the difference of the projections of the origin velocity. -/
def mkDom (R : Rad) (diff : Int) (a b : Int) (k : Nat) : Option Dom :=
  let hy : Int := one >>> (6 + k)
  let hs : Int := one >>> (5 + k)
  let y : AF := ⟨(2 * a + 1) * hy, hy, 0, 0, 0⟩
  let s : AF := ⟨(2 * b + 1) * hs, 0, hs, 0, 0⟩
  let l2 := (y.mul y).neg.addI one
  let lq : Int := Nat.sqrt ((l2.c * one).toNat)
  if 0 ≤ l2.lo ∧ 0 < lq then
    let l := l2.sqrt lq
    let w := ((y.neg.addI (2 * one)).mulB irt3).sub l
    let sw := s.mul w
    let x := l.add sw
    let beta : Ball := (rt3.scale diff).divN 1440
    let A : Ball := (Ball.ofInt 1).add (beta.mul beta)
    let B := x.add (y.mulB beta)
    let C := sw.mul ((l.add l).add sw)
    let disc := (B.mul B).sub (C.mulB A)
    let dq : Int := Nat.sqrt ((disc.c * one).toNat)
    if 0 ≤ disc.lo ∧ 0 < dq then
      let tau := (B.sub (disc.sqrt dq)).mulB A.inv
      let L := widthUp (a * (2 * hy))
      let H := widthUp ((a + 1) * (2 * hy))
      some ⟨y, x, tau, R.d, R.dd, R.invd, (2 * L + H) / 12 + 1, (L + 2 * H) / 12 + 1⟩
    else none
  else none

/-- A disk relative to the site: center, ρ² + d² - 1 over 2ρd, and float hints. -/
structure Disk where
  zx : AF
  zy : AF

@[inline] def before (D : Dom) (i j : Int) : Disk :=
  ⟨(D.x.neg).addB (rt3.scale i), (D.y.neg).addI (j * one)⟩

@[inline] def after (D : Dom) (i j : Int) (v : Int × Int) : Disk :=
  let vx : Ball := Ball.rat (v.1 + v.2) 1440
  let vy : Ball := (rt3.scale (v.1 - v.2)).divN 1440
  ⟨((D.x.neg).addB (rt3.scale i)).add (D.tau.mulB vx),
    ((D.y.neg).addI (j * one)).add (D.tau.mulB vy)⟩

/-- Enclosure of the direction of z, near k/1024. -/
def phase (T : Array CS) (z : Disk) (k : Int) : Option AF :=
  match angle? T k with
  | none => none
  | some t =>
    let u := (z.zx.mulB t.cos).add (z.zy.mulB t.sin)
    let v := (z.zy.mulB t.cos).sub (z.zx.mulB t.sin)
    if 0 < u.lo then
      let q := v.mul u.inv
      let m := q.mag
      some ((q.widen (m * m * m / (3 * one * one) + 1)).addI (k * 274877906944))
    else none

/-- Enclosures of u = ρ - d and of 1 - (1 - u²)/(2ρd) = (ρ² + d² - 1)/(2ρd). -/
def cosine (D : Dom) (z : Disk) : Option (AF × AF) :=
  let r2 := (z.zx.mul z.zx).add (z.zy.mul z.zy)
  let rq : Int := Nat.sqrt ((r2.c * one).toNat)
  if 0 ≤ r2.lo ∧ 0 < rq then
    let rho := r2.sqrt rq
    if 0 < rho.lo then
      let u := rho.sub D.d
      let t := ((u.mul u).neg.addI one).mul ((rho.inv.mul D.invd).mulB ⟨one / 2, 0⟩)
      some (u, t.neg.addI one)
    else none
  else none

/-- Tangent bound α + (cos α - c)/sin α ≥ arccos c, α = k/1024. It needs c ≥ 0, which
holds because all centers have distance at least 1 from the site. -/
def tangent (T : Array CS) (c : AF) (k : Int) : Option AF :=
  match angle? T k with
  | none => none
  | some t =>
    if 0 < k ∧ k ≤ 1608 ∧ 0 < t.sin.lo then
      some (((c.neg.addB t.cos).mulB t.sin.inv).addI (k * 274877906944))
    else none

/-- Secant bound αl + (cos αl - c)(αh-αl)/(cos αl - cos αh) ≤ arccos c for c ≥ cos αh.
If only c ≥ 0 is known and αh = 1608/1024, the bound holds after subtracting 1/1024. -/
def secant (T : Array CS) (c : AF) (kl kh : Int) : Option AF :=
  match angle? T kl, angle? T kh with
  | some a, some b =>
    let g := a.cos.sub b.cos
    if 0 ≤ kl ∧ kl < kh ∧ kh ≤ 1608 ∧ (kl = 0 ∨ c.hi ≤ a.cos.lo) ∧ 0 < g.lo then
      let k := (Ball.mk ((kh - kl) * 274877906944) 0).mul g.inv
      let R := ((c.neg.addB a.cos).mulB k).addI (kl * 274877906944)
      if b.cos.hi ≤ c.lo then some R
      else if k.hi * b.cos.hi ≤ 274877906944 * one ∧ 0 ≤ b.cos.hi then some (R.addI (-274877906944))
      else none
    else none
  | _, _ => none

/-- Positive part of an affine form at the corner. -/
@[inline] def cpos (a : AF) (y s d : Bool) : Int := pos (a.corner y s d)

/-- Weighted sum over the four corners with the given sign of d. -/
def cornerSum (D : Dom) (E : List AF) (d : Bool) : Int :=
  let f := fun y s => E.foldl (fun t a => t + cpos a y s d) 0
  D.wl * (f false false + f false true) + D.wh * (f true false + f true true)

/-! ### Hints -/

structure HArc where
  i : Int
  j : Int
  v : Int × Int
  phi : Float
  half : Float
deriving Inhabited

def fpi : Float := 3.141592653589793
@[inline] def fmax (a b : Float) : Float := if a < b then b else a
@[inline] def fmin (a b : Float) : Float := if a < b then a else b

/-- Approximate direction and half width of a disk (negative half width if missed). -/
def hint (d x y : Float) : Float × Float :=
  let r2 := x * x + y * y
  let c := (r2 + d * d - 1) / (2 * Float.sqrt r2 * d)
  (Float.atan2 y x, if c ≥ 1 then -1 else Float.acos c)

@[inline] def rnd (x : Float) : Int := ofF (Float.round (x * 1024))

/-- Neighbours in the packing. -/
def nbrs : List (Int × Int) := [(0,0),(1,1),(1,-1),(0,2),(0,-2),(-1,1),(-1,-1)]

/-- Hinted arcs of the moved disks that meet the arc of node (i,j), in order. -/
def pick (m : Array (Int × Int)) (d x y t phi half : Float) (i j : Int) : List HArc :=
  let l := nbrs.filterMap fun p =>
    let a := i + p.1
    let b := j + p.2
    let v := vel m a b
    let zx := 1.7320508075688772 * Float.ofInt a - x + t * Float.ofInt (v.1 + v.2) / 1440
    let zy := Float.ofInt b - y + t * 1.7320508075688772 * Float.ofInt (v.1 - v.2) / 1440
    let (f, h) := hint d zx zy
    let f := if f - phi > fpi then f - 2 * fpi else if f - phi < -fpi then f + 2 * fpi else f
    if h > 0 ∧ f - h < phi + half - 1e-9 ∧ f + h > phi - half + 1e-9 then some ⟨a, b, v, f, h⟩ else none
  l.mergeSort fun p q => p.phi ≤ q.phi

/-- Bounds, for the two ends of the radius interval, on the box average of
width times the angle lost at node (i,j), and a refinement score. The scale is 2^96. -/
structure Cost where
  l : Int
  r : Int
  score : Int
deriving Inhabited

/-- The whole circle: a bound that needs no geometry. -/
def full (D : Dom) : Cost :=
  let t := 2 * (D.wl + D.wh) * (twoPi + 1)
  ⟨t, t, t⟩

/-- Enclosures of both ends of the arc of a moved disk. -/
def target (T : Array CS) (D : Dom) (h : HArc) (m : Array (Int × Int)) : Option (AF × AF × Float) :=
  if (h.i + h.j) % 2 ≠ 0 then none else
  let z := after D h.i h.j (vel m h.i h.j)
  match phase T z (rnd h.phi), cosine D z with
  | some f, some (_, c) =>
    let kl : Int := if c.hi ≥ one then 0 else pos (ofF (Float.floor (Float.acos (toF c.hi) * 1024 - 1e-6)))
    let kh : Int := ofF (Float.ceil (Float.acos (toF (max 0 c.lo)) * 1024 + 1e-6))
    match secant T c kl (min 1608 (max kh (kl + 1))) with
    | some R => some (f.sub R, f.add R, Float.acos (toF c.c))
    | none => none
  | _, _ => none

/-- Gaps between consecutive arcs. -/
def gaps (u : AF) : List (AF × AF) → AF → List AF
  | [], h => [h.sub u]
  | (p, q) :: t, h => p.sub u :: gaps q t h

def boxCost (T : Array CS) (m : Array (Int × Int)) (D : Dom) (i j : Int) : Cost :=
  let z := before D i j
  match cosine D z with
  | none => full D
  | some (u, c) =>
    -- the circle misses the disk: |ρ - d| ≥ 1
    if one ≤ u.lo ∨ u.hi ≤ -one then ⟨0, 0, 0⟩ else
    let (f0, _) := hint (toF D.d.c) (toF z.zx.c) (toF z.zy.c)
    -- tangency point: near the center value, away from the end 1
    let lo := toF c.lo
    let c0 := fmin (toF c.c) (1 - (1 - lo) / 3)
    let k0 : Int := max 1 (min 1608 (rnd (Float.acos (fmax 0 c0))))
    match phase T z (rnd f0), tangent T c k0 with
    | some f, some A =>
      let h0 := if c.c ≥ one then 0 else Float.acos (toF c.c)
      let arcs := pick m (toF D.d.c) (toF D.x.c) (toF D.y.c) (toF D.tau.c) f0 (toF A.c) i j
      match arcs.mapM (fun h => target T D h m) with
      | none => full D
      | some ts =>
        let E := gaps (f.sub A) (ts.map fun t => (t.1, t.2.1)) (f.add A)
        let L := cornerSum D E false
        let R := cornerSum D E true
        -- loss at the center, for the refinement score only
        let g := gapsF (f0 - h0) (arcs.map fun a => (a.phi - a.half, a.phi + a.half)) (f0 + h0)
        ⟨L, R, (L + R) / 2 - ofF (g * 281474976710656.0) * (2 * (D.wl + D.wh))⟩
    | _, _ => full D
where
  gapsF (u : Float) : List (Float × Float) → Float → Float
    | [], h => fmax 0 (h - u)
    | (p, q) :: t, h => fmax 0 (p - u) + gapsF q t h

/-! ## Refinement -/

/-- Bound for one node over a box with the given geometry. -/
def costOf (T : Array CS) (m : Array (Int × Int)) (i j : Int) : Option Dom → Cost
  | none => ⟨4 * one * one, 4 * one * one, 4 * one * one⟩
  | some D => boxCost T m D i j

/-- Adaptive bound for one node over the box (a,b,k), whose geometry is D: sums over
the parts, each divided by the number of parts, at scale 2^96. -/
def refine (T : Array CS) (m : Array (Int × Int)) (diff : Int) (R : Rad) (i j thr : Int) :
    Nat → Int → Int → Nat → Option Dom → Int × Int
  | 0, _, _, _, D => let c := costOf T m i j D; (c.l, c.r)
  | n + 1, a, b, k, D =>
    let c := costOf T m i j D
    if c.score >>> (2 * k) ≤ thr then (c.l, c.r) else
      let go := fun a b => refine T m diff R i j thr n a b (k + 1) (mkDom R diff a b (k + 1))
      let p := go (2 * a) (2 * b)
      let q := go (2 * a) (2 * b + 1)
      let r := go (2 * a + 1) (2 * b)
      let s := go (2 * a + 1) (2 * b + 1)
      ((p.1 + q.1 + r.1 + s.1) / 4 + 1, (p.2 + q.2 + r.2 + s.2) / 4 + 1)

/-- Nodes whose distance to the sector may differ from d ∈ [l,r] by less than 1. The
sector lies within 5/16 of (1,1/4). The bounds use squared distances at scale 2^96. -/
def nodes (l r : Int) : List (Int × Int) :=
  let c := one / 4096
  let hi := (r + one * 21 / 16 + c) / c
  let lo := pos ((l - one * 21 / 16) / c)
  let J := (r / one + 3).toNat
  (List.range (2 * J + 1)).flatMap fun (a : Nat) => (List.range (4 * J + 1)).filterMap fun (b : Nat) =>
    let i : Int := (a : Int) - J
    let j : Int := (b : Int) - 2 * J
    if (i + j) % 2 ≠ 0 then none else
    -- squared distance of (√3 i, j) to (1, 1/4), times 4096²
    let x := (rt3.scale i).c / c - 4096
    let y := j * 4096 - 1024
    let s := x * x + y * y
    if s ≤ (hi + 1) * (hi + 1) ∧ (lo ≤ 2 ∨ (lo - 2) * (lo - 2) ≤ s) then some (i, j) else none

/-- Weight of a cell at scale 10^18. -/
def omegaT (c : Nat) : Int :=
  let z : Int := zT.getD c 0
  (1000000000 - z) * (1000000000 - z + 2 * (1190401447 - rT.getD c 0))

@[inline] def addP (a b : Int × Int) : Int × Int := (a.1 + b.1, a.2 + b.2)
def sumP : List (Int × Int) → Int × Int
  | l => l.foldl addP (0, 0)

/-- Sum over the nodes for one cell and one motion with weight lam/10^9. Scale 2^96·10^27. -/
def jobSum (T : Array CS) (V : Array (Array (Int × Int))) (R : Rad) (N : List (Int × Int))
    (thr : Int) (c mo lam : Nat) : Int × Int :=
  if lam = 0 then (0, 0) else
  let m := V.getD mo #[]
  let o := vel m 0 0
  let W := omegaT c * (lam : Int)
  let D := mkDom R (o.1 - o.2) (c / 16 : Nat) (c % 16 : Nat) 0
  let t := thr * 1000000000000000000000000000 / W
  let p := sumP (N.map fun q => if vel m q.1 q.2 = (0, 0) then (0, 0) else
    refine T m (o.1 - o.2) R q.1 q.2 t 12 (c / 16 : Nat) (c % 16 : Nat) 0 D)
  (p.1 * W, p.2 * W)

/-- Sum over all cells, motions and nodes, for radii in [l,r]. Scale 2^48.
D(d) is at most 240√3/(2π·256) times the interpolated value. -/
def total (T : Array CS) (V : Array (Array (Int × Int))) (l r thr : Int) : Int × Int :=
  let R := mkRad l r
  let N := nodes l r
  let p := sumP ((List.range 256).map fun c =>
    let e := polT.getD c (0, 0, 0)
    addP (jobSum T V R N thr c e.1 e.2.2) (jobSum T V R N thr c e.2.1 (1000000000 - e.2.2)))
  (p.1 / (one * 1000000000000000000000000000) + 1, p.2 / (one * 1000000000000000000000000000) + 1)

/-- The factor 240√3/(2π·256), rounded up, at scale 2^48. -/
def factorD : Int := (((rt3.scale 240).mul piB.inv).divN 512).hi

def boundD (T : Array CS) (V : Array (Array (Int × Int))) (l r thr : Int) : Int × Int :=
  let t := total T V l r thr
  (t.1 * factorD / one + 1, t.2 * factorD / one + 1)

end Cert
