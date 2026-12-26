import UncondCore.Cover
/-!
# The repair cost with one marked site

`mr = true`: the moved site has clearance 799/800 and its partner 1.
`mr = false`: the moved site has clearance 1 and its partner 799/800.
Everything that does not depend on the two radii is taken from `UncondCore.Cover`.
As there, every `Float` is only a hint.
-/
namespace Cert.Mark

/-- Square of the partner's radius: 1 or (799/800)². -/
def partner2 (mr : Bool) : Ball := if mr then Ball.ofInt 1 else Ball.rat 638401 640000
/-- 1 minus the square of the radius of the moved site. -/
def gap2 (mr : Bool) : Ball := if mr then Ball.rat 1599 640000 else ⟨0, 0⟩
def partnerF (mr : Bool) : Float := if mr then 1 else 638401 / 640000

/-- As `Cert.mkDom`; the contact time solves |p - τV|² = (radius of the moved site)². -/
def mkDom (mr : Bool) (R : Rad) (diff : Int) (a b : Int) (k : Nat) : Option Dom :=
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
    let C := (sw.mul ((l.add l).add sw)).addB (gap2 mr)
    let disc := (B.mul B).sub (C.mulB A)
    let dq : Int := Nat.sqrt ((disc.c * one).toNat)
    if 0 ≤ disc.lo ∧ 0 < dq then
      let tau := (B.sub (disc.sqrt dq)).mulB A.inv
      let L := widthUp (a * (2 * hy))
      let H := widthUp ((a + 1) * (2 * hy))
      some ⟨y, x, tau, R.d, R.dd, R.invd, (2 * L + H) / 12 + 1, (L + 2 * H) / 12 + 1⟩
    else none
  else none

/-- Enclosures of u = ρ - d and of 1 - (c² - u²)/(2ρd) = (ρ² + d² - c²)/(2ρd),
c the partner's radius. -/
def cosine (mr : Bool) (D : Dom) (z : Disk) : Option (AF × AF) :=
  let r2 := (z.zx.mul z.zx).add (z.zy.mul z.zy)
  let rq : Int := Nat.sqrt ((r2.c * one).toNat)
  if 0 ≤ r2.lo ∧ 0 < rq then
    let rho := r2.sqrt rq
    if 0 < rho.lo then
      let u := rho.sub D.d
      let t := ((u.mul u).neg.addB (partner2 mr)).mul ((rho.inv.mul D.invd).mulB ⟨one / 2, 0⟩)
      some (u, t.neg.addI one)
    else none
  else none

/-- A constant below arccos c (or below π/2 if c < 0), without any sign condition on c. -/
def flat (T : Array CS) (c : AF) (k : Int) : Option AF :=
  match angle? T k with
  | none => none
  | some t =>
    if 0 ≤ k ∧ k ≤ 1608 ∧ (k = 0 ∨ c.hi ≤ t.cos.lo) then some ⟨k * 274877906944, 0, 0, 0, 0⟩ else none

def hint (mr : Bool) (d x y : Float) : Float × Float :=
  let r2 := x * x + y * y
  let c := (r2 + d * d - partnerF mr) / (2 * Float.sqrt r2 * d)
  (Float.atan2 y x, if c ≥ 1 then -1 else Float.acos (fmax c (-1)))

def pick (mr : Bool) (m : Array (Int × Int)) (d x y t phi half : Float) (i j : Int) : List HArc :=
  let l := nbrs.filterMap fun p =>
    let a := i + p.1
    let b := j + p.2
    let v := vel m a b
    let zx := 1.7320508075688772 * Float.ofInt a - x + t * Float.ofInt (v.1 + v.2) / 1440
    let zy := Float.ofInt b - y + t * 1.7320508075688772 * Float.ofInt (v.1 - v.2) / 1440
    let (f, h) := hint mr d zx zy
    let f := if f - phi > fpi then f - 2 * fpi else if f - phi < -fpi then f + 2 * fpi else f
    if h > 0 ∧ f - h < phi + half - 1e-9 ∧ f + h > phi - half + 1e-9 then some ⟨a, b, v, f, h⟩ else none
  l.mergeSort fun p q => p.phi ≤ q.phi

/-- The cosine is known to be nonnegative: only the origin disk at contact is closer than 1
to the moved site, and then only if that site is the marked one; d ≥ 1/20 is enough. -/
@[inline] def signed (mr : Bool) (D : Dom) (i j : Int) : Bool :=
  !mr || i != 0 || j != 0 || one ≤ 20 * D.d.lo

/-- Enclosures of both ends of the arc of a moved disk. -/
def target (mr : Bool) (T : Array CS) (D : Dom) (h : HArc) (m : Array (Int × Int)) : Option (AF × AF) :=
  if (h.i + h.j) % 2 ≠ 0 then none else
  let z := after D h.i h.j (vel m h.i h.j)
  match phase T z (rnd h.phi), cosine mr D z with
  | some f, some (_, c) =>
    let kl : Int := if c.hi ≥ one then 0 else pos (ofF (Float.floor (Float.acos (toF (max 0 c.hi)) * 1024 - 1e-6)))
    let R := if signed mr D h.i h.j then
        let kh : Int := ofF (Float.ceil (Float.acos (toF (max 0 c.lo)) * 1024 + 1e-6))
        secant T c kl (min 1608 (max kh (kl + 1)))
      else flat T c (min 1608 kl)
    match R with
    | some R => some (f.sub R, f.add R)
    | none => none
  | _, _ => none

def gapsF (u : Float) : List (Float × Float) → Float → Float
  | [], h => fmax 0 (h - u)
  | (p, q) :: t, h => fmax 0 (p - u) + gapsF q t h

def boxCost (mr : Bool) (T : Array CS) (m : Array (Int × Int)) (D : Dom) (i j : Int) : Cost :=
  let z := before D i j
  match cosine mr D z with
  | none => full D
  | some (u, c) =>
    if one ≤ u.lo ∨ u.hi ≤ -one then ⟨0, 0, 0⟩ else
    let (f0, _) := hint mr (toF D.d.c) (toF z.zx.c) (toF z.zy.c)
    let lo := toF c.lo
    let c0 := fmin (toF c.c) (1 - (1 - lo) / 3)
    let k0 : Int := max 1 (min 1608 (rnd (Float.acos (fmax 0 c0))))
    match phase T z (rnd f0), tangent T c k0 with
    | some f, some A =>
      let h0 := if c.c ≥ one then 0 else Float.acos (toF c.c)
      let arcs := pick mr m (toF D.d.c) (toF D.x.c) (toF D.y.c) (toF D.tau.c) f0 (toF A.c) i j
      match arcs.mapM (fun h => target mr T D h m) with
      | none => full D
      | some ts =>
        let E := gaps (f.sub A) ts (f.add A)
        let L := cornerSum D E false
        let R := cornerSum D E true
        let g := gapsF (f0 - h0) (arcs.map fun a => (a.phi - a.half, a.phi + a.half)) (f0 + h0)
        ⟨L, R, (L + R) / 2 - ofF (g * 281474976710656.0) * (2 * (D.wl + D.wh))⟩
    | _, _ => full D

def costOf (mr : Bool) (T : Array CS) (m : Array (Int × Int)) (i j : Int) : Option Dom → Cost
  | none => ⟨4 * one * one, 4 * one * one, 4 * one * one⟩
  | some D => boxCost mr T m D i j

def refine (mr : Bool) (T : Array CS) (m : Array (Int × Int)) (diff : Int) (R : Rad) (i j thr : Int) :
    Nat → Int → Int → Nat → Option Dom → Int × Int
  | 0, _, _, _, D => let c := costOf mr T m i j D; (c.l, c.r)
  | n + 1, a, b, k, D =>
    let c := costOf mr T m i j D
    if c.score >>> (2 * k) ≤ thr then (c.l, c.r) else
      let go := fun a b => refine mr T m diff R i j thr n a b (k + 1) (mkDom mr R diff a b (k + 1))
      let p := go (2 * a) (2 * b)
      let q := go (2 * a) (2 * b + 1)
      let r := go (2 * a + 1) (2 * b)
      let s := go (2 * a + 1) (2 * b + 1)
      ((p.1 + q.1 + r.1 + s.1) / 4 + 1, (p.2 + q.2 + r.2 + s.2) / 4 + 1)

def jobSum (mr : Bool) (T : Array CS) (V : Array (Array (Int × Int))) (R : Rad) (N : List (Int × Int))
    (thr : Int) (c mo lam : Nat) : Int × Int :=
  if lam = 0 then (0, 0) else
  let m := V.getD mo #[]
  let o := vel m 0 0
  let W := omegaT c * (lam : Int)
  let D := mkDom mr R (o.1 - o.2) (c / 16 : Nat) (c % 16 : Nat) 0
  let t := thr * 1000000000000000000000000000 / W
  let p := sumP (N.map fun q => if vel m q.1 q.2 = (0, 0) then (0, 0) else
    refine mr T m (o.1 - o.2) R q.1 q.2 t 12 (c / 16 : Nat) (c % 16 : Nat) 0 D)
  (p.1 * W, p.2 * W)

def total (mr : Bool) (T : Array CS) (V : Array (Array (Int × Int))) (l r thr : Int) : Int × Int :=
  let R := mkRad l r
  let N := nodes l r
  let p := sumP ((List.range 256).map fun c =>
    let e := polT.getD c (0, 0, 0)
    addP (jobSum mr T V R N thr c e.1 e.2.2) (jobSum mr T V R N thr c e.2.1 (1000000000 - e.2.2)))
  (p.1 / (one * 1000000000000000000000000000) + 1, p.2 / (one * 1000000000000000000000000000) + 1)

def boundD (mr : Bool) (T : Array CS) (V : Array (Array (Int × Int))) (l r thr : Int) : Int × Int :=
  let t := total mr T V l r thr
  (t.1 * factorD / one + 1, t.2 * factorD / one + 1)

end Cert.Mark
