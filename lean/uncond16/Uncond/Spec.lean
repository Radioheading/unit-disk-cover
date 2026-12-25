import Sixteen
import UncondCore.Final
import Uncond.Num
import Uncond.Defs
import Uncond.Bessel
import Uncond.Moment
import Uncond.Data

/-!
# Soundness of the radial checker

`has_waveB` and `has_J1B` need the hypothesis `Thin`. Without it they are false: for the ball
⟨1000*one, 900*one⟩ the square root ball contains 0, `Ball.inv` is then meaningless, and
`waveB` returns a negative radius. Every argument that occurs in the checker is thin:
`thin_freq`, `thin_freq12`, `thin_wave`. For `oscB` use `has_waveB_freq` and `has_waveB_wave`.
-/

noncomputable section
open scoped Real
namespace Sixteen
open Cert (Ball)
open DiskCover DiskCover.Area DiskCover.Loss.Geometry

/-! ## Frequencies -/

theorem has_freqB (n : ℕ) : (Cert.freqB n).Has (freqN n) := by
  have h := (Ball.has_rat (n:ℤ) (q := 3) (by norm_num)).sqrt (by positivity)
  have := h.mul Cert.has_twoPi
  unfold Cert.freqB freqN
  convert this using 1
  push_cast; ring

/-! ## Thin balls

`waveB` divides by the square root of its argument, and `Ball.sqrt` returns an interval of
twice the needed width. So for large arguments it needs a ball with hi ≤ 2 lo. -/

/-- The condition under which `waveB` and `J1B` are sound. -/
def Thin (b : Ball) : Prop := 12*Cert.one ≤ b.lo → b.hi ≤ 2*b.lo

theorem root_parts {v : ℤ} (h : 0 ≤ v) :
    ((Nat.sqrt ((v*Cert.one).toNat) : ℕ):ℤ)^2 ≤ v*Cert.one ∧
      v*Cert.one < (((Nat.sqrt ((v*Cert.one).toNat) : ℕ):ℤ)+1)^2 := by
  have e : (((v*Cert.one).toNat : ℕ):ℤ) = v*Cert.one :=
    Int.toNat_of_nonneg (mul_nonneg h Cert.one_pos'.le)
  constructor
  · conv_rhs => rw [← e]
    exact_mod_cast Nat.sqrt_le' _
  · conv_lhs => rw [← e]
    exact_mod_cast Nat.lt_succ_sqrt' _

theorem sqrt_lo_pos {a : Ball} (h1 : 1 ≤ a.lo) (h2 : a.hi ≤ 3*a.lo) (h3 : a.lo ≤ a.hi) :
    0 < a.sqrt.lo := by
  obtain ⟨l1,l2⟩ := root_parts (v := a.lo) (by omega)
  obtain ⟨u1,u2⟩ := root_parts (v := a.hi) (by omega)
  unfold Ball.sqrt Ball.lo at *
  dsimp only at *
  set L : ℤ := ((Nat.sqrt (((a.c-a.e)*Cert.one).toNat) : ℕ):ℤ)
  set V : ℤ := ((Nat.sqrt ((a.hi*Cert.one).toNat) : ℕ):ℤ)
  have hL : 0 ≤ L := by positivity
  have hV : 0 ≤ V := by positivity
  have o : Cert.one = 281474976710656 := rfl
  rw [o] at l1 l2 u1 u2
  have big : 1000 < L := by
    by_contra h
    nlinarith
  have k : V+1 ≤ 2*L := by
    by_contra h
    have : 2*L ≤ V := by omega
    nlinarith
  omega

theorem sqrt_thin {a : Ball} (h1 : 1 ≤ a.lo) (h2 : 1000*a.e ≤ a.c) (h3 : 0 ≤ a.e) :
    0 ≤ a.sqrt.e ∧ 100*a.sqrt.e ≤ a.sqrt.c ∧ 1000 ≤ a.sqrt.c := by
  have h4 : 0 ≤ a.hi := by unfold Ball.lo Ball.hi at *; omega
  have h5 : 998*a.hi ≤ 1001*a.lo := by unfold Ball.lo Ball.hi at *; omega
  have h6 : a.lo ≤ a.hi := by unfold Ball.lo Ball.hi at *; omega
  obtain ⟨l1,l2⟩ := root_parts (v := a.lo) (by omega)
  obtain ⟨u1,u2⟩ := root_parts (v := a.hi) (by omega)
  unfold Ball.sqrt
  dsimp only
  set L : ℤ := ((Nat.sqrt ((a.lo*Cert.one).toNat) : ℕ):ℤ)
  set V : ℤ := ((Nat.sqrt ((a.hi*Cert.one).toNat) : ℕ):ℤ)
  have hL : 0 ≤ L := by positivity
  have hV : 0 ≤ V := by positivity
  have o : Cert.one = 281474976710656 := rfl
  rw [o] at l1 l2 u1 u2
  have big : 100000 < L := by
    by_contra h
    nlinarith
  have low : L ≤ V := by
    by_contra h
    have : V+1 ≤ L := by omega
    nlinarith
  have k : 200*V ≤ 201*L := by
    by_contra h
    have h' : 201*L+1 ≤ 200*V := by omega
    have a1 : (201*L+1)^2 ≤ (200*V)^2 := by nlinarith
    have a2 : 998*V^2 ≤ 1001*(L+1)^2 := by nlinarith
    nlinarith
  refine ⟨?_,?_,?_⟩ <;> omega

theorem sh_int (a : ℤ) : Cert.sh a = a / 281474976710656 := by
  unfold Cert.sh; rw [Int.shiftRight_eq_div_pow]; norm_num

theorem iabs_pos {a : ℤ} (h : 0 ≤ a) : Cert.iabs a = a := ite_eq_right (not_lt.mpr h)

theorem freq_thin {n : ℕ} (h : 1 ≤ n) :
    0 ≤ (Cert.freqB n).e ∧ 90*(Cert.freqB n).e ≤ (Cert.freqB n).c ∧ 2000 ≤ (Cert.freqB n).c := by
  have hn : (1:ℤ) ≤ n := by exact_mod_cast h
  have a1 : 1 ≤ (Ball.rat n 3).lo := by
    unfold Ball.rat Ball.lo Cert.one; dsimp only; push_cast; omega
  have a2 : 1000*(Ball.rat n 3).e ≤ (Ball.rat n 3).c := by
    unfold Ball.rat Cert.one; dsimp only; push_cast; omega
  obtain ⟨e0,e1,e2⟩ := sqrt_thin a1 a2 (by simp [Ball.rat])
  unfold Cert.freqB
  set r := (Ball.rat n 3).sqrt
  unfold Ball.mul
  dsimp only
  rw [iabs_pos (by omega : 0 ≤ r.c),iabs_pos (by norm_num [Cert.twoPi] : 0 ≤ Cert.twoPi),
    sh_int,sh_int]
  unfold Cert.twoPi
  refine ⟨?_,?_,?_⟩ <;> omega

/-- Products of a thin ball and an exact number, as in `oscB`. -/
theorem thin_mul {f : Ball} (h0 : 0 ≤ f.e) (h1 : 90*f.e ≤ f.c) {d : ℤ} (hd : 0 ≤ d) :
    Thin (f.mul ⟨d,0⟩) := by
  intro h
  unfold Ball.mul Ball.lo Ball.hi at *
  dsimp only at *
  have p1 : 0 ≤ f.c*d := mul_nonneg (by omega) hd
  have p2 : 0 ≤ d*f.e := mul_nonneg hd h0
  have p3 : 90*(d*f.e) ≤ f.c*d := by nlinarith
  rw [iabs_pos hd,sh_int,sh_int,mul_zero,zero_add] at *
  have o : Cert.one = 281474976710656 := rfl
  rw [o] at h
  omega

theorem thin_freq {n : ℕ} (hn : 1 ≤ n) {d : ℤ} (hd : 0 ≤ d) :
    Thin ((Cert.freqB n).mul ⟨d,0⟩) :=
  thin_mul (freq_thin hn).1 (freq_thin hn).2.1 hd

/-- The four extra waves have frequency p/20. -/
theorem thin_wave {p : ℕ} (hp : 1 ≤ p) {d : ℤ} (hd : 0 ≤ d) :
    Thin ((Ball.rat p 20).mul ⟨d,0⟩) := by
  have hp' : (1:ℤ) ≤ p := by exact_mod_cast hp
  refine thin_mul (by simp [Ball.rat]) ?_ hd
  unfold Ball.rat Cert.one
  dsimp only
  push_cast
  omega

theorem thin_freq12 {n : ℕ} (hn : 1 ≤ n) : Thin ((Cert.freqB n).divN 12) ∧ Thin (Cert.freqB n) := by
  obtain ⟨h0,h1,h2⟩ := freq_thin hn
  constructor
  · intro h
    unfold Ball.divN Ball.lo Ball.hi at *
    dsimp only at *
    unfold Cert.one at h
    push_cast at *
    omega
  · intro h
    unfold Ball.lo Ball.hi at *
    unfold Cert.one at h
    omega

/-! ## Bessel functions -/

theorem J1_bound (x : ℝ) : |J1 x| ≤ 1 := by
  unfold J1
  simpa only [MeasureTheory.probReal_univ,mul_one,Real.norm_eq_abs] using
    MeasureTheory.norm_integral_le_of_norm_le_const
      (μ := Loss.Geometry.rot) (f := fun θ => Real.sin (x*Real.cos θ)*Real.cos θ) (C := 1)
      (Filter.Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs,abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans
          (Real.abs_cos_le_one _))

def hornerR (u : ℝ) : List (ℤ × ℕ) → ℝ
  | [] => 0
  | (p,q)::l => (p:ℝ)/q + u*hornerR u l

theorem has_horner {t : Ball} {u : ℝ} (h : t.Has u) :
    ∀ l : List (ℤ × ℕ), (∀ p ∈ l, 0 < p.2) → (Cert.horner t l).Has (hornerR u l)
  | [], _ => by simp [Cert.horner,hornerR,Ball.Has]
  | (p,q)::l, hl => by
    have h1 := has_horner h l fun a ha => hl a (List.mem_cons_of_mem _ ha)
    exact (Ball.has_rat p (hl (p,q) List.mem_cons_self)).add (h.mul h1)

def j0R (u : ℝ) : ℕ → ℝ → ℝ
  | 0, p => p
  | k+1, p => j0R u k (1 - u*p/((k+1)*(k+1) : ℕ))
def j1R (u : ℝ) : ℕ → ℝ → ℝ
  | 0, p => p
  | k+1, p => j1R u k (1 - u*p/((k+1)*(k+2) : ℕ))

theorem has_j0Loop {t : Ball} {u : ℝ} (h : t.Has u) : ∀ (k : ℕ) {p : Ball} {v : ℝ}, p.Has v →
    (Cert.j0Loop t k p).Has (j0R u k v)
  | 0, _, _, hp => hp
  | k+1, _, _, hp => has_j0Loop h k (by
      have := (Ball.has_ofInt 1).sub ((h.mul hp).divN (n := (k+1)*(k+1)) (by positivity))
      simpa using this)
theorem has_j1Loop {t : Ball} {u : ℝ} (h : t.Has u) : ∀ (k : ℕ) {p : Ball} {v : ℝ}, p.Has v →
    (Cert.j1Loop t k p).Has (j1R u k v)
  | 0, _, _, hp => hp
  | k+1, _, _, hp => has_j1Loop h k (by
      have := (Ball.has_ofInt 1).sub ((h.mul hp).divN (n := (k+1)*(k+2)) (by positivity))
      simpa using this)

theorem j0R_eq (u : ℝ) : ∀ (k : ℕ) (v : ℝ), j0R u k v =
    ∑ i ∈ Finset.range k, (-1)^i*u^i/(i.factorial:ℝ)^2 + (-1)^k*u^k/(k.factorial:ℝ)^2*v
  | 0, v => by simp [j0R]
  | k+1, v => by
    rw [j0R,j0R_eq u k,Finset.sum_range_succ,Nat.factorial_succ]
    have : (k.factorial:ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
theorem j1R_eq (u : ℝ) : ∀ (k : ℕ) (v : ℝ), j1R u k v =
    ∑ i ∈ Finset.range k, (-1)^i*u^i/(i.factorial*(i+1).factorial:ℝ) +
      (-1)^k*u^k/(k.factorial*(k+1).factorial:ℝ)*v
  | 0, v => by simp [j1R]
  | k+1, v => by
    rw [j1R,j1R_eq u k,Finset.sum_range_succ,Nat.factorial_succ (k+1),Nat.factorial_succ k]
    have : (k.factorial:ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

theorem j0R_series (x : ℝ) : j0R (x*x/(4:ℕ)) 31 ((1:ℤ):ℝ) = j0s x := by
  rw [j0R_eq,j0s,Finset.sum_range_succ _ 31]
  push_cast
  rw [mul_one,← pow_two]
theorem j1R_series (x : ℝ) : x/(2:ℕ)*j1R (x*x/(4:ℕ)) 31 ((1:ℤ):ℝ) = j1s x := by
  rw [j1R_eq,j1s,Finset.sum_range_succ _ 31]
  push_cast
  rw [mul_one,← pow_two]

theorem has_scale {b : Ball} {x : ℝ} (h : b.Has x) (hx : 0 ≤ x) (hl : 12*Cert.one ≤ b.lo)
    (ht : Thin b) : (Cert.bessScale b).Has (√(π*x))⁻¹ := by
  have he : 0 ≤ b.e := by exact_mod_cast h.nonneg
  have h2 := ht hl
  have o : Cert.one = 281474976710656 := rfl
  rw [o] at hl
  unfold Cert.bessScale
  apply ((Cert.has_pi.mul h).sqrt (by positivity)).inv
  unfold Ball.lo at hl h2
  unfold Ball.hi at h2
  apply sqrt_lo_pos <;> unfold Ball.mul Ball.lo <;> try unfold Ball.hi
  all_goals
    unfold Cert.piB
    dsimp only
    rw [iabs_pos (by norm_num : (0:ℤ) ≤ 884279719003555),iabs_pos (by omega : 0 ≤ b.c),sh_int,sh_int]
    omega

theorem unscale {b : Ball} {x f v : ℝ} (h : b.Has x) (hx : 0 ≤ x) (hl : 12*Cert.one ≤ b.lo)
    (ht : Thin b) {A : Ball} (hA : A.Has v) (hf : |√(π*x)*f - v| ≤ 1/10^6) :
    ((A.widen Cert.bessErr).mul (Cert.bessScale b)).Has f := by
  have hp : 0 < x := h.pos (lt_of_lt_of_le (by norm_num [Cert.one]) hl)
  have hs : √(π*x) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h1 : (A.widen Cert.bessErr).Has (√(π*x)*f) := hA.widen (by
    refine (mul_le_mul_of_nonneg_right hf Cert.S_pos.le).trans ?_
    norm_num [Cert.bessErr])
  have := h1.mul (has_scale h hx hl ht)
  rwa [show √(π*x)*f*(√(π*x))⁻¹ = f by field_simp] at this

theorem twelve_le {b : Ball} {x : ℝ} (h : b.Has x) (hl : 12*Cert.one ≤ b.lo) : 12 ≤ x := by
  have h1 : ((12*Cert.one : ℤ):ℝ) ≤ b.lo := by exact_mod_cast hl
  push_cast [Cert.one_cast] at h1
  exact le_of_mul_le_mul_right (h1.trans h.lo_le) Cert.S_pos
theorem le_half {b : Ball} {x : ℝ} (h : b.Has x) (hl : 2*b.hi ≤ 25*Cert.one) : x ≤ 25/2 := by
  have h1 : ((2*b.hi : ℤ):ℝ) ≤ ((25*Cert.one : ℤ):ℝ) := by exact_mod_cast hl
  push_cast [Cert.one_cast] at h1
  have := h.le_hi
  exact le_of_mul_le_mul_right (by linarith) Cert.S_pos

theorem has_unit {x : ℝ} (h : |x| ≤ 1) : (⟨0,Cert.one⟩ : Ball).Has x := by
  unfold Ball.Has
  rw [Cert.one_cast,Int.cast_zero,sub_zero,abs_mul,abs_of_pos Cert.S_pos]
  exact mul_le_of_le_one_left Cert.S_pos.le h

theorem has_waveB {b : Ball} {x : ℝ} (h : b.Has x) (hx : 0 ≤ x) (ht : Thin b) :
    (Cert.waveB b).Has (wave x) := by
  unfold Cert.waveB
  split
  · rename_i hl
    have h1 := h.inv (lt_of_lt_of_le (by norm_num [Cert.one]) hl)
    have h2 := h1.mul h1
    have cs := Cert.has_cosSin h
    have hP := has_horner h2 [(1,1),(-9,128),(3675,32768),(-2401245,4194304)] (by simp)
    have hQ := h1.mul (has_horner h2 [(-1,8),(75,1024),(-59535,262144),(57972915,33554432)] (by simp))
    refine unscale h hx hl ht (((cs.1.add cs.2).mul hP).add ((cs.1.sub cs.2).mul hQ)) ?_
    convert wave_asymptotic (twelve_le h hl) using 3
    simp only [hornerR,hankP,hankQ]
    push_cast
    ring
  · split
    · rename_i hl
      have h1 := has_j0Loop ((h.mul h).divN (n := 4) (by norm_num)) 31 (Ball.has_ofInt 1)
      rw [j0R_series] at h1
      refine h1.widen ((mul_le_mul_of_nonneg_right (wave_series hx (le_half h hl)) Cert.S_pos.le).trans ?_)
      norm_num
    · exact has_unit (wave_bound x)

theorem has_J1B {b : Ball} {x : ℝ} (h : b.Has x) (hx : 0 ≤ x) (ht : Thin b) :
    (Cert.J1B b).Has (J1 x) := by
  unfold Cert.J1B
  split
  · rename_i hl
    have h1 := h.inv (lt_of_lt_of_le (by norm_num [Cert.one]) hl)
    have h2 := h1.mul h1
    have cs := Cert.has_cosSin h
    have hP := has_horner h2 [(1,1),(15,128),(-4725,32768),(2837835,4194304)] (by simp)
    have hQ := h1.mul (has_horner h2 [(3,8),(-105,1024),(72765,262144),(-66891825,33554432)] (by simp))
    refine unscale h hx hl ht (((cs.2.sub cs.1).mul hP).add ((cs.2.add cs.1).mul hQ)) ?_
    convert J1_asymptotic (twelve_le h hl) using 3
    simp only [hornerR,hankP1,hankQ1]
    push_cast
    ring
  · split
    · rename_i hl
      have h1 := (h.divN (n := 2) (by norm_num)).mul
        (has_j1Loop ((h.mul h).divN (n := 4) (by norm_num)) 31 (Ball.has_ofInt 1))
      rw [j1R_series] at h1
      refine h1.widen ((mul_le_mul_of_nonneg_right (J1_series hx (le_half h hl)) Cert.S_pos.le).trans ?_)
      norm_num
    · exact has_unit (J1_bound x)

/-- The two forms in which `oscB` uses `waveB`. -/
theorem has_waveB_freq {n : ℕ} (hn : 1 ≤ n) {d : ℤ} (hd : 0 ≤ d) :
    (Cert.waveB ((Cert.freqB n).mul ⟨d,0⟩)).Has (wave (freqN n*(d/Cert.S))) :=
  has_waveB ((has_freqB n).mul (Ball.has_exact d))
    (mul_nonneg (by unfold freqN; positivity) (div_nonneg (by exact_mod_cast hd) Cert.S_pos.le))
    (thin_freq hn hd)
theorem has_waveB_wave {p : ℕ} (hp : 1 ≤ p) {d : ℤ} (hd : 0 ≤ d) :
    (Cert.waveB ((Ball.rat p 20).mul ⟨d,0⟩)).Has (wave ((p/20 : ℝ)*(d/Cert.S))) := by
  have h := (Ball.has_rat (p:ℤ) (q := 20) (by norm_num)).mul (Ball.has_exact d)
  push_cast at h
  exact has_waveB h (mul_nonneg (by positivity) (div_nonneg (by exact_mod_cast hd) Cert.S_pos.le))
    (thin_wave hp hd)

theorem recast {a : Ball} {x y : ℝ} (h : a.Has x) (e : x = y) : a.Has y := e ▸ h

/-! ## Constants -/

theorem r3_val : Cert.r3 = ⟨487528960722122,1⟩ := by
  have e : Nat.sqrt (((Ball.ofInt 3).lo*Cert.one).toNat) = 487528960722122 :=
    (Nat.eq_sqrt'.mpr (by decide +kernel)).symm
  have e' : Nat.sqrt (((Ball.ofInt 3).hi*Cert.one).toNat) = 487528960722122 :=
    (Nat.eq_sqrt'.mpr (by decide +kernel)).symm
  unfold Cert.r3 Ball.sqrt
  rw [e,e']
  rfl
theorem ir3_val : Cert.ir3 = ⟨162509653574040,2⟩ := by
  unfold Cert.ir3; rw [r3_val]; rfl

theorem has_r3 : Cert.r3.Has √3 := by
  have := (Ball.has_ofInt 3).sqrt (by norm_num)
  exact_mod_cast this
theorem has_ir3 : Cert.ir3.Has (1/√3) := by
  have := has_r3.divN (n := 3) (by norm_num)
  rwa [show √3/((3:ℕ):ℝ) = 1/√3 by
    rw [div_eq_div_iff (by norm_num) (by positivity)]
    push_cast
    rw [one_mul,← pow_two,root_sq]] at this

/-! ## Quadrature nodes -/

theorem gT_eq : ∀ q : Fin 10, Cert.gTI.getD q.val 0 = gT q := by decide +kernel
theorem gW_eq : ∀ q : Fin 10, Cert.gWI.getD q.val 0 = gW q := by decide +kernel

theorem has_floor {a : ℤ} {x : ℝ} (h : x*Cert.S = (a:ℝ)/512) : (⟨a/512,1⟩ : Ball).Has x := by
  have := Cert.div_floor a (b := 512) (by norm_num)
  unfold Ball.Has
  rw [h,abs_le]
  push_cast at this ⊢
  constructor <;> linarith [this.1,this.2]

/-- The index of a node. -/
def ix (n : Fin 128) (q : Fin 10) : ℕ := 10*n.val+q.val

theorem has_nodeY (n : Fin 128) (q : Fin 10) : (Cert.nodeYB (ix n q)).Has (nodeY n q) := by
  unfold Cert.nodeYB ix
  rw [show (10*n.val+q.val)/10 = n.val by omega,show (10*n.val+q.val)%10 = q.val by omega,gT_eq]
  apply has_floor
  unfold nodeY nodeT
  push_cast [Cert.one_cast]
  ring
theorem has_nodeW (n : Fin 128) (q : Fin 10) : (Cert.nodeWB (ix n q)).Has (nodeW q/512) := by
  unfold Cert.nodeWB ix
  rw [show (10*n.val+q.val)%10 = q.val by omega,gW_eq]
  apply has_floor
  unfold nodeW
  ring

theorem nodeY_mem (n : Fin 128) (q : Fin 10) : nodeY n q ∈ Set.Icc (0:ℝ) (1/2) := by
  have h := abs_le.mp (nodeT_bound q)
  have hn : (n.val:ℝ) ≤ 127 := by exact_mod_cast (by omega : n.val ≤ 127)
  have h0 : (0:ℝ) ≤ n.val := by positivity
  unfold nodeY
  constructor
  · apply div_nonneg <;> linarith [h.1]
  · rw [div_le_iff₀ (by norm_num)]; linarith [h.2]

theorem has_chord {b : Ball} {y : ℝ} (h : b.Has y) (hy : y ∈ Set.Icc (0:ℝ) (1/2)) :
    (((Ball.ofInt 1).sub (b.mul b)).sqrt).Has (chord y) := by
  have := ((Ball.has_ofInt 1).sub (h.mul h)).sqrt (by push_cast; nlinarith [hy.1,hy.2])
  convert this using 1
  unfold chord
  push_cast
  rw [pow_two]
theorem has_width {b : Ball} {y : ℝ} (h : b.Has y) (hy : y ∈ Set.Icc (0:ℝ) (1/2)) :
    ((((Ball.ofInt 2).sub b).mul Cert.ir3).sub (((Ball.ofInt 1).sub (b.mul b)).sqrt)).Has
      (widthAt y) := by
  have := (((Ball.has_ofInt 2).sub h).mul has_ir3).sub (has_chord h hy)
  convert this using 1
  unfold widthAt edge
  push_cast; ring

/-! ## Row sums -/

/-- Enclosure of both components. -/
def PHas (p : Cert.Pair) (F : (Cell → ℝ) → ℝ) : Prop := p.r.Has (F rc) ∧ p.z.Has (F zc)

theorem has_zero : (⟨0,0⟩ : Ball).Has 0 := by simp [Ball.Has]

theorem has_rB (a b : Fin 16) : (Cert.rB (16*a.val+b.val)).Has (rc (a,b)) := by
  rw [← rT_eq]
  have := Ball.has_rat (Cert.rT.getD (16*a.val+b.val) 0) (q := 1000000000) (by norm_num)
  exact_mod_cast this
theorem has_zB (a b : Fin 16) : (Cert.zB (16*a.val+b.val)).Has (zc (a,b)) := by
  rw [← zT_eq]
  have := Ball.has_rat (Cert.zT.getD (16*a.val+b.val) 0 : ℕ) (q := 1000000000) (by norm_num)
  rwa [Int.cast_natCast,show ((1000000000:ℕ):ℝ) = 1000000000 by norm_num] at this

theorem has_rowGo (a : Fin 16) {g : ℕ → Ball} {G : ℕ → ℝ} (h : ∀ b ≤ 16, (g b).Has (G b)) :
    ∀ k : ℕ, (hk : k ≤ 16) → PHas (Cert.rowGo a.val g k)
      (fun w => ∑ b : Fin k, w (a,⟨b.val,by omega⟩)*(G (b.val+1)-G b.val))
  | 0, _ => by simp [PHas,Cert.rowGo,has_zero]
  | k+1, hk => by
    have ih := has_rowGo a h k (by omega)
    have s := (h (k+1) hk).sub (h k (by omega))
    unfold PHas at *
    simp only [Fin.sum_univ_castSucc]
    exact ⟨ih.1.add ((has_rB a ⟨k,by omega⟩).mul s),ih.2.add ((has_zB a ⟨k,by omega⟩).mul s)⟩

theorem has_rowB (m : ℕ) (hm : m < 306) (n : Fin 128) (q : Fin 10) :
    PHas (Cert.rowB m (ix n q)) (fun w => rowSum w m (panelBin n) (nodeY n q)) := by
  have hy := nodeY_mem n q
  have h0 := has_nodeY n q
  have hc := has_chord h0 hy
  have hw := has_width h0 hy
  have cut (b : ℕ) := hc.add ((hw.scale b).divN (n := 16) (by norm_num))
  have cut' (b : ℕ) : cutX b (nodeY n q) = chord (nodeY n q) +
      ((b:ℤ):ℝ)*widthAt (nodeY n q)/((16:ℕ):ℝ) := by unfold cutX; push_cast; ring
  simp only [← cut'] at cut
  have ha : ix n q/80 = (panelBin n).val := by unfold ix panelBin; dsimp only; omega
  unfold Cert.rowB
  dsimp only
  rw [ha]
  split
  · rename_i h
    subst h
    have := has_rowGo (panelBin n) (fun b _ => cut b) 16 le_rfl
    convert this using 1
    funext w
    unfold rowSum seg
    simp
  · rename_i h
    have hm1 : (1:ℤ) ≤ m := by omega
    have hf := (Cert.has_pi.scale m).mul has_ir3
    have ef : ((m:ℤ):ℝ)*π*(1/√3) = π*((m:ℤ):ℝ)/√3 := by ring
    rw [ef] at hf
    have hp : 0 < ((Cert.piB.scale m).mul Cert.ir3).lo := by
      rw [ir3_val]
      unfold Cert.piB Ball.scale Ball.mul Ball.lo
      dsimp only
      rw [iabs_pos (by omega : (0:ℤ) ≤ m),iabs_pos (by omega : (0:ℤ) ≤ m*884279719003555),
        iabs_pos (by norm_num : (0:ℤ) ≤ 162509653574040),sh_int,sh_int]
      omega
    have hi := hf.inv hp
    have hne := (hf.pos hp).ne'
    have ht (b : ℕ) (hb : b ≤ 16) := (Cert.has_cosSin (hf.mul (cut b))).2
    have key := has_rowGo (panelBin n) (g := fun b => ((Array.range 17).map fun b : ℕ =>
        (Cert.cosSin (((Cert.piB.scale m).mul Cert.ir3).mul
          ((((Ball.ofInt 1).sub ((Cert.nodeYB (ix n q)).mul (Cert.nodeYB (ix n q)))).sqrt).add
          (((((((Ball.ofInt 2).sub (Cert.nodeYB (ix n q))).mul Cert.ir3).sub
            (((Ball.ofInt 1).sub ((Cert.nodeYB (ix n q)).mul (Cert.nodeYB (ix n q)))).sqrt)).scale
              b).divN 16))))).sin).getD b ⟨0,0⟩)
      (G := fun b => Real.sin (π*((m:ℤ):ℝ)/√3*cutX b (nodeY n q))) (fun b hb => by
        have hb' : b < 17 := by omega
        simpa [Array.getD_eq_getD_getElem?,hb'] using ht b hb) 16 le_rfl
    have e (w : Cell → ℝ) : rowSum w m (panelBin n) (nodeY n q) =
        (∑ b : Fin 16, w (panelBin n,⟨b.val,by omega⟩)*
          (Real.sin (π*((m:ℤ):ℝ)/√3*cutX (b.val+1 : ℕ) (nodeY n q))-
            Real.sin (π*((m:ℤ):ℝ)/√3*cutX b.val (nodeY n q))))*(π*((m:ℤ):ℝ)/√3)⁻¹ := by
      unfold rowSum seg
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b _
      rw [ite_eq_right hne]
      ring
    exact ⟨recast (key.1.mul hi) (e rc).symm,recast (key.2.mul hi) (e zc).symm⟩

/-! ## The tables of partial sums -/

theorem parMap_eq {α β : Type} (f : α → β) (l : List α) : Cert.parMap f l = l.map f := by
  unfold Cert.parMap
  rw [List.map_map]
  rfl

theorem par_get {β : Type} (f : ℕ → β) {n i : ℕ} (h : i < n) (d : β) :
    ((Cert.parMap f (List.range n)).toArray).getD i d = f i := by
  rw [parMap_eq]
  simp [Array.getD_eq_getD_getElem?,h]
theorem ofFn_get {β : Type} {n : ℕ} (f : Fin n → β) {i : ℕ} (h : i < n) (d : β) :
    (Array.ofFn f).getD i d = f ⟨i,h⟩ := by
  simp [Array.getD_eq_getD_getElem?,h]

theorem row_get (nn : ℕ) {m N : ℕ} (hm : m < 306) (hN : N < nn) (d : Cert.Pair) :
    ((Cert.rowTable nn).getD m #[]).getD N d = Cert.rowB m N := by
  unfold Cert.rowTable; rw [par_get _ hm,ofFn_get _ hN]
theorem col_get (nn : ℕ) {i N : ℕ} (hi : i < 177) (hN : N < nn) (d : Ball) :
    ((Cert.colTable nn).getD i #[]).getD N d = Cert.colB i N := by
  unfold Cert.colTable; rw [par_get _ hi,ofFn_get _ hN]

theorem has_dotGo {A : Array Ball} {B : Array Cert.Pair} {f : ℕ → ℝ} {g : (Cell → ℝ) → ℕ → ℝ} :
    ∀ k : ℕ, (∀ N < k, (A.getD N ⟨0,0⟩).Has (f N) ∧
      PHas (B.getD N ⟨⟨0,0⟩,⟨0,0⟩⟩) (fun w => g w N)) →
      PHas (Cert.dotGo A B k) (fun w => ∑ N ∈ Finset.range k, f N*g w N)
  | 0, _ => by simp [PHas,Cert.dotGo,has_zero]
  | k+1, h => by
    have ih := has_dotGo k fun N hN => h N (by omega)
    obtain ⟨h1,h2⟩ := h k (by omega)
    unfold PHas at *
    simp only [Finset.sum_range_succ]
    exact ⟨ih.1.add (h1.mul h2.1),ih.2.add (h1.mul h2.2)⟩

/-- Sum over all nodes in the order of the tables. -/
theorem node_sum (F : ℕ → ℝ) (G : Fin 128 → Fin 10 → ℝ) (h : ∀ n q, F (ix n q) = G n q) :
    ∑ N ∈ Finset.range 1280, F N = ∑ n, ∑ q, G n q := by
  rw [Finset.sum_range,← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv (finProdFinEquiv (m := 128) (n := 10)) _ _ fun x => ?_).symm
  rw [← h]
  congr 1
  simp [ix,finProdFinEquiv]
  ring

/-- The panel and the node in the panel. -/
def nd (N : ℕ) : Fin 128 × Fin 10 := (⟨N/10%128,by omega⟩,⟨N%10,by omega⟩)
theorem nd_ix (n : Fin 128) (q : Fin 10) : nd (ix n q) = (n,q) := by
  unfold nd ix
  ext <;> dsimp only <;> omega
theorem ix_nd {N : ℕ} (h : N < 1280) : ix (nd N).1 (nd N).2 = N := by
  unfold nd ix; dsimp only; omega

theorem has_colB (i : ℕ) (n : Fin 128) (q : Fin 10) :
    (Cert.colB i (ix n q)).Has (Real.cos (π*(i:ℤ)*nodeY n q)*(nodeW q/512)) := by
  unfold Cert.colB
  exact recast ((Cert.has_cosSin ((Cert.has_pi.scale i).mul (has_nodeY n q))).1.mul (has_nodeW n q))
    (by rw [mul_comm ((i:ℤ):ℝ) π])

theorem has_part {i m : ℕ} (hi : i < 177) (hm : m < 306) (hc : 3*i*i+m*m ≤ 92928)
    (hp : (i+m)%2 = 0) (d : Cert.Pair) :
    PHas (((Cert.partTable 1280 (Cert.colTable 1280) (Cert.rowTable 1280)).getD i #[]).getD m d)
      (fun w => quadPart w i m) := by
  unfold Cert.partTable
  rw [par_get _ hi,ofFn_get _ hm]
  dsimp only
  rw [ite_eq_left ⟨hc,hp⟩]
  have := has_dotGo (A := (Cert.colTable 1280).getD i #[]) (B := (Cert.rowTable 1280).getD m #[])
    (f := fun N => Real.cos (π*(i:ℤ)*nodeY (nd N).1 (nd N).2)*(nodeW (nd N).2/512))
    (g := fun w N => rowSum w m (panelBin (nd N).1) (nodeY (nd N).1 (nd N).2)) 1280 (by
      intro N hN
      rw [col_get _ hi hN,row_get _ hm hN]
      have h1 := has_colB i (nd N).1 (nd N).2
      have h2 := has_rowB m hm (nd N).1 (nd N).2
      rw [ix_nd hN] at h1 h2
      exact ⟨h1,h2⟩)
  have e (w : Cell → ℝ) : (∑ N ∈ Finset.range 1280,
      Real.cos (π*(i:ℤ)*nodeY (nd N).1 (nd N).2)*(nodeW (nd N).2/512)*
        rowSum w m (panelBin (nd N).1) (nodeY (nd N).1 (nd N).2)) = quadPart w i m := by
    unfold quadPart
    apply node_sum
    intro n q
    rw [nd_ix]
    ring
  exact ⟨recast this.1 (e rc),recast this.2 (e zc)⟩

/-! ## Moments -/

theorem norm_next (k : Mode) : modeNorm (nextK k) = modeNorm k := by
  simp only [modeNorm,nextK,Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

theorem norm_cast (k : Mode) : ((modeNorm k : ℤ):ℝ) = (k 0:ℝ)^2-k 0*k 1+(k 1:ℝ)^2 := by
  unfold modeNorm; push_cast; rfl

theorem dual_freq (k : Mode) {n : ℕ} (h : modeNorm k = n) : ‖dual k‖ = freqN n := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by unfold freqN; positivity),dual_sq,← norm_cast,h,freqN,
    mul_pow,Real.sq_sqrt (by positivity)]
  push_cast; ring

theorem cutoff_dual {k : Mode} : modeNorm k ≤ 23232 ↔ ‖dual k‖ ≤ 176*π := by
  have hp := Real.pi_pos
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),dual_sq,← norm_cast]
  constructor
  · intro h
    have h' : ((modeNorm k:ℤ):ℝ) ≤ 23232 := by exact_mod_cast h
    nlinarith [sq_nonneg π]
  · intro h
    have h' : π^2*((modeNorm k:ℤ):ℝ) ≤ π^2*23232 := by nlinarith
    exact_mod_cast le_of_mul_le_mul_left h' (by positivity)

/-- Index bounds for one rotation. -/
theorem index_bound {k : Mode} (h : modeNorm k ≤ 23232) :
    (k 0).natAbs < 177 ∧ (2*k 1-k 0).natAbs < 306 ∧
      3*(k 0).natAbs*(k 0).natAbs+(2*k 1-k 0).natAbs*(2*k 1-k 0).natAbs ≤ 92928 ∧
      ((k 0).natAbs+(2*k 1-k 0).natAbs)%2 = 0 := by
  have e : 3*((k 0).natAbs:ℤ)*((k 0).natAbs:ℤ)+((2*k 1-k 0).natAbs:ℤ)*((2*k 1-k 0).natAbs:ℤ) ≤ 92928 := by
    rw [mul_assoc,Int.natAbs_mul_self',Int.natAbs_mul_self']
    unfold modeNorm at h
    nlinarith
  have e' : 3*(k 0).natAbs*(k 0).natAbs+(2*k 1-k 0).natAbs*(2*k 1-k 0).natAbs ≤ 92928 := by
    exact_mod_cast e
  refine ⟨?_,?_,e',by omega⟩
  · by_contra hc
    have : 177 ≤ (k 0).natAbs := by omega
    nlinarith
  · by_contra hc
    have h1 : 306 ≤ (2*k 1-k 0).natAbs := by omega
    have h2 := Nat.mul_le_mul h1 h1
    have h3 := Nat.zero_le (3*(k 0).natAbs*(k 0).natAbs)
    linarith

/-- What the moment part of the proof uses about the tables. -/
def PartOK (T : Array (Array Cert.Pair)) : Prop := ∀ i m : ℕ, i < 177 → m < 306 →
  3*i*i+m*m ≤ 92928 → (i+m)%2 = 0 → ∀ d, PHas ((T.getD i #[]).getD m d) (fun w => quadPart w i m)

theorem part_ok : PartOK (Cert.partTable 1280 (Cert.colTable 1280) (Cert.rowTable 1280)) :=
  fun _ _ hi hm hc hp d => has_part hi hm hc hp d

theorem part_at {T : Array (Array Cert.Pair)} (h : PartOK T) {k : Mode}
    (hk : modeNorm k ≤ 23232) (d : Cert.Pair) :
    PHas ((T.getD (Cert.absN (k 0)) #[]).getD (Cert.absN (2*k 1-k 0)) d)
      (fun w => quadPart w (k 0) (2*k 1-k 0)) := by
  obtain ⟨h1,h2,h3,h4⟩ := index_bound hk
  have := h _ _ h1 h2 h3 h4 d
  simp only [Int.natCast_natAbs,quadPart_abs] at this
  exact this

theorem has_momB {t : Cert.Tables} (h : PartOK t.part) {k : Mode} (hk : modeNorm k ≤ 23232) :
    PHas (Cert.momB t (k 0) (k 1)) (fun w => moment w k) := by
  have a := part_at h hk ⟨⟨0,Cert.one⟩,⟨0,Cert.one⟩⟩
  have b := part_at h ((norm_next k).trans_le hk) ⟨⟨0,Cert.one⟩,⟨0,Cert.one⟩⟩
  have c := part_at h (((norm_next _).trans (norm_next k)).trans_le hk) ⟨⟨0,Cert.one⟩,⟨0,Cert.one⟩⟩
  have e1 : nextK k 0 = -k 1 := rfl
  have e2 : nextK k 1 = k 0-k 1 := rfl
  have e3 : nextK (nextK k) 0 = k 1-k 0 := by simp [nextK]
  have e4 : nextK (nextK k) 1 = -k 0 := by simp [nextK]; ring
  have hq (w : Cell → ℝ) : (quadPart w (k 0) (2*k 1-k 0)+quadPart w (nextK k 0) (2*nextK k 1-nextK k 0)+
      quadPart w (nextK (nextK k) 0) (2*nextK (nextK k) 1-nextK (nextK k) 0))*((2:ℤ)*(1/√3)) =
      quadMoment w k := by
    unfold quadMoment area
    rw [show (4:ℝ)/(2*√3) = 2*(1/√3) by ring]
    push_cast; ring
  have wid {w : Cell → ℝ} (hw : ∀ c, |w c| ≤ 1) : |moment w k - quadMoment w k| * Cert.S ≤ (28148:ℤ) := by
    refine (mul_le_mul_of_nonneg_right (moment_quad w hw k (cutoff_dual.mp hk)) Cert.S_pos.le).trans ?_
    norm_num
  have ra := recast (((a.1.add b.1).add c.1).mul (has_ir3.scale 2)) (hq rc)
  have rz := recast (((a.2.add b.2).add c.2).mul (has_ir3.scale 2)) (hq zc)
  rw [e1,e2,e3,e4] at ra rz
  unfold Cert.momB
  exact ⟨ra.widen (wid rc_abs),rz.widen (wid zc_abs)⟩

/-! ## Multipliers -/

theorem has_cosAt (n : ℕ) : (Cert.cosAtN Cert.cosT n).Has (Real.cos (π*n/72)) := by
  have h : n%144 < 144 := Nat.mod_lt _ (by norm_num)
  unfold Cert.cosAtN Cert.cosT
  rw [ofFn_get _ h]
  have := (Cert.has_cosSin ((Cert.has_pi.scale (n%144 : ℕ)).divN (n := 72) (by norm_num))).1
  refine recast this ?_
  have e : (n:ℝ) = (n%144 : ℕ)+144*(n/144 : ℕ) := by exact_mod_cast (Nat.mod_add_div n 144).symm
  have e' : π*n/72 = (n%144 : ℕ)*π/72+(n/144 : ℕ)*(2*π) := by
    rw [e]; ring
  rw [e',Real.cos_add_nat_mul_two_pi,Int.cast_natCast,Nat.cast_ofNat]

/-- Reduction of the angle πs(i mod p)/(p/2). -/
theorem cos_residue (s : ℕ) (i : ℤ) {p : ℕ} (hp : 0 < p) :
    Real.cos (2*π*(s*((i%p).toNat:ℝ))/p) = Real.cos (2*π*(s*i)/p) := by
  have hp' : (0:ℤ) < p := by exact_mod_cast hp
  have hr : (p:ℝ) ≠ 0 := by positivity
  have e : (((i%p).toNat:ℕ):ℤ) = i%p := Int.toNat_of_nonneg (Int.emod_nonneg _ hp'.ne')
  have e1 : (((i%p).toNat:ℕ):ℝ) = i-p*(i/p : ℤ) := by
    have : (((i%p).toNat:ℕ):ℤ) = i-p*(i/p) := by rw [e,Int.emod_def]
    exact_mod_cast this
  rw [e1,show 2*π*(s*((i:ℝ)-p*(i/p : ℤ)))/p = 2*π*(s*i)/p-((s*(i/p) : ℤ):ℝ)*(2*π) by
    push_cast; field_simp,Real.cos_sub_int_mul_two_pi]

theorem has_pair (s : Shift) (k : Mode) :
    ((Cert.cosAtN Cert.cosT (3*s.i*(k 0%48).toNat)).mul
      (Cert.cosAtN Cert.cosT (s.j*((2*k 1-k 0)%144).toNat))).Has (cosinePair s k) := by
  refine recast ((has_cosAt (3*s.i*(k 0%48).toNat)).mul (has_cosAt (s.j*((2*k 1-k 0)%144).toNat))) ?_
  unfold cosinePair
  have h1 := cos_residue s.i (k 0) (p := 48) (by norm_num)
  have h2 := cos_residue s.j (2*k 1-k 0) (p := 144) (by norm_num)
  generalize (k 0%48).toNat = m at h1 ⊢
  generalize ((2*k 1-k 0)%144).toNat = m' at h2 ⊢
  rw [show π*((3*s.i*m : ℕ):ℝ)/72 = 2*π*(s.i*(m:ℝ))/(48:ℕ) by push_cast; ring,h1,
    show π*((s.j*m' : ℕ):ℝ)/72 = 2*π*(s.j*(m':ℝ))/(144:ℕ) by push_cast; ring,h2]
  congr 2 <;> push_cast <;> ring

/-- The weighted cosine sum at one rotation. -/
def lamR (w : Shift → ℕ) (k : Mode) : ℝ :=
  (∑ i, ((w (shifts i) : ℤ):ℝ)*cosinePair (shifts i) k)/(1000000000:ℕ)

/-- Enclosure of the four components. -/
def FHas (p : Cert.Four) (F : (Shift → ℕ) → ℝ) : Prop :=
  p.a.Has (F Shift.alpha) ∧ p.b.Has (F Shift.beta) ∧ p.x.Has (F Shift.excess) ∧ p.c.Has (F Shift.core)

attribute [local irreducible] shifts Cert.shiftT

/-- One step of the fold in `lamB`. -/
def lamStep (C : Array Ball) (u v : ℕ) (t : Cert.Four) (s : ℕ×ℕ×ℕ×ℕ×ℕ×ℕ) : Cert.Four :=
  let k := (Cert.cosAtN C (3*s.1*u)).mul (Cert.cosAtN C (s.2.1*v))
  ⟨t.a.add (k.scale s.2.2.1),t.b.add (k.scale s.2.2.2.1),t.x.add (k.scale s.2.2.2.2.1),
    t.c.add (k.scale s.2.2.2.2.2)⟩

theorem lamB_eq (C : Array Ball) (u v : ℕ) : Cert.lamB C u v =
    ⟨(Cert.shiftT.foldl (lamStep C u v) Cert.Four.zero).a.divN 1000000000,
      (Cert.shiftT.foldl (lamStep C u v) Cert.Four.zero).b.divN 1000000000,
      (Cert.shiftT.foldl (lamStep C u v) Cert.Four.zero).x.divN 1000000000,
      (Cert.shiftT.foldl (lamStep C u v) Cert.Four.zero).c.divN 1000000000⟩ := rfl

theorem billion : 0 < 1000000000 := by norm_num

theorem has_lamB (k : Mode) :
    FHas (Cert.lamB Cert.cosT (k 0%48).toNat ((2*k 1-k 0)%144).toNat) (fun w => lamR w k) := by
  rw [lamB_eq]
  have hs (i : Fin 325) := has_pair (shifts i) k
  generalize (k 0%48).toNat = u at hs ⊢
  generalize ((2*k 1-k 0)%144).toNat = v at hs ⊢
  have ha := foldl_shift_sum (lamStep Cert.cosT u v) Cert.Four.zero (fun c x => c.a.Has x)
    (fun i => ((shifts i).alpha:ℤ)*cosinePair (shifts i) k) has_zero
    fun c x i hc => Ball.Has.add hc ((hs i).scale (shifts i).alpha)
  have hb := foldl_shift_sum (lamStep Cert.cosT u v) Cert.Four.zero (fun c x => c.b.Has x)
    (fun i => ((shifts i).beta:ℤ)*cosinePair (shifts i) k) has_zero
    fun c x i hc => Ball.Has.add hc ((hs i).scale (shifts i).beta)
  have hx := foldl_shift_sum (lamStep Cert.cosT u v) Cert.Four.zero (fun c x => c.x.Has x)
    (fun i => ((shifts i).excess:ℤ)*cosinePair (shifts i) k) has_zero
    fun c x i hc => Ball.Has.add hc ((hs i).scale (shifts i).excess)
  have hc := foldl_shift_sum (lamStep Cert.cosT u v) Cert.Four.zero (fun c x => c.c.Has x)
    (fun i => ((shifts i).core:ℤ)*cosinePair (shifts i) k) has_zero
    fun c x i hc => Ball.Has.add hc ((hs i).scale (shifts i).core)
  exact ⟨ha.divN billion,hb.divN billion,hx.divN billion,hc.divN billion⟩

theorem lam_get (k : Mode) (d : Cert.Four) :
    ((Cert.lamTable Cert.cosT).getD (k 0%48).toNat #[]).getD ((2*k 1-k 0)%144).toNat d =
      Cert.lamB Cert.cosT (k 0%48).toNat ((2*k 1-k 0)%144).toNat := by
  unfold Cert.lamTable
  rw [par_get _ (by omega),ofFn_get _ (by omega)]

theorem sin_pos_ball : 0 < (Cert.cosSin (Cert.piB.divN 76)).sin.lo := by decide +kernel

theorem has_taper (i : ℤ) (h : i.natAbs < 354) (d : Ball) :
    (Cert.taperT.getD (Cert.absN i) d).Has (taperCoef i) := by
  unfold Cert.taperT
  rw [show Cert.absN i = i.natAbs from rfl,ofFn_get _ h]
  have e : ((|i| : ℤ):ℝ) = (i.natAbs:ℝ) := by rw [Int.abs_eq_natAbs,Int.cast_natCast]
  unfold Cert.taperB taperCoef
  dsimp only
  by_cases hi : i.natAbs < 76
  · have hi' : |i| < 76 := by rw [Int.abs_eq_natAbs]; exact_mod_cast hi
    rw [ite_eq_left hi,ite_eq_left hi',e]
    have ha := Cert.has_cosSin (Cert.has_pi.divN (n := 76) (by norm_num))
    have ht := Cert.has_cosSin ((Cert.has_pi.scale i.natAbs).divN (n := 76) (by norm_num))
    refine recast (((ht.1.scale (76-i.natAbs : ℕ)).add ((ht.2.mul ha.1).mul
      (ha.2.inv sin_pos_ball))).divN (n := 76) (by norm_num)) ?_
    generalize i.natAbs = m at *
    have e1 : ((m:ℤ):ℝ)*π/(76:ℕ) = π/76*(m:ℝ) := by push_cast; ring
    rw [e1]
    push_cast [Nat.cast_sub hi.le]
    rw [div_eq_mul_inv (Real.sin _*_)]
  · have hi' : ¬ |i| < 76 := by rw [Int.abs_eq_natAbs]; exact_mod_cast hi
    rw [ite_eq_right hi,ite_eq_right hi']
    exact has_zero

theorem mult_eq (w : Shift → ℕ) (k : Mode) : (average w).mult k =
    (lamR w k+lamR w (nextK k)+lamR w (nextK (nextK k)))*
      ((taperCoef (k 0)*taperCoef (k 1)+taperCoef (k 0)*taperCoef (k 0-k 1)+
        taperCoef (k 1)*taperCoef (k 0-k 1))/(9:ℕ)) := by
  rw [multiplier_formula]
  unfold lamR
  rw [← add_div,← add_div,← Finset.sum_add_distrib,← Finset.sum_add_distrib,Finset.sum_div,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [shift_formula]
  unfold smoothing
  push_cast
  ring

/-- What the multiplier part uses about the tables. -/
theorem has_multB {t : Cert.Tables} (hl : t.lam = Cert.lamTable Cert.cosT) (ht : t.tap = Cert.taperT)
    {k : Mode} (hk : modeNorm k ≤ 23232) :
    FHas (Cert.multB t (k 0) (k 1)) (fun w => (average w).mult k) := by
  have i1 := (index_bound hk).1
  have i2 := (index_bound ((norm_next k).trans_le hk)).1
  have i3 := (index_bound (((norm_next _).trans (norm_next k)).trans_le hk)).1
  have e1 : nextK k 0 = -k 1 := rfl
  have e2 : nextK k 1 = k 0-k 1 := rfl
  have e3 : nextK (nextK k) 0 = k 1-k 0 := by simp [nextK]
  have e4 : nextK (nextK k) 1 = -k 0 := by simp [nextK]; ring
  have p := has_taper (k 0) (by omega) ⟨0,0⟩
  have q := has_taper (k 1) (by omega) ⟨0,0⟩
  have r := has_taper (k 0-k 1) (by omega) ⟨0,0⟩
  have s := (((p.mul q).add (p.mul r)).add (q.mul r)).divN (n := 9) (by norm_num)
  have a := has_lamB k
  have b := has_lamB (nextK k)
  have c := has_lamB (nextK (nextK k))
  rw [← lam_get _ Cert.Four.zero] at a b c
  rw [e1,e2] at b
  rw [e3,e4] at c
  unfold Cert.multB
  dsimp only
  rw [hl,ht]
  simp only [FHas,mult_eq]
  exact ⟨((a.1.add b.1).add c.1).mul s,((a.2.1.add b.2.1).add c.2.1).mul s,
    ((a.2.2.1.add b.2.2.1).add c.2.2.1).mul s,((a.2.2.2.add b.2.2.2).add c.2.2.2).mul s⟩

/-! ## One coefficient -/

theorem has_realCoeffB {M : Cert.Four} {k : Mode} (hM : FHas M (fun w => (average w).mult k))
    {c u n d v z : Ball} {c' u' n' d' v' : ℝ} (hc : c.Has c') (hu : u.Has u') (hn : n.Has n')
    (hd : d.Has d') (hv : v.Has v') (h : Cert.realCoeffB M c u n d v = some z) :
    z.Has (realCoeff k c' u' n' d' v') := by
  obtain ⟨ha,hb,hx,hc'⟩ := hM
  unfold Cert.realCoeffB at h
  dsimp only at h
  have he := ((Ball.has_ofInt 1).sub ha).add (hb.scale 2)
  have hs := ((hc.add hu).add ((hx.mul hn).add (hc'.mul hd))).add (hb.mul hv)
  split at h
  · rename_i hl
    have := (((hs.mul hs).mul (he.inv hl)).sub (hu.mul hu)).sub ((hu.mul hc).scale 2)
    rw [← Option.some.inj h]
    refine recast this ?_
    unfold realCoeff ell P Q excessOp coreOp
    push_cast
    ring
  · exact absurd h (by simp)

/-! ## The transforms of the disks -/

theorem flat_range {β : Type} (F : ℕ → β) (B : ℕ) : ∀ A : ℕ,
    ((List.range A).map (fun b => (List.range B).map fun a => F (B*b+a))).flatten =
      (List.range (A*B)).map F
  | 0 => by simp
  | A+1 => by
    rw [List.range_succ,List.map_append,List.flatten_append,flat_range F B A,Nat.succ_mul,
      List.range_add,List.map_append]
    simp [Function.comp_def,mul_comm]

/-- The entry of the table of transforms, as in `tables`. -/
def discEntry (n : ℕ) : Cert.Pair :=
  if n = 0 ∨ Cert.cutoff < n then (⟨⟨0, 0⟩, ⟨0, 0⟩⟩ : Cert.Pair) else
  let f := Cert.freqB n
  let i := (Cert.r3.mul f).inv
  ⟨((Cert.piB.mul (Cert.J1B f)).mul i).neg, ((Cert.piB.mul (Cert.J1B (f.divN 12))).mul i).divN 12⟩

theorem tables_eq (nn : ℕ) : Cert.tables nn =
    ⟨Cert.partTable nn (Cert.colTable nn) (Cert.rowTable nn),Cert.lamTable Cert.cosT,Cert.taperT,
      ((Cert.parMap (fun b => (List.range 256).map fun a => discEntry (256*b+a))
        (List.range 91)).flatten.toArray).map (·.r),
      ((Cert.parMap (fun b => (List.range 256).map fun a => discEntry (256*b+a))
        (List.range 91)).flatten.toArray).map (·.z)⟩ := rfl

theorem disc_table : Cert.parMap (fun b => (List.range 256).map fun a => discEntry (256*b+a))
    (List.range 91) = (List.range 91).map fun b => (List.range 256).map fun a => discEntry (256*b+a) :=
  parMap_eq _ _

theorem hk_get (nn : ℕ) {n : ℕ} (hn : n ≤ 23232) (d : Ball) :
    (Cert.tables nn).hk.getD n d = (discEntry n).r := by
  rw [tables_eq]
  dsimp only
  rw [disc_table,flat_range]
  have h : n < 91*256 := by omega
  rw [Array.getD_eq_getD_getElem?,Array.getElem?_map,List.getElem?_toArray,List.getElem?_map,
    List.getElem?_range h]
  rfl
theorem dk_get (nn : ℕ) {n : ℕ} (hn : n ≤ 23232) (d : Ball) :
    (Cert.tables nn).dk.getD n d = (discEntry n).z := by
  rw [tables_eq]
  dsimp only
  rw [disc_table,flat_range]
  have h : n < 91*256 := by omega
  rw [Array.getD_eq_getD_getElem?,Array.getElem?_map,List.getElem?_toArray,List.getElem?_map,
    List.getElem?_range h]
  rfl

theorem has_disc {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 23232) :
    (discEntry n).r.Has (-π*J1 (freqN n)/(√3*freqN n)) ∧
      (discEntry n).z.Has (π*J1 (freqN n/12)/(12*√3*freqN n)) := by
  have hf := has_freqB n
  have hp : 0 < freqN n := by
    unfold freqN; have : (0:ℝ) < n := by exact_mod_cast h1
    positivity
  obtain ⟨t0,t1,t2⟩ := freq_thin h1
  obtain ⟨s1,s2⟩ := thin_freq12 h1
  have hl : 0 < (Cert.r3.mul (Cert.freqB n)).lo := by
    rw [r3_val]
    unfold Ball.mul Ball.lo
    dsimp only
    rw [iabs_pos (by norm_num : (0:ℤ) ≤ 487528960722122),
      iabs_pos (by omega : 0 ≤ (Cert.freqB n).c),sh_int,sh_int]
    omega
  have hi := (has_r3.mul hf).inv hl
  unfold discEntry Cert.cutoff
  rw [ite_eq_right (by omega)]
  constructor
  · refine recast ((Cert.has_pi.mul (has_J1B hf hp.le s2)).mul hi).neg ?_
    rw [div_eq_mul_inv]; ring
  · refine recast (((Cert.has_pi.mul (has_J1B (hf.divN (n := 12) (by norm_num)) (by positivity) s1)).mul
      hi).divN (n := 12) (by norm_num)) ?_
    push_cast
    field_simp

/-! ## One mode -/

theorem tables_part (nn : ℕ) : (Cert.tables nn).part =
    Cert.partTable nn (Cert.colTable nn) (Cert.rowTable nn) := by rw [tables_eq]
theorem tables_lam (nn : ℕ) : (Cert.tables nn).lam = Cert.lamTable Cert.cosT := by rw [tables_eq]
theorem tables_tap (nn : ℕ) : (Cert.tables nn).tap = Cert.taperT := by rw [tables_eq]

theorem has_mom {k : Mode} (hk : modeNorm k ≤ 23232) :
    PHas (Cert.momB (Cert.tables 1280) (k 0) (k 1)) (fun w => moment w k) :=
  has_momB (by rw [tables_part]; exact part_ok) hk

theorem has_modeB {k : Mode} {n : ℕ} (hn : modeNorm k = n) (h1 : 1 ≤ n) (h2 : n ≤ 23232)
    {c e : Ball} (h : Cert.modeB (Cert.tables 1280) (k 0) (k 1) n = some (c,e)) :
    c.Has (nonconstant k) ∧ e.Has (moment rc k^2) := by
  have hk : modeNorm k ≤ 23232 := by rw [hn]; exact_mod_cast h2
  obtain ⟨mr,mz⟩ := has_mom hk
  obtain ⟨dr,dz⟩ := has_disc h1 h2
  have hM := has_multB (tables_lam 1280) (tables_tap 1280) hk
  unfold Cert.modeB at h
  dsimp only at h
  rw [hk_get _ h2,dk_get _ h2] at h
  have hU := dr.add mz
  have hV := hU.sub (dr.divN (n := 12) (by norm_num))
  split at h
  · rename_i z hz
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    refine ⟨recast (has_realCoeffB hM mr hU dr dz hV hz) ?_,recast (mr.mul mr) (pow_two _).symm⟩
    unfold nonconstant
    rw [dual_freq k hn]
    push_cast
    rfl
  · exact absurd h (by simp)

/-! ## Constants -/

theorem has_iarea : Cert.iareaB.Has (1/area) := by
  refine recast (has_ir3.divN (n := 2) (by norm_num)) ?_
  unfold area; push_cast; field_simp
theorem has_mu : Cert.muB.Has mu := by
  refine recast (((Ball.has_ofInt 1).sub (Cert.has_pi.mul has_iarea)).scale 16) ?_
  unfold mu q; push_cast; ring
theorem has_b : Cert.bB.Has b := by
  refine recast (Ball.has_rat 1190401447 (q := 1000000000) (by norm_num)) ?_
  unfold b; push_cast; rfl

/-- The contribution of one node to the integral of rc². -/
def sqNode (n : Fin 128) (q : Fin 10) : ℝ :=
  nodeW q/512*(widthAt (nodeY n q)/16*∑ b : Fin 16, rc (panelBin n,b)*rc (panelBin n,b))

theorem has_cells (a : Fin 16) : ((List.range 16).foldl (fun (t : Ball) b =>
    t.add ((Cert.rB (16*a.val+b)).mul (Cert.rB (16*a.val+b)))) ⟨0,0⟩).Has
      (∑ b : Fin 16, rc (a,b)*rc (a,b)) := by
  have key : ∀ k : ℕ, (hk : k ≤ 16) → ((List.range k).foldl (fun (t : Ball) b =>
      t.add ((Cert.rB (16*a.val+b)).mul (Cert.rB (16*a.val+b)))) ⟨0,0⟩).Has
        (∑ b : Fin k, rc (a,⟨b.val,by omega⟩)*rc (a,⟨b.val,by omega⟩)) := by
    intro k
    induction k with
    | zero => intro _; simpa using has_zero
    | succ k ih =>
      intro hk
      rw [List.range_succ,List.foldl_append,Fin.sum_univ_castSucc]
      have h := has_rB a ⟨k,by omega⟩
      exact (ih (by omega)).add (h.mul h)
  exact key 16 le_rfl

theorem has_squareGo : ∀ k : ℕ, k ≤ 1280 → (Cert.squareGo k).Has
    (∑ N ∈ Finset.range k, sqNode (nd N).1 (nd N).2)
  | 0, _ => by simpa [Cert.squareGo] using has_zero
  | N+1, hN => by
    have ih := has_squareGo N (by omega)
    have h0 := has_nodeY (nd N).1 (nd N).2
    have hw := has_nodeW (nd N).1 (nd N).2
    have hr := has_width h0 (nodeY_mem _ _)
    have hc := has_cells (panelBin (nd N).1)
    have ha : (panelBin (nd N).1).val = N/80 := by unfold panelBin nd; dsimp only; omega
    rw [ix_nd (by omega : N < 1280)] at h0 hw hr
    rw [ha] at hc
    rw [Finset.sum_range_succ]
    exact ih.add (hw.mul ((hr.divN (n := 16) (by norm_num)).mul hc))

theorem square_quad : quadMoment (fun c => rc c*rc c) 0 =
    (∑ N ∈ Finset.range 1280, sqNode (nd N).1 (nd N).2)*((6:ℤ)*(1/√3)) := by
  rw [node_sum (fun N => sqNode (nd N).1 (nd N).2) sqNode fun n q => by rw [nd_ix]]
  have e0 : nextK 0 = 0 := by funext i; fin_cases i <;> simp [nextK]
  have e : quadPart (fun c => rc c*rc c) 0 0 = ∑ n, ∑ q, sqNode n q := by
    unfold quadPart sqNode rowSum seg
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun q _ => ?_
    simp only [Int.cast_zero,mul_zero,zero_mul,zero_div,Real.cos_zero,one_mul,ite_true,Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold cutX
    push_cast
    ring
  unfold quadMoment area
  rw [e0,e0]
  simp only [Pi.zero_apply,mul_zero,sub_zero]
  rw [e]
  push_cast
  field_simp
  ring

theorem has_square : (((Cert.squareGo 1280).mul (Cert.ir3.scale 6)).widen 28148).Has
    (moment (fun c => rc c*rc c) 0) := by
  have h := recast ((has_squareGo 1280 le_rfl).mul (has_ir3.scale 6)) square_quad.symm
  refine h.widen ((mul_le_mul_of_nonneg_right (moment_quad _ (fun c => ?_) 0 ?_) Cert.S_pos.le).trans ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (rc_abs c)).trans (rc_abs c)
  · exact cutoff_dual.mp (by simp [modeNorm])
  · norm_num

theorem has_constants {a : Cert.Acc} {E : ℝ} (hE : a.energy.Has E) {k t : Ball}
    (h : Cert.constants 1280 (Cert.tables 1280) a = some (k,t)) :
    k.Has constantMode ∧ t.Has (moment (fun c => rc c*rc c) 0-moment rc 0*moment rc 0-E) := by
  have hk : modeNorm (0:Mode) ≤ 23232 := by simp [modeNorm]
  obtain ⟨mr,mz⟩ := has_mom hk
  have hM := has_multB (tables_lam 1280) (tables_tap 1280) hk
  simp only [Pi.zero_apply] at mr mz hM
  unfold Cert.constants at h
  dsimp only at h
  have hc := recast ((mr.scale 16).sub has_b) (y := 16*moment rc 0-b) (by push_cast; rfl)
  have hu := recast ((has_mu.sub (Ball.has_ofInt 2)).add (mz.scale 16)) (y := mu-2+16*moment zc 0)
    (by push_cast; rfl)
  have hn := recast (has_mu.sub (Ball.has_ofInt 1)) (y := mu-1) (by push_cast; rfl)
  have hd := recast (((Cert.has_pi.mul has_iarea).scale 16).divN (n := 144) (by norm_num))
    (y := 16*π/(144*area)) (by push_cast; field_simp)
  have hv := recast ((hu.add (Ball.has_ofInt 1)).sub (hn.divN (n := 12) (by norm_num)))
    (y := mu-2+16*moment zc 0+1-(mu-1)/12) (by push_cast; rfl)
  split at h
  · rename_i z hz
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨has_realCoeffB hM hc hu hn hd hv hz,(has_square.sub (mr.mul mr)).sub hE⟩
  · exact absurd h (by simp)

/-! ## Accumulation -/

def Inside (k : Mode) : Prop := 0 < modeNorm k ∧ modeNorm k ≤ 23232
instance (k : Mode) : Decidable (Inside k) := by unfold Inside; infer_instance

/-- The part of mode k in the coefficient at n and in the energy. -/
def coefPart (n : ℕ) (k : Mode) : ℝ := if Inside k ∧ modeNorm k = n then nonconstant k else 0
def energyPart (k : Mode) : ℝ := if Inside k then moment rc k^2 else 0

def AHas (A : Cert.Acc) (cf : ℕ → ℝ) (E : ℝ) : Prop :=
  A.coef.size = 23233 ∧ (∀ n ≤ 23232, (A.coef.getD n ⟨0,0⟩).Has (cf n)) ∧ A.energy.Has E

theorem step_has {A : Cert.Acc} {k : Mode} {n : ℕ} (hn : modeNorm k = n) (h1 : 1 ≤ n) (h2 : n ≤ 23232)
    (h : (Cert.Acc.step A (n,Cert.modeB (Cert.tables 1280) (k 0) (k 1) n)).ok = true) :
    A.ok = true ∧ ∀ {cf : ℕ → ℝ} {E : ℝ}, AHas A cf E →
      AHas (Cert.Acc.step A (n,Cert.modeB (Cert.tables 1280) (k 0) (k 1) n))
        (fun m => cf m+coefPart m k) (E+energyPart k) := by
  have hi : Inside k := by unfold Inside; rw [hn]; constructor <;> exact_mod_cast (by omega)
  unfold Cert.Acc.step at h ⊢
  dsimp only at h ⊢
  cases hm : Cert.modeB (Cert.tables 1280) (k 0) (k 1) n with
  | none => rw [hm] at h; exact absurd h (by simp)
  | some p =>
    obtain ⟨c,e⟩ := p
    rw [hm] at h
    obtain ⟨hc,he⟩ := has_modeB hn h1 h2 hm
    refine ⟨h,fun {cf E} hA => ⟨?_,?_,?_⟩⟩
    · simpa using hA.1
    · intro m hm'
      have ha := hA.2.1 m hm'
      have hs : m < A.coef.size := by rw [hA.1]; omega
      rw [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem hs] at ha
      rw [Array.getD_eq_getD_getElem?,Array.getElem?_modify,Array.getElem?_eq_getElem hs]
      unfold coefPart
      dsimp only
      by_cases hnm : n = m
      · subst hnm
        rw [ite_eq_left rfl,ite_eq_left ⟨hi,hn⟩]
        exact ha.add hc
      · have : ¬ modeNorm k = m := by rw [hn]; exact_mod_cast hnm
        rw [ite_eq_right hnm,ite_eq_right (fun h => this h.2),add_zero]
        exact ha
    · unfold energyPart
      rw [ite_eq_left hi]
      exact hA.2.2.add he

/-- The mode with table indices a, b. -/
def modeAt (a b : ℕ) : Mode := ![(a:ℤ)-176,(b:ℤ)-176]

theorem row_has (a : ℕ) (A : Cert.Acc) : ∀ m : ℕ,
    (((List.range m).filterMap fun b : ℕ =>
      let j : ℤ := (b:ℤ)-176
      let n := (((a:ℤ)-176)*((a:ℤ)-176)-((a:ℤ)-176)*j+j*j).toNat
      if 0 < n ∧ n ≤ Cert.cutoff then some (n,Cert.modeB (Cert.tables 1280) ((a:ℤ)-176) j n)
        else none).foldl Cert.Acc.step A).ok = true →
    A.ok = true ∧ ∀ {cf : ℕ → ℝ} {E : ℝ}, AHas A cf E →
      AHas (((List.range m).filterMap fun b : ℕ =>
        let j : ℤ := (b:ℤ)-176
        let n := (((a:ℤ)-176)*((a:ℤ)-176)-((a:ℤ)-176)*j+j*j).toNat
        if 0 < n ∧ n ≤ Cert.cutoff then some (n,Cert.modeB (Cert.tables 1280) ((a:ℤ)-176) j n)
          else none).foldl Cert.Acc.step A)
        (fun n => cf n+∑ b ∈ Finset.range m, coefPart n (modeAt a b))
        (E+∑ b ∈ Finset.range m, energyPart (modeAt a b))
  | 0 => fun h => ⟨h,fun hA => by simpa using hA⟩
  | m+1 => by
    intro h
    rw [List.range_succ,List.filterMap_append,List.foldl_append] at h ⊢
    simp only [Finset.sum_range_succ,← add_assoc]
    have ih := row_has a A m
    revert h ih
    generalize ((List.range m).filterMap _).foldl Cert.Acc.step A = X
    intro h ih
    have en : (((a:ℤ)-176)*((a:ℤ)-176)-((a:ℤ)-176)*((m:ℤ)-176)+((m:ℤ)-176)*((m:ℤ)-176)) =
        modeNorm (modeAt a m) := by
      simp only [modeNorm,modeAt,Matrix.cons_val_zero,Matrix.cons_val_one]; ring
    have e0 : (a:ℤ)-176 = modeAt a m 0 := rfl
    have e1 : (m:ℤ)-176 = modeAt a m 1 := rfl
    simp only [List.filterMap_cons,List.filterMap_nil] at h ⊢
    rw [en] at h ⊢
    by_cases hc : 0 < (modeNorm (modeAt a m)).toNat ∧ (modeNorm (modeAt a m)).toNat ≤ Cert.cutoff
    · rw [ite_eq_left hc] at h ⊢
      have hc2 : (modeNorm (modeAt a m)).toNat ≤ 23232 := hc.2
      have hz : modeNorm (modeAt a m) = ((modeNorm (modeAt a m)).toNat : ℕ) := by omega
      simp only [List.foldl_cons,List.foldl_nil] at h ⊢
      rw [e0,e1] at h ⊢
      obtain ⟨g1,g2⟩ := step_has hz hc.1 hc2 h
      obtain ⟨i1,i2⟩ := ih g1
      exact ⟨i1,fun hA => g2 (i2 hA)⟩
    · rw [ite_eq_right hc] at h ⊢
      simp only [List.foldl_nil] at h ⊢
      obtain ⟨i1,i2⟩ := ih h
      have hn : ¬ Inside (modeAt a m) := by
        unfold Inside; unfold Cert.cutoff at hc; omega
      refine ⟨i1,fun hA => ?_⟩
      have := i2 hA
      simpa only [coefPart,energyPart,hn,false_and,ite_false,add_zero] using this

theorem start_has : AHas ⟨Array.replicate (Cert.cutoff+1) ⟨0,0⟩,⟨0,0⟩,true⟩ (fun _ => 0) 0 := by
  refine ⟨by rw [Array.size_replicate]; rfl,fun n hn => ?_,has_zero⟩
  have : n < Cert.cutoff+1 := by unfold Cert.cutoff; omega
  dsimp only
  rw [Array.getD_eq_getD_getElem?,Array.getElem?_replicate,ite_eq_left this]
  exact has_zero

/-- The accumulation over the first m rows. -/
def rowsAcc (m : ℕ) : Cert.Acc :=
  ((List.range m).map fun a : ℕ => Cert.rowModes (Cert.tables 1280) ((a:ℤ)-176)).foldl
    (fun (a : Cert.Acc) (l : List (ℕ × Option (Ball × Ball))) => l.foldl Cert.Acc.step a)
    ⟨Array.replicate (Cert.cutoff+1) ⟨0,0⟩,⟨0,0⟩,true⟩

theorem rows_has : ∀ m : ℕ, (rowsAcc m).ok = true → AHas (rowsAcc m)
      (fun n => ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range 353, coefPart n (modeAt a b))
      (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range 353, energyPart (modeAt a b))
  | 0 => fun _ => by
    simp only [Finset.sum_range_zero]
    exact start_has
  | m+1 => by
    intro h
    have e : rowsAcc (m+1) = (Cert.rowModes (Cert.tables 1280) ((m:ℤ)-176)).foldl Cert.Acc.step
        (rowsAcc m) := by
      unfold rowsAcc
      rw [List.range_succ,List.map_append,List.foldl_append]
      rfl
    rw [e] at h ⊢
    simp only [Finset.sum_range_succ (n := m)]
    obtain ⟨h1,h2⟩ := row_has m _ 353 h
    exact h2 (rows_has m h1)

theorem accumulate_eq : Cert.accumulate (Cert.tables 1280) = rowsAcc 353 := by
  unfold Cert.accumulate rowsAcc
  rw [parMap_eq]

theorem mem_modeBox (k : Mode) :
    k ∈ modeBox ↔ (-176 ≤ k 0 ∧ k 0 ≤ 176) ∧ -176 ≤ k 1 ∧ k 1 ≤ 176 := by
  simp only [modeBox,Fintype.mem_piFinset,Finset.mem_Icc,Fin.forall_fin_two]

attribute [local irreducible] modeBox

theorem box_sum_aux (F : Mode → ℝ) {N : ℕ} (hN : N = 353) :
    ∑ p ∈ Finset.range N ×ˢ Finset.range N, F (modeAt p.1 p.2) = ∑ k ∈ modeBox, F k := by
  refine Finset.sum_nbij' (fun p => modeAt p.1 p.2)
    (fun k => ((k 0+176).toNat,(k 1+176).toNat)) ?_ ?_ ?_ ?_ ?_
  · intro p h
    simp only [Finset.mem_product,Finset.mem_range] at h
    simp only [mem_modeBox,modeAt,Matrix.cons_val_zero,Matrix.cons_val_one]
    omega
  · intro k h
    rw [mem_modeBox] at h
    simp only [Finset.mem_product,Finset.mem_range]
    omega
  · intro p h
    simp [modeAt]
  · intro k h
    rw [mem_modeBox] at h
    funext i
    fin_cases i <;> simp only [modeAt,Fin.zero_eta,Fin.mk_one,Matrix.cons_val_zero,Matrix.cons_val_one] <;> omega
  · intros; rfl

theorem box_sum (F : Mode → ℝ) :
    ∑ a ∈ Finset.range 353, ∑ b ∈ Finset.range 353, F (modeAt a b) = ∑ k ∈ modeBox, F k :=
  (Finset.sum_product' _ _ fun a b => F (modeAt a b)).symm.trans (box_sum_aux F rfl)

theorem has_accumulate (h : (Cert.accumulate (Cert.tables 1280)).ok = true) :
    AHas (Cert.accumulate (Cert.tables 1280)) (fun n => ∑ k ∈ modeBox, coefPart n k)
      (∑ k ∈ modeBox, energyPart k) := by
  rw [accumulate_eq] at h ⊢
  have := rows_has 353 h
  simp only [box_sum] at this
  exact this

theorem coefPart_sum {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 23232) : ∑ k ∈ modeBox, coefPart n k = coefN n := by
  unfold coefN coefPart
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : Inside k ∧ modeNorm k = n ↔ modeNorm k = n := by unfold Inside; omega
  simp only [this]
theorem coefPart_zero : ∑ k ∈ modeBox, coefPart 0 k = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  unfold coefPart Inside
  rw [ite_eq_right (by push_cast; omega)]

/-! ## Reading the check -/

theorem ball_ext {a b : Ball} (h1 : a.c = b.c) (h2 : a.e = b.e) : a = b := by
  cases a; cases b; cases h1; cases h2; rfl

theorem check_parts (h : Cert.specCheck Cert.nodesN = true) :
    ∃ k tail : Ball, ∃ a : Cert.Acc, a = Cert.accumulate (Cert.tables 1280) ∧
      Cert.constants 1280 (Cert.tables 1280) a = some (k,tail) ∧ a.ok = true ∧
      (∀ n ≤ 23232, a.coef.getD n ⟨0,0⟩ = (Cert.coefA Cert.coefHex).getD n ⟨0,0⟩) ∧
      ((k.add (((List.range 23233).foldl
        (fun (s : Ball) n => s.add (a.coef.getD n ⟨0,0⟩)) ⟨0,0⟩).scale 16)).add
          ((tail.scale 16).add ((Cert.wavesL.foldl
            (fun (s : Ball) p => s.add (Ball.rat p.2 1000000000)) ⟨0,0⟩).divN 15))).hi ≤ Cert.constHi ∧
      tail.hi ≤ Cert.tailHi := by
  unfold Cert.specCheck Cert.nodesN at h
  generalize Cert.coefA Cert.coefHex = C at h ⊢
  dsimp only at h
  split at h
  · exact absurd h (by simp)
  · rename_i k tail hk
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
    obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := h
    refine ⟨k,tail,_,rfl,hk,h1,fun n hn => ?_,h3,h5⟩
    obtain ⟨e1,e2⟩ := h2 n (by unfold Cert.cutoff; omega)
    exact ball_ext e1 e2

theorem spec_coef (h : Cert.specCheck Cert.nodesN = true) {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 23232) :
    ((Cert.coefA Cert.coefHex).getD n ⟨0,0⟩).Has (coefN n) := by
  obtain ⟨k,tail,a,ha,hk,ok,hc,-⟩ := check_parts h
  rw [ha] at ok hc
  rw [← hc n h2,← coefPart_sum h1 h2]
  exact (has_accumulate ok).2.1 n h2

/-! ## Energy of the tail -/

theorem moment_energy : HasSum (fun k => moment rc k^2) (moment (fun c => rc c*rc c) 0) := by
  have h := energy (bmR.comp rep_meas)
  have e1 (k : Mode) : ‖hat (fun x => r (rep x)) k‖^2 = moment rc k^2 := by
    rw [show hat (fun x => r (rep x)) k = (moment rc k : ℂ) from tile_hat _ _,Complex.norm_real,
      Real.norm_eq_abs,sq_abs]
  simp only [e1] at h
  convert h using 1
  unfold moment hat
  refine Eq.trans ?_ (Complex.ofReal_re _)
  rw [← integral_complex_ofReal]
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have hc : chi 0 y = 1 := by simp [chi,UnitAddTorus.mFourier]
  dsimp only
  rw [hc]
  unfold tile r
  rcases H_binary (rep y) with e|e <;> rw [e] <;> simp

theorem norm_pos {k : Mode} (hk : k ≠ 0) : 0 < modeNorm k := by
  have h := dual_pos hk
  have h2 : 0 < ‖dual k‖^2 := by positivity
  rw [dual_sq,← norm_cast] at h2
  by_contra hc
  have : ((modeNorm k:ℤ):ℝ) ≤ 0 := by exact_mod_cast not_lt.mp hc
  nlinarith [sq_nonneg π]
theorem norm_zero_mode : modeNorm (0:Mode) = 0 := by simp [modeNorm]

theorem inside_box {k : Mode} (h : modeNorm k ≤ 23232) : k ∈ modeBox := by
  have h1 := (index_bound h).1
  have h2 := (index_bound ((norm_next k).trans_le h)).1
  rw [show nextK k 0 = -k 1 from rfl] at h2
  rw [mem_modeBox]
  omega

/-- The modes outside the cutoff. -/
def Outside (k : Mode) : Prop := 23232 < modeNorm k
instance (k : Mode) : Decidable (Outside k) := by unfold Outside; infer_instance

theorem outside_energy : HasSum (fun k => if Outside k then moment rc k^2 else 0)
    (moment (fun c => rc c*rc c) 0-moment rc 0*moment rc 0-∑ k ∈ modeBox, energyPart k) := by
  have h1 : HasSum (fun k : Mode => if k = 0 then moment rc 0^2 else 0) (moment rc 0^2) :=
    hasSum_ite_eq 0 _
  have h2 : HasSum energyPart (∑ k ∈ modeBox, energyPart k) := by
    apply hasSum_sum_of_ne_finset_zero
    intro k hk
    unfold energyPart
    rw [ite_eq_right]
    intro hi
    exact hk (inside_box hi.2)
  convert (moment_energy.sub h1).sub h2 using 1
  · funext k
    unfold energyPart
    by_cases h0 : k = 0
    · subst h0
      have a1 : ¬ Outside 0 := by unfold Outside; rw [norm_zero_mode]; omega
      have a2 : ¬ Inside 0 := by unfold Inside; rw [norm_zero_mode]; omega
      rw [ite_eq_right a1,ite_eq_right a2,ite_eq_left rfl]; ring
    · have := norm_pos h0
      rw [ite_eq_right h0]
      by_cases hc : Outside k
      · have a2 : ¬ Inside k := by unfold Inside; unfold Outside at hc; omega
        rw [ite_eq_left hc,ite_eq_right a2]; ring
      · have a2 : Inside k := by unfold Inside; unfold Outside at hc; omega
        rw [ite_eq_right hc,ite_eq_left a2]; ring
  · ring

theorem outside_mode {k : Mode} (hk : Outside k) : k ≠ 0 ∧ nonconstant k = moment rc k^2 ∧
    176*π < ‖dual k‖ := by
  have h0 : k ≠ 0 := by
    rintro rfl
    unfold Outside at hk; rw [norm_zero_mode] at hk; omega
  have h1 : 176*π < ‖dual k‖ := by
    by_contra hc
    have := cutoff_dual.mpr (not_lt.mp hc)
    unfold Outside at hk; omega
  refine ⟨h0,?_,h1⟩
  rw [← coeff_nonzero h0,(tail_formula k (by nlinarith [Real.pi_pos])).2]
  rw [(inputs k).1,ite_eq_right h0,mul_zero,sub_zero,Complex.norm_real,Real.norm_eq_abs,sq_abs]

/-! ## The bound for R -/

/-- The terms inside the cutoff, grouped by the norm. -/
theorem inside_sum (F : ℕ → ℝ) : (∑ k ∈ modeBox.filter Inside, nonconstant k*F (modeNorm k).toNat) =
    ∑ n ∈ Finset.Icc 1 23232, coefN n*F n := by
  have hm : ∀ k ∈ modeBox.filter Inside, (modeNorm k).toNat ∈ Finset.Icc 1 23232 := by
    intro k hk
    have := (Finset.mem_filter.mp hk).2
    unfold Inside at this
    rw [Finset.mem_Icc]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_Icc] at hn
  unfold coefN
  rw [Finset.sum_mul,Finset.filter_filter]
  have e : (modeBox.filter fun k => Inside k ∧ (modeNorm k).toNat = n) =
      modeBox.filter fun k => modeNorm k = n := by
    refine Finset.filter_congr fun k _ => ?_
    unfold Inside; omega
  rw [e]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [(Finset.mem_filter.mp hk).2,Int.toNat_natCast]

/-- R up to the tail, for any bound A of the wave beyond the cutoff. -/
theorem R_split {d A : ℝ} (hd : 0 ≤ d) (hA : ∀ x, 176*π*d ≤ x → |wave x| ≤ A) :
    R d ≤ constantMode+W d+∑ n ∈ Finset.Icc 1 23232, coefN n*(16+240*wave (freqN n*d))+
      (moment (fun c => rc c*rc c) 0-moment rc 0*moment rc 0-∑ k ∈ modeBox, energyPart k)*(16+240*A) := by
  rw [R_formula,add_assoc (constantMode+W d)]
  apply add_le_add le_rfl
  rw [← inside_sum fun n => 16+240*wave (freqN n*d)]
  have hin : HasSum (fun k => if Inside k then nonconstant k*(16+240*wave (freqN (modeNorm k).toNat*d)) else 0)
      (∑ k ∈ modeBox.filter Inside, nonconstant k*(16+240*wave (freqN (modeNorm k).toNat*d))) := by
    rw [Finset.sum_filter]
    apply hasSum_sum_of_ne_finset_zero
    intro k hk
    rw [ite_eq_right]
    intro hi
    exact hk (inside_box hi.2)
  have hall := hin.add (outside_energy.mul_right (16+240*A))
  have hs : Summable fun k : Mode => if k = 0 then 0 else nonconstant k*(16+240*wave (‖dual k‖*d)) := by
    apply Summable.of_norm_bounded (radial_summable d).norm
    intro k
    by_cases h0 : k = 0
    · rw [ite_eq_left h0,norm_zero]; exact norm_nonneg _
    · rw [ite_eq_right h0,← coeff_nonzero h0]; exact le_rfl
  refine hasSum_le (fun k => ?_) hs.hasSum hall
  by_cases h0 : k = 0
  · subst h0
    have a1 : ¬ Outside 0 := by unfold Outside; rw [norm_zero_mode]; omega
    have a2 : ¬ Inside 0 := by unfold Inside; rw [norm_zero_mode]; omega
    rw [ite_eq_right a1,ite_eq_right a2,ite_eq_left rfl]; simp
  · have hp := norm_pos h0
    rw [ite_eq_right h0]
    by_cases hc : Outside k
    · have a2 : ¬ Inside k := by unfold Inside; unfold Outside at hc; omega
      obtain ⟨-,e,hf⟩ := outside_mode hc
      rw [ite_eq_left hc,ite_eq_right a2,zero_add,e]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have := (le_abs_self _).trans (hA (‖dual k‖*d) (mul_le_mul_of_nonneg_right hf.le hd))
      linarith
    · have a2 : Inside k := by unfold Inside; unfold Outside at hc; omega
      have hz : modeNorm k = ((modeNorm k).toNat : ℕ) := by omega
      rw [ite_eq_right hc,ite_eq_left a2,zero_mul,add_zero,← dual_freq k hz]

theorem has_sum_range {g : ℕ → Ball} {f : ℕ → ℝ} : ∀ m : ℕ, (∀ n < m, (g n).Has (f n)) →
    ((List.range m).foldl (fun (s : Ball) n => s.add (g n)) ⟨0,0⟩).Has (∑ n ∈ Finset.range m, f n)
  | 0, _ => by simpa using has_zero
  | m+1, h => by
    rw [List.range_succ,List.foldl_append,Finset.sum_range_succ]
    exact (has_sum_range m fun n hn => h n (by omega)).add (h m (by omega))

theorem has_waves : (Cert.wavesL.foldl
    (fun (s : Ball) p => s.add (Ball.rat p.2 1000000000)) ⟨0,0⟩).Has (∑ i, planeWeight i) := by
  have g (p : ℕ) : (Ball.rat p 1000000000).Has ((p:ℝ)/1000000000) := by
    have := Ball.has_rat (p:ℤ) (q := 1000000000) (by norm_num)
    rwa [Int.cast_natCast,Nat.cast_ofNat] at this
  exact recast ((((has_zero.add (g 479017223)).add (g 57900872)).add (g 2490183)).add (g 142082737))
    (by simp [Fin.sum_univ_four,planeWeight,waves])

theorem coef_total : (∑ n ∈ Finset.range 23233, ∑ k ∈ modeBox, coefPart n k) =
    ∑ n ∈ Finset.Icc 1 23232, coefN n := by
  rw [Finset.sum_range_succ' _ 23232,coefPart_zero,add_zero]
  rw [show Finset.Icc 1 23232 = Finset.Ico (0+1) (23232+1) by
    ext n; rw [Finset.mem_Icc,Finset.mem_Ico]; omega,
    ← Finset.sum_Ico_add' (fun n => coefN n) 0 23232 1,← Finset.range_eq_Ico]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_range] at hn
  exact coefPart_sum (by omega) (by omega)

theorem hi_cast {a : Ball} {x : ℝ} (h : a.Has x) {z : ℤ} (hz : a.hi ≤ z) : x ≤ z/Cert.S := by
  rw [le_div_iff₀ Cert.S_pos]
  exact h.le_hi.trans (by exact_mod_cast hz)

theorem spec_R (h : Cert.specCheck Cert.nodesN = true) {d A : ℝ} (hd : 0 ≤ d)
    (hA : ∀ x, 176*π*d ≤ x → |wave x| ≤ A) :
    R d ≤ Cert.constHi/Cert.S+240*(Cert.tailHi/Cert.S)*A+oscR d := by
  obtain ⟨k,tail,a,ha,hk,ok,-,hc,ht⟩ := check_parts h
  have hacc := has_accumulate (ha ▸ ok)
  rw [← ha] at hacc
  obtain ⟨hK,hT⟩ := has_constants hacc.2.2 hk
  have hs := has_sum_range (g := fun n => a.coef.getD n ⟨0,0⟩) 23233
    fun n hn => hacc.2.1 n (by omega)
  rw [coef_total] at hs
  have h1 := hi_cast ((hK.add (hs.scale 16)).add ((hT.scale 16).add
    (has_waves.divN (n := 15) (by norm_num)))) hc
  have h2 := hi_cast hT ht
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA _ le_rfl)
  have h3 := R_split hd hA
  have h4 := mul_le_mul_of_nonneg_right h2 hA0
  have eW : W d = (∑ i, planeWeight i)/15+∑ i, planeWeight i*wave (((waves i).1/20 : ℝ)*d) := by
    unfold W waveTerm
    rw [Finset.sum_div,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have eC : ∑ n ∈ Finset.Icc 1 23232, coefN n*(16+240*wave (freqN n*d)) =
      16*(∑ n ∈ Finset.Icc 1 23232, coefN n)+
        ∑ n ∈ Finset.Icc 1 23232, 240*coefN n*wave (freqN n*d) := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  rw [eW,eC] at h3
  unfold oscR
  push_cast at h1
  linarith

end Sixteen

#print axioms Sixteen.has_waveB
#print axioms Sixteen.has_J1B
#print axioms Sixteen.has_freqB
#print axioms Sixteen.has_waveB_freq
#print axioms Sixteen.has_waveB_wave
#print axioms Sixteen.spec_coef
#print axioms Sixteen.spec_R
