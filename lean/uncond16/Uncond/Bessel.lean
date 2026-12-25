import Sixteen
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Tactic
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Cos
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sin
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sqrt
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Pi

/-!
# Enclosures for the Bessel functions `wave` (J0) and `J1`

* `wave_series`, `J1_series`: truncated power series on [0, 25/2].
* `wave_asymptotic`, `J1_asymptotic`: eight-term expansions for x ≥ 12. The scaled
  function solves a linear ODE and so does the expansion, up to a residual of order
  x^(-9). The error is started at 12 from the series and propagated by `zErr_bound`,
  so no limit at infinity is used.
* `wave2_half`, `wave2_amp`, `wave_amp`: bounds for the second derivative and amplitude.
-/

noncomputable section
open scoped Real
open MeasureTheory Finset DiskCover.Loss.Geometry
namespace Sixteen

/-! ## Power series -/

def j0s (x : ℝ) := ∑ k ∈ range 32, (-1)^k * (x^2/4)^k / (k.factorial:ℝ)^2
def j1s (x : ℝ) := x/2 * ∑ k ∈ range 32, (-1)^k * (x^2/4)^k / (k.factorial * (k+1).factorial)

theorem rot_eq (f : ℝ → ℝ) : (∫ t, f t ∂rot) = (2*π)⁻¹ * ∫ t in (-π)..π, f t := by
  unfold rot
  rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv,Measure.restrict_apply_univ,
    Real.volume_Ioo,show π - -π = 2*π by ring,ENNReal.toReal_ofReal (by positivity),
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),integral_Ioc_eq_integral_Ioo]

theorem cos_moment (k : ℕ) :
    (∫ t, Real.cos t^(2*k) ∂rot) = ((2*k).factorial : ℝ) / (4^k * (k.factorial:ℝ)^2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [rot_eq] at ih ⊢
    rw [show 2*(k+1) = 2*k+2 by ring,integral_cos_pow]
    simp only [Real.sin_neg,Real.sin_pi,neg_zero,mul_zero,sub_self,zero_div,zero_add]
    rw [mul_left_comm,ih,show 2*k+2 = (2*k+1)+1 by ring,Nat.factorial_succ,Nat.factorial_succ,
      Nat.factorial_succ]
    have : (k.factorial:ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

theorem sum_pairs (f : ℕ → ℂ) (n : ℕ) :
    ∑ m ∈ range (2*n), f m = ∑ k ∈ range n, (f (2*k) + f (2*k+1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [show 2*(n+1) = 2*n+1+1 by ring,sum_range_succ,sum_range_succ,sum_range_succ,ih,add_assoc]

theorem taylor_cis (y : ℝ) (hy : |y| ≤ 25/2) :
    |Real.cos y - ∑ k ∈ range 32, (-1)^k * y^(2*k) / ((2*k).factorial:ℝ)| ≤ 1/10^18 ∧
    |Real.sin y - ∑ k ∈ range 32, (-1)^k * y^(2*k+1) / ((2*k+1).factorial:ℝ)| ≤ 1/10^18 := by
  have hn : ‖(y*Complex.I : ℂ)‖ = |y| := by simp
  have h := Complex.exp_bound' (x := (y*Complex.I : ℂ)) (n := 2*32) (by
    rw [hn,div_le_iff₀ (by positivity)]; norm_num; linarith)
  rw [hn,sum_pairs] at h
  have hb : |y|^(2*32) / ((2*32).factorial:ℝ) * 2 ≤ 1/10^18 := by
    have : |y|^(2*32) ≤ (25/2)^(2*32) := pow_le_pow_left₀ (abs_nonneg _) hy _
    calc _ ≤ (25/2:ℝ)^(2*32) / ((2*32).factorial:ℝ) * 2 := by gcongr
      _ ≤ _ := by norm_num [Nat.factorial]
  have e : ∑ k ∈ range 32, ((y*Complex.I : ℂ)^(2*k)/((2*k).factorial : ℂ) +
      (y*Complex.I : ℂ)^(2*k+1)/((2*k+1).factorial : ℂ)) =
      ((∑ k ∈ range 32, (-1)^k * y^(2*k) / ((2*k).factorial:ℝ) : ℝ) : ℂ) +
      ((∑ k ∈ range 32, (-1)^k * y^(2*k+1) / ((2*k+1).factorial:ℝ) : ℝ) : ℂ)*Complex.I := by
    push_cast
    rw [sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    have hi : (y*Complex.I : ℂ)^(2*k) = (-1)^k * (y:ℂ)^(2*k) := by
      rw [mul_pow,pow_mul Complex.I,Complex.I_sq]; ring
    rw [pow_succ,hi]; ring
  rw [e,Complex.exp_mul_I] at h
  have r := (Complex.abs_re_le_norm _).trans (h.trans hb)
  have i := (Complex.abs_im_le_norm _).trans (h.trans hb)
  rw [← Complex.ofReal_cos,← Complex.ofReal_sin] at r i
  simp only [Complex.sub_re,Complex.add_re,Complex.sub_im,Complex.add_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,
    sub_zero,add_zero,zero_add] at r i
  exact ⟨r,i⟩

theorem arg_le {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ 25/2) (t : ℝ) : |x*Real.cos t| ≤ 25/2 := by
  rw [abs_mul,abs_of_nonneg h0]
  exact (mul_le_of_le_one_right h0 (Real.abs_cos_le_one t)).trans hx

theorem wave_series {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ 25/2) : |wave x - j0s x| ≤ 1/10^12 := by
  let S := fun t => ∑ k ∈ range 32, (-1)^k * (x*Real.cos t)^(2*k) / ((2*k).factorial:ℝ)
  have hS : (∫ t, S t ∂rot) = j0s x := by
    unfold S j0s
    rw [integral_finsetSum _ fun k _ => rot_int (by fun_prop)]
    refine sum_congr rfl fun k _ => ?_
    have e : (fun t => (-1)^k * (x*Real.cos t)^(2*k) / ((2*k).factorial:ℝ)) =
        fun t => ((-1)^k * x^(2*k) / ((2*k).factorial:ℝ)) * Real.cos t^(2*k) := by
      funext t; rw [mul_pow]; ring
    rw [e,integral_const_mul,cos_moment,div_pow,← pow_mul]
    have : (k.factorial:ℝ) ≠ 0 := by positivity
    have : ((2*k).factorial:ℝ) ≠ 0 := by positivity
    field_simp
  have hb (t : ℝ) : ‖Real.cos (x*Real.cos t) - S t‖ ≤ 1/10^18 :=
    (taylor_cis (x*Real.cos t) (arg_le h0 hx t)).1
  rw [← hS,wave,← integral_sub (rot_int (by fun_prop)) (rot_int (by unfold S; fun_prop)),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (μ := rot) (Filter.Eventually.of_forall hb)).trans ?_
  rw [probReal_univ]; norm_num

set_option maxRecDepth 4000 in
theorem J1_series {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ 25/2) : |J1 x - j1s x| ≤ 1/10^12 := by
  let S := fun t => (∑ k ∈ range 32, (-1)^k * (x*Real.cos t)^(2*k+1) / ((2*k+1).factorial:ℝ)) *
    Real.cos t
  have hS : (∫ t, S t ∂rot) = j1s x := by
    unfold S j1s
    simp_rw [sum_mul]
    rw [integral_finsetSum _ fun k _ => rot_int (by fun_prop),mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have e : (fun t => (-1)^k * (x*Real.cos t)^(2*k+1) / ((2*k+1).factorial:ℝ) * Real.cos t) =
        fun t => ((-1)^k * x^(2*k+1) / ((2*k+1).factorial:ℝ)) * Real.cos t^(2*(k+1)) := by
      funext t; rw [mul_pow]; ring
    rw [e,integral_const_mul,cos_moment,div_pow,← pow_mul,show 2*(k+1) = (2*k+1)+1 by ring,
      Nat.factorial_succ (2*k+1),Nat.factorial_succ k]
    have : (k.factorial:ℝ) ≠ 0 := by positivity
    have : ((2*k+1).factorial:ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  have hb (t : ℝ) : ‖Real.sin (x*Real.cos t)*Real.cos t - S t‖ ≤ 1/10^18 := by
    unfold S
    rw [← sub_mul,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one t)).trans
      (taylor_cis (x*Real.cos t) (arg_le h0 hx t)).2
  rw [← hS,J1,← integral_sub (rot_int (by fun_prop)) (rot_int (by unfold S; fun_prop)),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (μ := rot) (Filter.Eventually.of_forall hb)).trans ?_
  rw [probReal_univ]; norm_num
/-! ## Asymptotic expansion -/

def hankP (t : ℝ) := 1 - 9/128*t^2 + 3675/32768*t^4 - 2401245/4194304*t^6
def hankQ (t : ℝ) := -(1/8)*t + 75/1024*t^3 - 59535/262144*t^5 + 57972915/33554432*t^7
def hankP1 (t : ℝ) := 1 + 15/128*t^2 - 4725/32768*t^4 + 2837835/4194304*t^6
def hankQ1 (t : ℝ) := 3/8*t - 105/1024*t^3 + 72765/262144*t^5 - 66891825/33554432*t^7

/-- x-derivatives of `hankP (1/x)` and `hankQ (1/x)`, as polynomials in t = 1/x. -/
def dP (t : ℝ) := 9/64*t^3 - 3675/8192*t^5 + 7203735/2097152*t^7
def dQ (t : ℝ) := 1/8*t^2 - 225/1024*t^4 + 297675/262144*t^6 - 405810405/33554432*t^8

def vh (x : ℝ) := (Real.cos x + Real.sin x)*hankP x⁻¹ + (Real.cos x - Real.sin x)*hankQ x⁻¹
def wh (x : ℝ) := (Real.cos x - Real.sin x)*(hankP x⁻¹ + dQ x⁻¹) +
  (Real.cos x + Real.sin x)*(dP x⁻¹ - hankQ x⁻¹)

theorem inv_poly {p p' : ℝ → ℝ} {x : ℝ} (hx : x ≠ 0) (h : HasDerivAt p (p' x⁻¹) x⁻¹) :
    HasDerivAt (fun y => p y⁻¹) (-(x⁻¹)^2 * p' x⁻¹) x := by
  refine (h.comp x (hasDerivAt_inv hx)).congr_deriv ?_
  rw [inv_pow]; ring

theorem mono_deriv (a : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun t => a*t^(n+1)) (a*((n+1)*t^n)) t := by
  simpa using (hasDerivAt_pow (n+1) t).const_mul a

theorem hankP_deriv (t : ℝ) : HasDerivAt hankP
    (-(9/64*t) + 3675/8192*t^3 - 7203735/2097152*t^5) t := by
  refine ((((hasDerivAt_const t (1:ℝ)).sub (mono_deriv (9/128) 1 t)).add
    (mono_deriv (3675/32768) 3 t)).sub (mono_deriv (2401245/4194304) 5 t)).congr_deriv ?_
  push_cast; ring

theorem hankQ_deriv (t : ℝ) : HasDerivAt hankQ
    (-(1/8) + 225/1024*t^2 - 297675/262144*t^4 + 405810405/33554432*t^6) t := by
  refine (((((hasDerivAt_id' t).const_mul (-(1/8))).add (mono_deriv (75/1024) 2 t)).sub
    (mono_deriv (59535/262144) 4 t)).add (mono_deriv (57972915/33554432) 6 t)).congr_deriv ?_
  push_cast; ring

theorem dP_deriv (t : ℝ) : HasDerivAt dP
    (27/64*t^2 - 18375/8192*t^4 + 50426145/2097152*t^6) t := by
  refine (((mono_deriv (9/64) 2 t).sub (mono_deriv (3675/8192) 4 t)).add
    (mono_deriv (7203735/2097152) 6 t)).congr_deriv ?_
  push_cast; ring

theorem dQ_deriv (t : ℝ) : HasDerivAt dQ
    (1/4*t - 225/256*t^3 + 893025/131072*t^5 - 405810405/4194304*t^7) t := by
  refine ((((mono_deriv (1/8) 1 t).sub (mono_deriv (225/1024) 3 t)).add
    (mono_deriv (297675/262144) 5 t)).sub (mono_deriv (405810405/33554432) 7 t)).congr_deriv ?_
  push_cast; ring

theorem vh_deriv {x : ℝ} (hx : x ≠ 0) : HasDerivAt vh (wh x) x := by
  have hc := Real.hasDerivAt_cos x
  have hs := Real.hasDerivAt_sin x
  refine (((hc.add hs).mul (inv_poly (p' := fun t => -(9/64*t) + 3675/8192*t^3 -
    7203735/2097152*t^5) hx (hankP_deriv _))).add ((hc.sub hs).mul (inv_poly
    (p' := fun t => -(1/8) + 225/1024*t^2 - 297675/262144*t^4 + 405810405/33554432*t^6)
    hx (hankQ_deriv _)))).congr_deriv ?_
  simp only [wh,dP,dQ,Pi.add_apply,Pi.sub_apply]; ring

/-- Residual of the truncated expansion. -/
theorem wh_deriv {x : ℝ} (hx : x ≠ 0) : HasDerivAt wh
    (-(1+(x⁻¹)^2/4)*vh x + (Real.cos x - Real.sin x)*(13043905875/134217728*(x⁻¹)^9)) x := by
  have hc := Real.hasDerivAt_cos x
  have hs := Real.hasDerivAt_sin x
  have hP := inv_poly (p' := fun t => -(9/64*t) + 3675/8192*t^3 - 7203735/2097152*t^5) hx
    (hankP_deriv _)
  have hQ := inv_poly (p' := fun t => -(1/8) + 225/1024*t^2 - 297675/262144*t^4 +
    405810405/33554432*t^6) hx (hankQ_deriv _)
  have hdP := inv_poly (p' := fun t => 27/64*t^2 - 18375/8192*t^4 + 50426145/2097152*t^6) hx
    (dP_deriv _)
  have hdQ := inv_poly (p' := fun t => 1/4*t - 225/256*t^3 + 893025/131072*t^5 -
    405810405/4194304*t^7) hx (dQ_deriv _)
  refine (((hc.sub hs).mul (hP.add hdQ)).add ((hc.add hs).mul (hdP.sub hQ))).congr_deriv ?_
  simp only [vh,hankP,hankQ,dP,dQ,Pi.add_apply,Pi.sub_apply]; ring

def vA (x : ℝ) := √(π*x) * wave x
def vB (x : ℝ) := √(π*x) * J1 x
def vW (x : ℝ) := vA x * x⁻¹/2 - vB x

theorem J1_ode {x : ℝ} (hx : x ≠ 0) : HasDerivAt J1 (wave x - J1 x * x⁻¹) x := by
  have h := J1_deriv x
  have e := ((hasDerivAt_id' x).mul h).unique (bessel_deriv x)
  generalize (∫ t, Real.cos (x*Real.cos t)*Real.cos t*Real.cos t ∂rot) = m at h e
  refine h.congr_deriv ?_
  field_simp
  linarith

theorem root_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => √(π*y)) (√(π*x) * x⁻¹/2) x := by
  have hp : 0 < π*x := by positivity
  refine (((hasDerivAt_id' x).const_mul π).sqrt hp.ne').congr_deriv ?_
  have := Real.sq_sqrt hp.le
  have : √(π*x) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  field_simp
  linarith

theorem vA_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt vA (vW x) x := by
  refine ((root_deriv hx).mul (wave_deriv x)).congr_deriv ?_
  unfold vW vA vB; ring

theorem vB_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt vB (vA x - vB x * x⁻¹/2) x := by
  refine ((root_deriv hx).mul (J1_ode hx.ne')).congr_deriv ?_
  unfold vA vB; ring

theorem vW_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt vW (-(1+(x⁻¹)^2/4)*vA x) x := by
  refine ((((vA_deriv hx).mul (hasDerivAt_inv hx.ne')).div_const 2).sub (vB_deriv hx)).congr_deriv ?_
  unfold vW; rw [← inv_pow]; ring

def zErr (x : ℝ) : ℂ :=
  Complex.exp (x*Complex.I) * (((vA x - vh x : ℝ) : ℂ) + ((vW x - wh x : ℝ) : ℂ)*Complex.I)

def zErr' (x : ℝ) : ℂ := Complex.exp (x*Complex.I) * (-Complex.I) *
  (((x⁻¹)^2/4*(vA x - vh x) + (Real.cos x - Real.sin x)*(13043905875/134217728*(x⁻¹)^9) : ℝ) : ℂ)

theorem zErr_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt zErr (zErr' x) x := by
  have he : HasDerivAt (fun y : ℝ => Complex.exp (y*Complex.I))
      (Complex.exp (x*Complex.I)*Complex.I) x := by
    simpa using ((hasDerivAt_id' x).ofReal_comp.mul_const Complex.I).cexp
  have ha := ((vA_deriv hx).sub (vh_deriv hx.ne')).ofReal_comp
  have hb := (((vW_deriv hx).sub (wh_deriv hx.ne')).ofReal_comp).mul_const Complex.I
  refine (he.mul (ha.add hb)).congr_deriv ?_
  simp only [zErr',Pi.add_apply,Pi.sub_apply]
  push_cast
  linear_combination (Complex.exp (x*Complex.I) * ((vW x : ℂ) - wh x)) * Complex.I_sq

theorem zErr_norm (x : ℝ) : ‖zErr x‖^2 = (vA x - vh x)^2 + (vW x - wh x)^2 := by
  rw [zErr,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,Complex.sq_norm,Complex.normSq_apply]
  simp; ring

/-! ## The initial value at 12 -/

theorem cos_twelve : |Real.cos 12 - 0.843853958732492| ≤ 1/10^12 := by dyadic_interval [prec := 60]
theorem sin_twelve : |Real.sin 12 + 0.536572918000435| ≤ 1/10^12 := by dyadic_interval [prec := 60]
theorem root_twelve : |√(π*12) - 6.139960247678931| ≤ 1/10^12 := by dyadic_interval [prec := 60]
theorem j0s_twelve : |j0s 12 - 0.047689310796833535| ≤ 1/10^14 := by
  unfold j0s
  simp only [sum_range_succ, sum_range_zero, Nat.factorial]
  norm_num [abs_le]
theorem j1s_twelve : |j1s 12 + 0.2234471044906276| ≤ 1/10^14 := by
  unfold j1s
  simp only [sum_range_succ, sum_range_zero, Nat.factorial]
  norm_num [abs_le]

theorem prod_near {x y a b e : ℝ} (hx : |x-a| ≤ e) (hy : |y-b| ≤ e) (ha : |a| ≤ 7) (hb : |b| ≤ 7)
    (he : e ≤ 1) : |x*y - a*b| ≤ 15*e := by
  have h0 : 0 ≤ e := (abs_nonneg _).trans hx
  have hy' : |y| ≤ 8 := by
    have := abs_add_le (y-b) b
    rw [sub_add_cancel] at this; linarith
  calc |x*y-a*b| = |(x-a)*y + a*(y-b)| := by congr 1; ring
    _ ≤ |x-a| * |y| + |a| * |y-b| := by rw [← abs_mul,← abs_mul]; exact abs_add_le _ _
    _ ≤ e*8 + 7*e := by gcongr
    _ = _ := by ring

theorem zErr_start : ‖zErr 12‖ ≤ 2/10^7 := by
  have hw : |wave 12 - 0.047689310796833535| ≤ 2/10^12 := by
    have h := abs_add_le (wave 12 - j0s 12) (j0s 12 - 0.047689310796833535)
    rw [sub_add_sub_cancel] at h
    linarith [wave_series (x := 12) (by norm_num) (by norm_num),j0s_twelve]
  have hj : |J1 12 - (-0.2234471044906276)| ≤ 2/10^12 := by
    have h := abs_add_le (J1 12 - j1s 12) (j1s 12 + 0.2234471044906276)
    rw [show J1 12 - j1s 12 + (j1s 12 + 0.2234471044906276) = J1 12 - (-0.2234471044906276) by ring] at h
    linarith [J1_series (x := 12) (by norm_num) (by norm_num),j1s_twelve]
  have hr : |√(π*12) - 6.139960247678931| ≤ 2/10^12 := root_twelve.trans (by norm_num)
  have hA := abs_le.mp (prod_near hr hw (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num))
  have hB := abs_le.mp (prod_near hr hj (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num))
  have hc := abs_le.mp cos_twelve
  have hs := abs_le.mp sin_twelve
  have e1 : |vA 12 - vh 12| ≤ 1/10^7 := by
    unfold vA vh hankP hankQ
    rw [abs_le]
    norm_num at hA hc hs ⊢
    constructor <;> linarith [hA.1,hA.2,hc.1,hc.2,hs.1,hs.2]
  have e2 : |vW 12 - wh 12| ≤ 1/10^7 := by
    unfold vW vA vB wh hankP hankQ dP dQ
    rw [abs_le]
    norm_num at hA hB hc hs ⊢
    constructor <;> linarith [hA.1,hA.2,hB.1,hB.2,hc.1,hc.2,hs.1,hs.2]
  rw [← abs_of_nonneg (norm_nonneg (zErr 12)),← abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2/10^7),
    ← sq_le_sq,zErr_norm]
  nlinarith [sq_abs (vA 12 - vh 12),sq_abs (vW 12 - wh 12),abs_nonneg (vA 12 - vh 12),
    abs_nonneg (vW 12 - wh 12)]

theorem trig_sum (x p q : ℝ) :
    ((Real.cos x + Real.sin x)*p + (Real.cos x - Real.sin x)*q)^2 ≤ 2*(p^2+q^2) := by
  have h := Real.sin_sq_add_cos_sq x
  have e : 2*(p^2+q^2) - ((Real.cos x + Real.sin x)*p + (Real.cos x - Real.sin x)*q)^2 =
      ((Real.cos x - Real.sin x)*p - (Real.cos x + Real.sin x)*q)^2 := by
    linear_combination (-2*(p^2+q^2))*h
  linarith [sq_nonneg ((Real.cos x - Real.sin x)*p - (Real.cos x + Real.sin x)*q)]

/-- The error stays below 7e-7 for every x ≥ 12. -/
theorem zErr_bound {x : ℝ} (hx : 12 ≤ x) : ‖zErr x‖ ≤ 7/10^7 := by
  let B := fun y : ℝ => 7/10^7 - 5/10^6*y⁻¹
  have hpos {y : ℝ} (h : y ∈ Set.Ico 12 x) : 0 < y := by linarith [h.1]
  have h := image_norm_le_of_norm_deriv_right_lt_deriv_boundary' (f := zErr) (f' := zErr')
    (a := 12) (b := x) (B := B) (B' := fun y => 5/10^6*(y⁻¹)^2)
    (fun y hy => (zErr_deriv (by linarith [hy.1])).continuousAt.continuousWithinAt)
    (fun y hy => (zErr_deriv (hpos hy)).hasDerivWithinAt)
    (zErr_start.trans (by norm_num [B]))
    (fun y hy => by
      have : y ≠ 0 := by linarith [hy.1]
      unfold B
      fun_prop (disch := assumption))
    (fun y hy => by
      have hy0 := hpos hy
      refine HasDerivAt.hasDerivWithinAt (((hasDerivAt_const y (7/10^7:ℝ)).sub
        ((hasDerivAt_inv hy0.ne').const_mul (5/10^6))).congr_deriv ?_)
      rw [← inv_pow]; ring)
    (fun y hy he => by
      have hy0 := hpos hy
      have ht : 0 < y⁻¹ := inv_pos.mpr hy0
      have ht' : y⁻¹ ≤ 1/12 := by rw [one_div]; exact inv_anti₀ (by norm_num) hy.1
      have hz : ‖zErr y‖ ≤ 7/10^7 := by rw [he]; unfold B; linarith [mul_pos (by norm_num : (0:ℝ) < 5/10^6) ht]
      have hv : |vA y - vh y| ≤ 7/10^7 := by
        refine le_trans (abs_le_of_sq_le_sq ?_ (norm_nonneg _)) hz
        rw [zErr_norm]; linarith [sq_nonneg (vW y - wh y)]
      have hcs : |Real.cos y - Real.sin y| ≤ 3/2 := by
        apply abs_le_of_sq_le_sq _ (by norm_num)
        linarith [trig_sum y 0 1]
      have h7 : (y⁻¹)^7 ≤ (1/12)^7 := pow_le_pow_left₀ ht.le ht' _
      have hn : ‖zErr' y‖ ≤ (y⁻¹)^2/4*(7/10^7) + 3/2*(13043905875/134217728*((y⁻¹)^2*(1/12)^7)) := by
        rw [zErr',norm_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,norm_neg,Complex.norm_I,one_mul,
          one_mul,Complex.norm_real,Real.norm_eq_abs]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul,abs_of_nonneg (by positivity)]
          gcongr
        · rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 13043905875/134217728*(y⁻¹)^9),
            show (y⁻¹)^9 = (y⁻¹)^2*(y⁻¹)^7 by ring]
          gcongr
      refine hn.trans_lt ?_
      have : 0 < (y⁻¹)^2 := by positivity
      nlinarith)
    (Set.right_mem_Icc.mpr hx)
  refine h.trans ?_
  have : 0 < x⁻¹ := inv_pos.mpr (by linarith)
  unfold B; linarith [mul_pos (by norm_num : (0:ℝ) < 5/10^6) this]

theorem wave_asymptotic {x : ℝ} (hx : 12 ≤ x) :
    |√(π*x) * wave x - ((Real.cos x + Real.sin x)*hankP (1/x) +
      (Real.cos x - Real.sin x)*hankQ (1/x))| ≤ 1/10^6 := by
  rw [one_div]
  change |vA x - vh x| ≤ _
  have h : |vA x - vh x| ≤ ‖zErr x‖ := by
    apply abs_le_of_sq_le_sq _ (norm_nonneg _)
    rw [zErr_norm]; linarith [sq_nonneg (vW x - wh x)]
  exact h.trans ((zErr_bound hx).trans (by norm_num))

theorem J1_asymptotic {x : ℝ} (hx : 12 ≤ x) :
    |√(π*x) * J1 x - ((Real.sin x - Real.cos x)*hankP1 (1/x) +
      (Real.sin x + Real.cos x)*hankQ1 (1/x))| ≤ 1/10^6 := by
  rw [one_div]
  have hx0 : 0 < x := by linarith
  have ht : 0 < x⁻¹ := inv_pos.mpr hx0
  have ht' : x⁻¹ ≤ 1/12 := by rw [one_div]; exact inv_anti₀ (by norm_num) hx
  have e : √(π*x) * J1 x - ((Real.sin x - Real.cos x)*hankP1 x⁻¹ +
      (Real.sin x + Real.cos x)*hankQ1 x⁻¹) = (vA x - vh x)*(x⁻¹/2) - (vW x - wh x) +
      (Real.cos x - Real.sin x)*(869593725/67108864*(x⁻¹)^8) := by
    simp only [vW,vB,wh,vh,hankP,hankQ,hankP1,hankQ1,dP,dQ]; ring
  have hz := zErr_bound hx
  have h1 : |vA x - vh x| ≤ 7/10^7 := by
    refine le_trans (abs_le_of_sq_le_sq ?_ (norm_nonneg _)) hz
    rw [zErr_norm]; linarith [sq_nonneg (vW x - wh x)]
  have h2 : |vW x - wh x| ≤ 7/10^7 := by
    refine le_trans (abs_le_of_sq_le_sq ?_ (norm_nonneg _)) hz
    rw [zErr_norm]; linarith [sq_nonneg (vA x - vh x)]
  have hcs : |Real.cos x - Real.sin x| ≤ 3/2 := by
    apply abs_le_of_sq_le_sq _ (by norm_num)
    linarith [trig_sum x 0 1]
  have h8 : (x⁻¹)^8 ≤ (1/12)^8 := pow_le_pow_left₀ ht.le ht' _
  rw [e]
  calc _ ≤ |vA x - vh x| * (x⁻¹/2) + |vW x - wh x| +
        |Real.cos x - Real.sin x| * (869593725/67108864*(x⁻¹)^8) := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ le_rfl)) ?_)
        · rw [abs_mul,abs_of_pos (by positivity : 0 < x⁻¹/2)]
        · rw [abs_mul,abs_of_pos (by positivity : 0 < 869593725/67108864*(x⁻¹)^8)]
    _ ≤ 7/10^7*(1/12/2) + 7/10^7 + 3/2*(869593725/67108864*(1/12)^8) := by gcongr
    _ ≤ _ := by norm_num

/-! ## Second derivative and amplitude -/

def wave2 (x : ℝ) := -∫ t, Real.cos (x*Real.cos t)*Real.cos t*Real.cos t ∂rot

theorem wave2_deriv (x : ℝ) : HasDerivAt (fun y => -J1 y) (wave2 x) x := (J1_deriv x).neg

theorem wave2_half (x : ℝ) : |wave2 x| ≤ 1/2 := by
  have hm : (∫ t, Real.cos t^2 ∂rot) = 1/2 := by
    have h := cos_moment 1
    norm_num [Nat.factorial] at h ⊢
    exact h
  rw [wave2,abs_neg,← hm,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (rot_int (by fun_prop)) (Filter.Eventually.of_forall fun t => ?_)
  rw [mul_assoc,norm_mul,← sq,Real.norm_of_nonneg (sq_nonneg (Real.cos t))]
  exact mul_le_of_le_one_left (sq_nonneg _) (Real.abs_cos_le_one _)

theorem wave2_eq {x : ℝ} (hx : x ≠ 0) : wave2 x = J1 x * x⁻¹ - wave x := by
  have h := (wave2_deriv x).unique (J1_ode hx).neg
  rw [h]; ring

theorem root_pi_big : 1772/1000 < √π := by
  apply Real.lt_sqrt_of_sq_lt
  linarith [Real.pi_gt_d4]

theorem hankP_le {t : ℝ} (h0 : 0 < t) (h : t ≤ 1/12) : |hankP t| ≤ 1 := by
  have h2 : t^2 ≤ (1/12)^2 := pow_le_pow_left₀ h0.le h _
  have p2 : 0 < t^2 := by positivity
  have p6 : 0 < t^6 := by positivity
  have h4 : t^4 ≤ t^2*(1/12)^2 := by
    rw [show t^4 = t^2*t^2 by ring]; exact mul_le_mul_of_nonneg_left h2 p2.le
  have h6 : t^6 ≤ t^2*(1/12)^4 := by
    rw [show t^6 = t^2*t^4 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0.le h _) p2.le
  have p4 : 0 < t^4 := by positivity
  norm_num at h2 h4 h6
  unfold hankP; rw [abs_le]; constructor <;> linarith

theorem hankQ_le {t : ℝ} (h0 : 0 < t) (h : t ≤ 1/12) : |hankQ t| ≤ 1/90 := by
  have h3 : t^3 ≤ (1/12)^3 := pow_le_pow_left₀ h0.le h _
  have p3 : 0 < t^3 := by positivity
  have h5 : t^5 ≤ (1/12)^5 := pow_le_pow_left₀ h0.le h _
  have p5 : 0 < t^5 := by positivity
  have h7 : t^7 ≤ (1/12)^7 := pow_le_pow_left₀ h0.le h _
  have p7 : 0 < t^7 := by positivity
  norm_num at h3 h5 h7
  unfold hankQ; rw [abs_le]; constructor <;> linarith

theorem hankP1_le {t : ℝ} (h0 : 0 < t) (h : t ≤ 1/12) : |hankP1 t| ≤ 101/100 := by
  have h2 : t^2 ≤ (1/12)^2 := pow_le_pow_left₀ h0.le h _
  have p2 : 0 < t^2 := by positivity
  have h4 : t^4 ≤ (1/12)^4 := pow_le_pow_left₀ h0.le h _
  have p4 : 0 < t^4 := by positivity
  have h6 : t^6 ≤ (1/12)^6 := pow_le_pow_left₀ h0.le h _
  have p6 : 0 < t^6 := by positivity
  norm_num at h2 h4 h6
  unfold hankP1; rw [abs_le]; constructor <;> linarith

theorem hankQ1_le {t : ℝ} (h0 : 0 < t) (h : t ≤ 1/12) : |hankQ1 t| ≤ 1/20 := by
  have h3 : t^3 ≤ (1/12)^3 := pow_le_pow_left₀ h0.le h _
  have p3 : 0 < t^3 := by positivity
  have h5 : t^5 ≤ (1/12)^5 := pow_le_pow_left₀ h0.le h _
  have p5 : 0 < t^5 := by positivity
  have h7 : t^7 ≤ (1/12)^7 := pow_le_pow_left₀ h0.le h _
  have p7 : 0 < t^7 := by positivity
  norm_num at h3 h5 h7
  unfold hankQ1; rw [abs_le]; constructor <;> linarith

theorem vA_amp {x : ℝ} (hx : 12 ≤ x) : |vA x| ≤ 1415/1000 := by
  have ht : 0 < x⁻¹ := inv_pos.mpr (by linarith)
  have ht' : x⁻¹ ≤ 1/12 := by rw [one_div]; exact inv_anti₀ (by norm_num) hx
  have hp := hankP_le ht ht'
  have hq := hankQ_le ht ht'
  have hv : |vh x| ≤ 14144/10000 := by
    apply abs_le_of_sq_le_sq _ (by norm_num)
    refine (trig_sum x _ _).trans ?_
    nlinarith [sq_abs (hankP x⁻¹),sq_abs (hankQ x⁻¹),abs_nonneg (hankP x⁻¹),abs_nonneg (hankQ x⁻¹)]
  have h := wave_asymptotic hx
  rw [one_div] at h
  change |vA x - vh x| ≤ _ at h
  have := abs_add_le (vA x - vh x) (vh x)
  rw [sub_add_cancel] at this
  linarith

theorem root_split {x : ℝ} : √(π*x) = √π*√x := Real.sqrt_mul Real.pi_pos.le x

theorem wave_amp {x : ℝ} (hx : 12 ≤ x) : |wave x| ≤ 41/50/√x := by
  have hr : 0 < √x := Real.sqrt_pos.mpr (by linarith)
  have h := vA_amp hx
  rw [vA,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),root_split] at h
  rw [le_div_iff₀ hr]
  nlinarith [root_pi_big,mul_nonneg (abs_nonneg (wave x)) hr.le]

theorem vB_amp {x : ℝ} (hx : 12 ≤ x) : |vB x| ≤ 3/2 := by
  have ht : 0 < x⁻¹ := inv_pos.mpr (by linarith)
  have ht' : x⁻¹ ≤ 1/12 := by rw [one_div]; exact inv_anti₀ (by norm_num) hx
  have hp := hankP1_le ht ht'
  have hq := hankQ1_le ht ht'
  have hv : |(Real.sin x - Real.cos x)*hankP1 x⁻¹ + (Real.sin x + Real.cos x)*hankQ1 x⁻¹| ≤
      149/100 := by
    apply abs_le_of_sq_le_sq _ (by norm_num)
    have := trig_sum x (hankQ1 x⁻¹) (-hankP1 x⁻¹)
    nlinarith [sq_abs (hankP1 x⁻¹),sq_abs (hankQ1 x⁻¹),abs_nonneg (hankP1 x⁻¹),
      abs_nonneg (hankQ1 x⁻¹)]
  have h := J1_asymptotic hx
  rw [one_div] at h
  have := abs_add_le (√(π*x) * J1 x - ((Real.sin x - Real.cos x)*hankP1 x⁻¹ +
    (Real.sin x + Real.cos x)*hankQ1 x⁻¹)) ((Real.sin x - Real.cos x)*hankP1 x⁻¹ +
    (Real.sin x + Real.cos x)*hankQ1 x⁻¹)
  rw [sub_add_cancel] at this
  unfold vB
  linarith

theorem wave2_amp {x : ℝ} (hx : 12 ≤ x) : |wave2 x| ≤ 9/10/√x := by
  have hx0 : 0 < x := by linarith
  have hr : 0 < √x := Real.sqrt_pos.mpr hx0
  have ht : 0 < x⁻¹ := inv_pos.mpr hx0
  have ht' : x⁻¹ ≤ 1/12 := by rw [one_div]; exact inv_anti₀ (by norm_num) hx
  have e : √(π*x) * wave2 x = vB x * x⁻¹ - vA x := by
    rw [wave2_eq hx0.ne']; unfold vA vB; ring
  have h : √(π*x) * |wave2 x| ≤ 3/2*(1/12) + 1415/1000 := by
    rw [← abs_of_nonneg (Real.sqrt_nonneg (π*x)),← abs_mul,e]
    refine (abs_sub _ _).trans (add_le_add ?_ (vA_amp hx))
    rw [abs_mul,abs_of_pos ht]
    exact mul_le_mul (vB_amp hx) ht' ht.le (by norm_num)
  rw [root_split] at h
  rw [le_div_iff₀ hr]
  nlinarith [root_pi_big,mul_nonneg (abs_nonneg (wave2 x)) hr.le]

end Sixteen
#print axioms Sixteen.wave_series
#print axioms Sixteen.J1_series
#print axioms Sixteen.wave_asymptotic
#print axioms Sixteen.J1_asymptotic
#print axioms Sixteen.wave2_deriv
#print axioms Sixteen.wave2_half
#print axioms Sixteen.wave2_amp
#print axioms Sixteen.wave_amp
