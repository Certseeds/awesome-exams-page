module

public import awesome_exams.ma127.midterm.y2019_spring.p10.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2019_spring.p10

open Filter
open scoped Topology

@[expose] public section

private noncomputable def c10 (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * (Nat.centralBinom n : ℝ) / (4 : ℝ) ^ n

private lemma descPochhammer_succ_smeval_real (a : ℝ) (n : ℕ) :
    (descPochhammer ℤ (n + 1)).smeval a =
      (descPochhammer ℤ n).smeval a * (a - n) := by
  rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
    Polynomial.smeval_X, Polynomial.smeval_natCast]
  simp [nsmul_eq_mul, pow_one]

private lemma choose_succ_mul (a : ℝ) (n : ℕ) :
    (n + 1 : ℝ) * Ring.choose a (n + 1) = (a - n) * Ring.choose a n := by
  have h := descPochhammer_succ_smeval_real a n
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose a (n + 1)
  have h0 := Ring.descPochhammer_eq_factorial_smul_choose a n
  rw [h1, h0] at h
  have hfac : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have h2 : (n.factorial : ℝ) * ((n + 1 : ℝ) * Ring.choose a (n + 1)) =
      (n.factorial : ℝ) * ((a - n) * Ring.choose a n) := by
    have hh := h
    simp [nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul] at hh
    ring_nf at hh ⊢
    simpa [mul_comm, mul_left_comm, mul_assoc] using hh
  exact mul_left_cancel₀ hfac h2

private lemma c10_succ_mul (n : ℕ) :
    (n + 1 : ℝ) * c10 (n + 1) = (-1 / 2 - n) * c10 n := by
  unfold c10
  have hcb := Nat.succ_mul_centralBinom_succ n
  have hcbR : ((n : ℝ) + 1) * (Nat.centralBinom (n + 1) : ℝ) =
      2 * (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ) := by
    exact_mod_cast hcb
  have h4 : (4 : ℝ) ^ (n + 1) = 4 * (4 : ℝ) ^ n := by rw [pow_succ]; ring
  have hsign : (-1 : ℝ) ^ (n + 1) = -((-1 : ℝ) ^ n) := by rw [pow_succ]; ring
  rw [h4, hsign]
  have h4n : (4 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [h4n]
  rw [hcbR]
  ring

private lemma choose_neg_half_eq (n : ℕ) :
    Ring.choose (-1 / 2 : ℝ) n = c10 n := by
  induction n with
  | zero => simp [c10]
  | succ n ih =>
    have hc := choose_succ_mul (-1 / 2 : ℝ) n
    have hd := c10_succ_mul n
    have hne : (n + 1 : ℝ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hne
    rw [hc, ih]
    exact hd.symm

private lemma c10_abs_le_one (n : ℕ) : |c10 n| ≤ 1 := by
  unfold c10
  rw [abs_div, abs_mul, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (4 : ℝ) ^ n)]
  have h4 : |(-1 : ℝ)| = 1 := by norm_num
  rw [h4, one_pow, one_mul]
  have hcb : (Nat.centralBinom n : ℝ) ≤ (4 : ℝ) ^ n := by
    exact_mod_cast Nat.centralBinom_le_four_pow n
  have hC0 : 0 ≤ (Nat.centralBinom n : ℝ) := Nat.cast_nonneg _
  rw [div_le_one (by positivity), abs_of_nonneg hC0]
  exact hcb

private lemma term10_eq_c (z : ℝ) (n : ℕ) :
    term10 z n = c10 n / ((2 * n + 1 : ℕ) : ℝ) * z ^ (2 * n + 1) := by
  unfold term10 c10
  have h4 : (4 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have h2 : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [h4, h2]

private lemma binomial_hasSum (x : ℝ) (hx : |x| < 1) :
    HasSum (fun n : ℕ => c10 n * (x ^ 2) ^ n) ((1 + x ^ 2) ^ (-1 / 2 : ℝ)) := by
  have hx2 : |x ^ 2| < 1 := by
    rw [abs_pow]
    have h0 : |x| ^ 2 < 1 := by nlinarith [abs_nonneg x]
    simpa using h0
  have hball : x ^ 2 ∈ Metric.eball (0 : ℝ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball, Real.dist_eq]
    simpa [abs_of_nonneg (sq_nonneg x)] using hx2
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (-1 / 2 : ℝ))).hasSum hball
  have h' : HasSum (fun n : ℕ => Ring.choose (-1 / 2 : ℝ) n * (x ^ 2) ^ n)
      ((1 + x ^ 2) ^ (-1 / 2 : ℝ)) := by
    simpa [binomialSeries, FormalMultilinearSeries.coeff_ofScalars, mul_comm] using h
  refine h'.congr_fun (fun n => ?_)
  rw [choose_neg_half_eq n]

private lemma hasDerivAt_term10 (z : ℝ) (n : ℕ) :
    HasDerivAt (fun w : ℝ => term10 w n) (c10 n * z ^ (2 * n)) z := by
  have hpow := hasDerivAt_pow (2 * n + 1) z
  have h := hpow.const_mul (c10 n / ((2 * n + 1 : ℕ) : ℝ))
  convert h using 1
  · funext w
    rw [term10_eq_c]
  · have hnat : 2 * n + 1 - 1 = 2 * n := by omega
    have hcoef : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hnat]
    field_simp [hcoef]

private lemma term10_summable {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ => term10 x n) := by
  have hx2 : |x| ^ 2 < 1 := by nlinarith [abs_nonneg x]
  have hg : Summable (fun n : ℕ => |x| * (|x| ^ 2) ^ n) :=
    (summable_geometric_of_lt_one (sq_nonneg |x|) hx2).mul_left |x|
  have hbound : ∀ n : ℕ, ‖term10 x n‖ ≤ |x| * (|x| ^ 2) ^ n := by
    intro n
    have hdenpos : 0 < ((2 * n + 1 : ℕ) : ℝ) := by positivity
    have hden1 : 1 ≤ ((2 * n + 1 : ℕ) : ℝ) := by
      have : 1 ≤ 2 * n + 1 := by omega
      exact_mod_cast this
    have hpow_nonneg : 0 ≤ |x| ^ (2 * n + 1) := pow_nonneg (abs_nonneg x) _
    have hfrac : |c10 n| / ((2 * n + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one hdenpos]
      exact le_trans (c10_abs_le_one n) hden1
    have hpow_eq : |x| ^ (2 * n + 1) = |x| * (|x| ^ 2) ^ n := by
      rw [pow_succ, pow_mul]
      ring
    rw [term10_eq_c, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hdenpos, abs_pow]
    calc
      |c10 n| / ((2 * n + 1 : ℕ) : ℝ) * |x| ^ (2 * n + 1)
          ≤ 1 * |x| ^ (2 * n + 1) :=
        mul_le_mul_of_nonneg_right hfrac hpow_nonneg
      _ = |x| * (|x| ^ 2) ^ n := by rw [one_mul, hpow_eq]
  exact Summable.of_norm_bounded hg hbound

private lemma rpow_neg_half_eq (x : ℝ) :
    (1 + x ^ 2) ^ (-1 / 2 : ℝ) = (Real.sqrt (1 + x ^ 2))⁻¹ := by
  have hx : 0 ≤ 1 + x ^ 2 := by positivity
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
    Real.rpow_neg hx, ← Real.sqrt_eq_rpow]

private lemma hasDerivAt_S10 {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (fun z : ℝ => ∑' n : ℕ, term10 z n)
      ((1 + x ^ 2) ^ (-1 / 2 : ℝ)) x := by
  set r : ℝ := (|x| + 1) / 2 with hrdef
  have hr_pos : 0 < r := by rw [hrdef]; linarith [abs_nonneg x]
  have hr_nonneg : 0 ≤ r := le_of_lt hr_pos
  have hx_lt_r : |x| < r := by rw [hrdef]; linarith
  have hr_lt_one : r < 1 := by rw [hrdef]; linarith
  have hr_sq_lt : r ^ 2 < 1 := by nlinarith [hr_nonneg, hr_lt_one]
  have hu : Summable (fun n : ℕ => (r ^ 2) ^ n) :=
    summable_geometric_of_lt_one (sq_nonneg r) hr_sq_lt
  have hg : ∀ n : ℕ, ∀ z ∈ Set.Ioo (-r) r,
      HasDerivAt (fun w : ℝ => term10 w n) (c10 n * z ^ (2 * n)) z :=
    fun n z _ => hasDerivAt_term10 z n
  have hg' : ∀ n : ℕ, ∀ z ∈ Set.Ioo (-r) r,
      ‖c10 n * z ^ (2 * n)‖ ≤ (r ^ 2) ^ n := by
    intro n z hz
    have hzabs : |z| < r := by
      rw [abs_lt]
      constructor <;> linarith [hz.1, hz.2]
    have hznonneg : 0 ≤ |z| ^ (2 * n) := pow_nonneg (abs_nonneg z) _
    have hzpow : |z| ^ (2 * n) ≤ r ^ (2 * n) :=
      pow_le_pow_left₀ (abs_nonneg z) (le_of_lt hzabs) _
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc
      |c10 n| * |z| ^ (2 * n) ≤ 1 * r ^ (2 * n) :=
        mul_le_mul (c10_abs_le_one n) hzpow hznonneg (by norm_num)
      _ = r ^ (2 * n) := one_mul _
      _ = (r ^ 2) ^ n := pow_mul r 2 n
  have hbase : Summable (fun n : ℕ => term10 0 n) := by
    have hzero : (fun n : ℕ => term10 0 n) = fun _ : ℕ => (0 : ℝ) := by
      funext n
      unfold term10
      simp [zero_pow (show 2 * n + 1 ≠ 0 by omega)]
    rw [hzero]
    exact summable_zero
  have hxmem : x ∈ Set.Ioo (-r) r := by
    have habs := abs_lt.mp hx_lt_r
    constructor <;> linarith
  have hzero_mem : (0 : ℝ) ∈ Set.Ioo (-r) r := by
    constructor <;> linarith
  have h := hasDerivAt_tsum_of_isPreconnected
    (u := fun n : ℕ => (r ^ 2) ^ n)
    (g := fun n z => term10 z n)
    (g' := fun n z => c10 n * z ^ (2 * n))
    (t := Set.Ioo (-r) r) (y₀ := (0 : ℝ)) (y := x)
    hu isOpen_Ioo isPreconnected_Ioo hg hg' hzero_mem hbase hxmem
  have hbin := binomial_hasSum x hx
  have hbin' : HasSum (fun n : ℕ => c10 n * x ^ (2 * n))
      ((1 + x ^ 2) ^ (-1 / 2 : ℝ)) := by
    refine hbin.congr_fun (fun n => ?_)
    rw [pow_mul]
  have hderiv_tsum : (∑' n : ℕ, c10 n * x ^ (2 * n)) =
      (1 + x ^ 2) ^ (-1 / 2 : ℝ) := hbin'.tsum_eq
  simpa [hderiv_tsum] using h

private lemma f10_eq_arsinh (x : ℝ) : f10 x = Real.arsinh x := by
  unfold f10 Real.arsinh
  congr 2
  rw [show x ^ 2 + 1 = 1 + x ^ 2 by ring]

private lemma f10_hasDerivAt (x : ℝ) :
    HasDerivAt f10 ((1 + x ^ 2) ^ (-1 / 2 : ℝ)) x := by
  have h := Real.hasDerivAt_arsinh x
  rw [show f10 = Real.arsinh from funext f10_eq_arsinh]
  rw [rpow_neg_half_eq]
  exact h

private lemma S10_zero : (∑' n : ℕ, term10 0 n) = 0 := by
  have hzero : (fun n : ℕ => term10 0 n) = fun _ : ℕ => (0 : ℝ) := by
    funext n
    unfold term10
    simp [zero_pow (show 2 * n + 1 ≠ 0 by omega)]
  rw [hzero]
  exact tsum_zero

private lemma S10_eq_f10 {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ, term10 x n) = f10 x := by
  let S : ℝ → ℝ := fun z => ∑' n : ℕ, term10 z n
  have hSdiff : DifferentiableOn ℝ S (Set.Ioo (-1 : ℝ) 1) := by
    intro x hxmem
    have hxabs : |x| < 1 := by
      rw [Set.mem_Ioo] at hxmem
      rw [abs_lt]
      constructor <;> linarith [hxmem.1, hxmem.2]
    exact (hasDerivAt_S10 hxabs).differentiableAt.differentiableWithinAt
  have hfdiff : DifferentiableOn ℝ f10 (Set.Ioo (-1 : ℝ) 1) := by
    intro x _
    exact (f10_hasDerivAt x).differentiableAt.differentiableWithinAt
  have hderiv : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, deriv S x = deriv f10 x := by
    intro x hxmem
    have hxabs : |x| < 1 := by
      rw [Set.mem_Ioo] at hxmem
      rw [abs_lt]
      constructor <;> linarith [hxmem.1, hxmem.2]
    rw [(hasDerivAt_S10 hxabs).deriv, (f10_hasDerivAt x).deriv]
  have hpoint : S 0 = f10 0 := by
    change (∑' n : ℕ, term10 0 n) = f10 0
    rw [S10_zero, f10_eq_arsinh 0, Real.arsinh_zero]
  have heq : Set.EqOn S f10 (Set.Ioo (-1 : ℝ) 1) :=
    isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo hSdiff hfdiff hderiv
      (show (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 by norm_num) hpoint
  have hxmem : x ∈ Set.Ioo (-1 : ℝ) 1 := by
    rw [abs_lt] at hx
    constructor <;> linarith [hx.1, hx.2]
  exact heq hxmem

theorem p10 : p10_stmt := by
  unfold p10_stmt
  intro x hx
  have hsummable : Summable (fun n : ℕ => term10 x n) := term10_summable hx
  have hhas : HasSum (fun n : ℕ => term10 x n) (∑' n : ℕ, term10 x n) :=
    hsummable.hasSum
  rw [S10_eq_f10 hx] at hhas
  exact hhas

end

end awesome_exams.ma127.midterm.y2019_spring.p10
