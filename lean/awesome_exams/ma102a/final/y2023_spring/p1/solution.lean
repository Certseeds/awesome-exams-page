module

public import awesome_exams.ma102a.final.y2023_spring.p1.statement
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.final.y2023_spring.p1

open MeasureTheory Filter Set
open scoped Topology Interval

public section

/-! # 第 1 题解答 -/

private lemma r11Tangent_apply0 (a b t : ℝ) :
    r11Tangent a b t 0 = -a * Real.sin t := by
  unfold r11Tangent r11
  change deriv (fun s : ℝ => a * Real.cos s) t = -a * Real.sin t
  rw [((Real.hasDerivAt_cos t).const_mul a).deriv]
  ring

private lemma r11Tangent_apply1 (a b t : ℝ) :
    r11Tangent a b t 1 = a * Real.cos t := by
  unfold r11Tangent r11
  change deriv (fun s : ℝ => a * Real.sin s) t = a * Real.cos t
  rw [((Real.hasDerivAt_sin t).const_mul a).deriv]

private lemma r11Tangent_apply2 (a b t : ℝ) :
    r11Tangent a b t 2 = b := by
  unfold r11Tangent r11
  change deriv (fun s : ℝ => b * s) t = b
  simp

private lemma r11Tangent_eq_vec (a b t : ℝ) :
    r11Tangent a b t =
      ![-a * Real.sin t, a * Real.cos t, b] := by
  funext i
  fin_cases i
  · simpa using r11Tangent_apply0 a b t
  · simpa using r11Tangent_apply1 a b t
  · simpa using r11Tangent_apply2 a b t

private lemma dirDeriv_f11 (p u : P3) :
    dirDeriv f11 p u =
      (3 * (p 0) ^ 2 * p 1 + (p 1) ^ 3) * u 0 +
        ((p 0) ^ 3 + 3 * p 0 * (p 1) ^ 2) * u 1 +
          (2 * p 2) * u 2 := by
  unfold dirDeriv
  have hx : HasDerivAt (fun s : ℝ => p 0 + s * u 0) (u 0) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => s * u 0) (u 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u 0))
    simpa using h1.const_add (p 0)
  have hy : HasDerivAt (fun s : ℝ => p 1 + s * u 1) (u 1) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => s * u 1) (u 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u 1))
    simpa using h1.const_add (p 1)
  have hz : HasDerivAt (fun s : ℝ => p 2 + s * u 2) (u 2) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => s * u 2) (u 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u 2))
    simpa using h1.const_add (p 2)
  have hx3 : HasDerivAt (fun s : ℝ => (p 0 + s * u 0) ^ 3)
      (3 * (p 0) ^ 2 * u 0) 0 := by
    convert hx.pow 3 using 1
    ring
  have hy3 : HasDerivAt (fun s : ℝ => (p 1 + s * u 1) ^ 3)
      (3 * (p 1) ^ 2 * u 1) 0 := by
    convert hy.pow 3 using 1
    ring
  have h1 : HasDerivAt
      (fun s : ℝ => (p 0 + s * u 0) ^ 3 * (p 1 + s * u 1))
      ((3 * (p 0) ^ 2 * u 0) * p 1 + (p 0) ^ 3 * u 1) 0 := by
    have h := hx3.mul hy
    convert h using 1
    ring
  have h2 : HasDerivAt
      (fun s : ℝ => (p 0 + s * u 0) * (p 1 + s * u 1) ^ 3)
      (u 0 * (p 1) ^ 3 + p 0 * (3 * (p 1) ^ 2 * u 1)) 0 := by
    have h := hx.mul hy3
    convert h using 1
    ring
  have h3 : HasDerivAt (fun s : ℝ => (p 2 + s * u 2) ^ 2)
      (2 * p 2 * u 2) 0 := by
    convert hz.pow 2 using 1
    ring
  have hsum := (h1.add h2).add h3
  have htarget : (fun s : ℝ => f11 (p + s • u))
      = fun s : ℝ =>
          (p 0 + s * u 0) ^ 3 * (p 1 + s * u 1) +
            (p 0 + s * u 0) * (p 1 + s * u 1) ^ 3 +
              (p 2 + s * u 2) ^ 2 := by
    ext s
    simp [f11, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_assoc]
  rw [htarget]
  have hd : deriv (fun s : ℝ =>
      (p 0 + s * u 0) ^ 3 * (p 1 + s * u 1) +
        (p 0 + s * u 0) * (p 1 + s * u 1) ^ 3 +
          (p 2 + s * u 2) ^ 2) 0 =
      ((3 * (p 0) ^ 2 * u 0) * p 1 + (p 0) ^ 3 * u 1) +
        (u 0 * (p 1) ^ 3 + p 0 * (3 * (p 1) ^ 2 * u 1)) +
          (2 * p 2 * u 2) := by
    have htmp := hsum.deriv
    convert htmp using 1
  rw [hd]
  ring

private lemma norm3_r11Tangent_pi_div_four (a b : ℝ) :
    norm3 (r11Tangent a b (Real.pi / 4)) = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [r11Tangent_eq_vec]
  unfold norm3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have hcos : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hsin : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [hcos, hsin]
  congr 1
  field_simp
  nlinarith [hsq2]

private lemma dirDeriv_f11_pi_div_four (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    dirDeriv f11 (r11 a b (Real.pi / 4))
      (unitVector (r11Tangent a b (Real.pi / 4))) =
      Real.pi * b ^ 2 / (2 * Real.sqrt (a ^ 2 + b ^ 2)) := by
  set t : ℝ := Real.pi / 4 with ht
  set r : ℝ := Real.sqrt (a ^ 2 + b ^ 2) with hr
  have hrpos : 0 < r := by
    have ha2 : 0 < a ^ 2 := pow_pos ha 2
    have hb2 : 0 < b ^ 2 := pow_pos hb 2
    rw [hr]
    apply Real.sqrt_pos.mpr
    nlinarith [ha2, hb2]
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcos : Real.cos t = Real.sqrt 2 / 2 := by
    rw [ht]; exact Real.cos_pi_div_four
  have hsin : Real.sin t = Real.sqrt 2 / 2 := by
    rw [ht]; exact Real.sin_pi_div_four
  have hpt : r11 a b t = ![a * (Real.sqrt 2 / 2), a * (Real.sqrt 2 / 2), b * t] := by
    unfold r11
    rw [hcos, hsin]
  have htan : r11Tangent a b t =
      ![-a * (Real.sqrt 2 / 2), a * (Real.sqrt 2 / 2), b] := by
    rw [ht, r11Tangent_eq_vec, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have hnorm : norm3 (r11Tangent a b t) = r := by
    rw [ht, hr]; exact norm3_r11Tangent_pi_div_four a b
  have hunit : unitVector (r11Tangent a b t) =
      ![-a * (Real.sqrt 2 / 2) / r, a * (Real.sqrt 2 / 2) / r, b / r] := by
    unfold unitVector
    rw [hnorm, htan]
    funext i
    fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul] <;> ring
  rw [dirDeriv_f11]
  rw [hpt, hunit]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have hr2 : r ^ 2 = a ^ 2 + b ^ 2 := by
    rw [hr]; exact Real.sq_sqrt (by nlinarith [sq_nonneg a, sq_nonneg b, ha, hb])
  field_simp [hrpos.ne']
  ring_nf
  rw [ht]
  ring_nf

theorem p1_1 : p1_1_stmt := by
  intro a b ha hb
  exact dirDeriv_f11_pi_div_four a b ha hb

private lemma deriv_x12 (a t : ℝ) :
    deriv (fun s : ℝ => x12 a s) t = a * t * Real.cos t := by
  unfold x12
  have hid : HasDerivAt (fun s : ℝ => s) (1 : ℝ) t := hasDerivAt_id t
  have hcos := Real.hasDerivAt_cos t
  have hsin := Real.hasDerivAt_sin t
  have hmul : HasDerivAt (fun s : ℝ => s * Real.sin s)
      (1 * Real.sin t + t * Real.cos t) t := hid.mul hsin
  have hsum : HasDerivAt (fun s : ℝ => Real.cos s + s * Real.sin s)
      (-Real.sin t + (1 * Real.sin t + t * Real.cos t)) t := hcos.add hmul
  have h := hsum.const_mul a
  rw [h.deriv]
  ring

private lemma deriv_y12 (a t : ℝ) :
    deriv (fun s : ℝ => y12 a s) t = a * t * Real.sin t := by
  unfold y12
  have hid : HasDerivAt (fun s : ℝ => s) (1 : ℝ) t := hasDerivAt_id t
  have hcos := Real.hasDerivAt_cos t
  have hsin := Real.hasDerivAt_sin t
  have hmul : HasDerivAt (fun s : ℝ => s * Real.cos s)
      (1 * Real.cos t + t * (-Real.sin t)) t := hid.mul hcos
  have hsub : HasDerivAt (fun s : ℝ => Real.sin s - s * Real.cos s)
      (Real.cos t - (1 * Real.cos t + t * (-Real.sin t))) t := hsin.sub hmul
  have h := hsub.const_mul a
  rw [h.deriv]
  ring

private lemma speed12_eq (a t : ℝ) (ha : 0 < a) (ht : 0 ≤ t) :
    speed12 a t = a * t := by
  unfold speed12
  rw [deriv_x12, deriv_y12]
  have hsum : (a * t * Real.cos t) ^ 2 + (a * t * Real.sin t) ^ 2 = (a * t) ^ 2 := by
    have htrig : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
    nlinarith [htrig]
  rw [hsum]
  exact Real.sqrt_sq (by nlinarith [ha, ht])

private lemma sqrt_x12_y12_eq (a t : ℝ) (ha : 0 < a) :
    Real.sqrt ((x12 a t) ^ 2 + (y12 a t) ^ 2) =
      a * Real.sqrt (1 + t ^ 2) := by
  unfold x12 y12
  have htrig : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
  have hinside : (a * (Real.cos t + t * Real.sin t)) ^ 2 +
      (a * (Real.sin t - t * Real.cos t)) ^ 2 =
      a ^ 2 * (1 + t ^ 2) := by
    linear_combination (a ^ 2 * (1 + t ^ 2)) * htrig
  rw [hinside, Real.sqrt_mul (sq_nonneg a)]
  have hsqrt_a2 : Real.sqrt (a ^ 2) = a := by
    rw [show a ^ 2 = a * a by ring, Real.sqrt_mul_self_eq_abs, abs_of_pos ha]
  rw [hsqrt_a2]

private lemma hasDerivAt_antideriv12 (u : ℝ) :
    HasDerivAt (fun x : ℝ => (1 / 3 : ℝ) * (1 + x ^ 2) ^ (3 / 2 : ℝ))
      (u * Real.sqrt (1 + u ^ 2)) u := by
  have hbase : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * u) u := by
    have h := (hasDerivAt_pow 2 u).const_add 1
    convert h using 1
    ring
  have hpos : 0 < 1 + u ^ 2 := by nlinarith [sq_nonneg u]
  have hrpow : HasDerivAt (fun x : ℝ => (1 + x ^ 2) ^ (3 / 2 : ℝ))
      ((2 * u) * (3 / 2 : ℝ) * (1 + u ^ 2) ^ ((3 / 2 : ℝ) - 1)) u :=
    hbase.rpow_const (Or.inl (by linarith))
  have h := hrpow.const_mul (1 / 3 : ℝ)
  convert h using 1
  · have hexp : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
    rw [hexp, ← Real.sqrt_eq_rpow]
    field_simp

private lemma lineIntegral12_eq (a : ℝ) (ha : 0 < a) :
    lineIntegral12 a =
      a ^ 2 / 3 * ((1 + (2 * Real.pi) ^ 2) ^ (3 / 2 : ℝ) - 1) := by
  unfold lineIntegral12
  have hcongr : ∀ t ∈ Set.Ioo (0 : ℝ) (2 * Real.pi),
      Real.sqrt ((x12 a t) ^ 2 + (y12 a t) ^ 2) * speed12 a t =
        a ^ 2 * (t * Real.sqrt (1 + t ^ 2)) := by
    intro t ht
    rw [sqrt_x12_y12_eq a t ha, speed12_eq a t ha (le_of_lt ht.1)]
    ring
  rw [intervalIntegral.integral_congr_Ioo_of_le (by positivity) hcongr]
  rw [intervalIntegral.integral_const_mul]
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun x : ℝ => (1 / 3 : ℝ) * (1 + x ^ 2) ^ (3 / 2 : ℝ))
        (u * Real.sqrt (1 + u ^ 2)) u :=
    fun u _ => hasDerivAt_antideriv12 u
  have hcont : Continuous fun u : ℝ => u * Real.sqrt (1 + u ^ 2) := by fun_prop
  have hint : IntervalIntegrable (fun u : ℝ => u * Real.sqrt (1 + u ^ 2))
      volume 0 (2 * Real.pi) := hcont.intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num
  ring

theorem p1_2 : p1_2_stmt := by
  intro a ha
  exact lineIntegral12_eq a ha

theorem p1 : p1_stmt := ⟨p1_1, p1_2⟩

end

end awesome_exams.ma102a.final.y2023_spring.p1
