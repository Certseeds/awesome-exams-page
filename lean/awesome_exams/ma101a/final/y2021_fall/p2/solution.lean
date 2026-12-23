module

public import awesome_exams.ma101a.final.y2021_fall.p2.statement
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.final.y2021_fall.p2

open MeasureTheory
open scoped intervalIntegral

public section

theorem p2_a : p2_a_stmt := by
  unfold p2_a_stmt
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun y : ℝ => -(y * Real.cos y) + Real.sin y) (x * Real.sin x) x := by
    intro x _
    have hlin : HasDerivAt (fun y : ℝ => y * Real.cos y) (Real.cos x - x * Real.sin x) x := by
      convert (hasDerivAt_id' x).mul (Real.hasDerivAt_cos x) using 1
      ring
    have h := hlin.neg.add (Real.hasDerivAt_sin x)
    convert h using 1
    ring
  have hint : IntervalIntegrable (fun x : ℝ => x * Real.sin x) volume (0 : ℝ) Real.pi :=
    (continuous_id.mul Real.continuous_sin).intervalIntegrable (0 : ℝ) Real.pi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [Real.cos_pi, Real.sin_pi]

theorem p2_b : p2_b_stmt := by
  unfold p2_b_stmt
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 2,
      HasDerivAt (fun y : ℝ => y ^ 2 / 2 - (1 / 2) * Real.log (1 + y ^ 2))
        (x ^ 3 / (1 + x ^ 2)) x := by
    intro x _
    have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      convert hasDerivAt_pow 2 x using 1
      ring
    have hterm1 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
      convert hsq.div_const 2 using 1
      ring
    have hbase : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x := by
      convert (hasDerivAt_const x (1 : ℝ)).add hsq using 1
      ring
    have hlog : HasDerivAt (fun y : ℝ => (1 / 2) * Real.log (1 + y ^ 2))
        ((1 / 2) * ((2 * x) / (1 + x ^ 2))) x := by
      convert (hbase.log (by positivity : 1 + x ^ 2 ≠ 0)).const_mul (1 / 2 : ℝ) using 1
    have h := hterm1.sub hlog
    convert h using 1
    have hpos : 1 + x ^ 2 ≠ 0 := by positivity
    field_simp [hpos]
    ring
  have hcont : Continuous (fun x : ℝ => x ^ 3 / (1 + x ^ 2)) := by
    apply Continuous.div (f := fun x : ℝ => x ^ 3) (g := fun x : ℝ => 1 + x ^ 2)
    · exact continuous_id.pow 3
    · exact continuous_const.add (continuous_id.pow 2)
    · intro x
      positivity
  have hint : IntervalIntegrable (fun x : ℝ => x ^ 3 / (1 + x ^ 2)) volume (0 : ℝ) 2 :=
    hcont.intervalIntegrable (0 : ℝ) 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num

/-- 2-c 证明用辅助原函数族，按分部积分递推定义。 -/
private noncomputable def F : ℕ → ℝ → ℝ
  | 0, x => x
  | 1, x => -Real.cos x
  | n + 2, x =>
      -(Real.sin x) ^ (n + 1) * Real.cos x / ((n : ℝ) + 2) +
        ((n : ℝ) + 1) / ((n : ℝ) + 2) * F n x

private lemma hasDerivAt_F (n : ℕ) (x : ℝ) : HasDerivAt (F n) (Real.sin x ^ n) x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      simp only [F, pow_zero]
      exact hasDerivAt_id' x
    | 1 =>
      simp only [F, pow_one]
      convert (Real.hasDerivAt_cos x).neg using 1
      ring
    | k + 2 =>
      have ihk := ih k (by omega)
      have hsinpow : HasDerivAt (fun t : ℝ => Real.sin t ^ (k + 1))
          (((k : ℝ) + 1) * Real.sin x ^ k * Real.cos x) x := by
        convert (Real.hasDerivAt_sin x).pow (k + 1) using 1
        push_cast
        ring
      have hcos : HasDerivAt Real.cos (-Real.sin x) x := Real.hasDerivAt_cos x
      have hprod : HasDerivAt (fun t : ℝ => Real.sin t ^ (k + 1) * Real.cos t)
          (((k : ℝ) + 1) * Real.sin x ^ k * Real.cos x * Real.cos x +
            Real.sin x ^ (k + 1) * (-Real.sin x)) x := by
        convert hsinpow.mul hcos using 1
      have hfirst : HasDerivAt
          (fun t : ℝ => -(Real.sin t ^ (k + 1)) * Real.cos t / ((k : ℝ) + 2))
          ((-(((k : ℝ) + 1) * Real.sin x ^ k * Real.cos x * Real.cos x +
            Real.sin x ^ (k + 1) * (-Real.sin x))) / ((k : ℝ) + 2)) x := by
        convert hprod.neg.div_const ((k : ℝ) + 2) using 1
        ext t
        simp
      have hsecond : HasDerivAt
          (fun t : ℝ => ((k : ℝ) + 1) / ((k : ℝ) + 2) * F k t)
          (((k : ℝ) + 1) / ((k : ℝ) + 2) * Real.sin x ^ k) x := by
        convert ihk.const_mul (((k : ℝ) + 1) / ((k : ℝ) + 2)) using 1
      have hsum := hfirst.add hsecond
      have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
      simp only [F]
      convert hsum using 1
      field_simp [hk2]
      rw [pow_add (Real.sin x) k 2, pow_add (Real.sin x) k 1]
      have hcos2 : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by
        have hsc := Real.sin_sq_add_cos_sq x
        linarith
      rw [hcos2]
      ring

private lemma F_sub_step (n : ℕ) :
    F (n + 2) (2 * Real.pi) - F (n + 2) 0 =
      ((n : ℝ) + 1) / ((n : ℝ) + 2) * (F n (2 * Real.pi) - F n 0) := by
  simp only [F, Real.sin_two_pi, Real.sin_zero, zero_pow (Nat.succ_ne_zero n)]
  ring

theorem p2_c : p2_c_stmt := by
  have hint : ∀ n : ℕ,
      ∫ x in (0 : ℝ)..(2 * Real.pi), Real.sin x ^ n = F n (2 * Real.pi) - F n 0 := fun n =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_F n x)
      ((Real.continuous_sin.pow n).intervalIntegrable _ _)
  constructor
  · intro k
    rw [hint]
    induction k with
    | zero =>
      simp [F, Real.cos_two_pi, Real.cos_zero]
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, F_sub_step, ih, mul_zero]
  · intro k
    rw [hint]
    induction k with
    | zero =>
      simp [F]
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, F_sub_step, ih]
      have hf1 : ((2 * k + 2).factorial : ℝ) =
          (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ) := by
        have : (2 * k + 2).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
          rw [show 2 * k + 2 = (2 * k + 1) + 1 by ring, Nat.factorial_succ,
            Nat.factorial_succ]
          ring
        exact_mod_cast this
      have hf2 : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
        have : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
        exact_mod_cast this
      rw [hf1, hf2, pow_succ (4 : ℝ) k]
      have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have h4k : (4 : ℝ) ^ k ≠ 0 := by positivity
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hk2 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
      field_simp [hkf, h4k, hk1, hk2]
      push_cast
      ring

theorem p2 : p2_stmt := ⟨p2_a, p2_b, p2_c⟩

end

end awesome_exams.ma101a.final.y2021_fall.p2
