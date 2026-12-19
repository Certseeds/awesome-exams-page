module

public import awesome_exams.ma101a.final.y2023_fall.p3.statement
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.final.y2023_fall.p3

open MeasureTheory Filter Set
open scoped Topology Interval

public section

/-! # 第 3 题解答 -/

lemma p3_1_proof :
    ∀ (a : ℝ) (y : ℝ → ℝ) (x dy : ℝ),
      0 < a → (∀ᶠ t in 𝓝 x, rel a t (y t)) → HasDerivAt y dy x →
        (y x) ^ 2 - a * x ≠ 0 →
        dy = (a * y x - x ^ 2) / ((y x) ^ 2 - a * x) := by
  intro a y x dy ha hrel hderiv hden
  let H : ℝ → ℝ := fun t => t ^ 3 + (y t) ^ 3 - 3 * a * t * (y t)
  let d : ℝ := 3 * x ^ 2 + 3 * (y x) ^ 2 * dy - 3 * a * (y x + x * dy)
  have ht3 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by
    simpa using (hasDerivAt_pow 3 x)
  have hy3 : HasDerivAt (fun t : ℝ => (y t) ^ 3) (3 * (y x) ^ 2 * dy) x := by
    have h := hderiv.pow 3
    have hfun : (fun t : ℝ => (y t) ^ 3) = y ^ 3 := by
      ext t; rfl
    rw [hfun]
    convert h using 1
  have hprod : HasDerivAt (fun t : ℝ => t * y t) (y x + x * dy) x := by
    have h := (hasDerivAt_id x).mul hderiv
    convert h using 1
    · ext t; simp [Pi.mul_apply]
    · simp [id_eq, mul_comm]
  have hcross : HasDerivAt (fun t : ℝ => 3 * a * (t * y t))
      (3 * a * (y x + x * dy)) x := by
    have := hprod.const_mul (3 * a)
    simpa [mul_assoc] using this
  have hHderiv : HasDerivAt H d x := by
    have h1 := (ht3.add hy3).sub hcross
    have hfun : H = fun t : ℝ => t ^ 3 + (y t) ^ 3 - 3 * a * (t * y t) := by
      ext t; unfold H; ring
    rw [hfun]
    convert h1 using 1
  have hconst : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x := hasDerivAt_const x 0
  have hzero : HasDerivAt H 0 x := by
    refine hconst.congr_of_eventuallyEq ?_
    filter_upwards [hrel] with t ht
    exact ht
  have hd0 : d = 0 := by
    have h1 := hHderiv.deriv
    have h2 := hzero.deriv
    rw [h1] at h2
    exact h2
  have hfactor : d = 3 * (((y x) ^ 2 - a * x) * dy - (a * y x - x ^ 2)) := by
    unfold d
    ring
  have hkey : ((y x) ^ 2 - a * x) * dy - (a * y x - x ^ 2) = 0 := by
    rw [hfactor] at hd0
    nlinarith
  have hmul : ((y x) ^ 2 - a * x) * dy = a * y x - x ^ 2 := by linarith
  rw [eq_div_iff hden]
  rw [mul_comm]
  exact hmul

lemma p3_2_proof :
    ∀ x : ℝ, HasDerivAt f
      (Real.log (1 + (x + 1) ^ 2) - Real.log (1 + x ^ 2)) x := by
  let g : ℝ → ℝ := fun t => Real.log (1 + t ^ 2)
  have hgcont : Continuous g := by
    apply Continuous.log
    · fun_prop
    · intro t
      nlinarith [sq_nonneg t]
  have hG : ∀ u : ℝ,
      HasDerivAt (fun v : ℝ => ∫ t in (0 : ℝ)..v, g t) (g u) u := by
    intro u
    exact (hgcont.integral_hasStrictDerivAt 0 u).hasDerivAt
  have hf_eq : f = fun x : ℝ =>
      (∫ t in (0 : ℝ)..(x + 1), g t) - ∫ t in (0 : ℝ)..x, g t := by
    ext x
    have hint0x : IntervalIntegrable g volume (0 : ℝ) x :=
      hgcont.intervalIntegrable _ _
    have hintxx1 : IntervalIntegrable g volume x (x + 1) :=
      hgcont.intervalIntegrable _ _
    have hadd := intervalIntegral.integral_add_adjacent_intervals hint0x hintxx1
    have hft : f x = ∫ t in x..(x + 1), g t := by
      unfold f g
      rfl
    rw [hft]
    linarith
  intro x
  rw [hf_eq]
  have hx1 : HasDerivAt (fun y : ℝ => y + 1) 1 x := by
    simpa using (hasDerivAt_id x).add_const 1
  have hcomp : HasDerivAt (fun y : ℝ => ∫ t in (0 : ℝ)..(y + 1), g t)
      (g (x + 1)) x := by
    have h := (hG (x + 1)).comp x hx1
    simpa [Function.comp_def] using h
  have hsub := hcomp.sub (hG x)
  convert hsub using 1

theorem p3_1 : p3_1_stmt := p3_1_proof

theorem p3_2 : p3_2_stmt := p3_2_proof

theorem p3 : p3_stmt := ⟨p3_1, p3_2⟩

end

end awesome_exams.ma101a.final.y2023_fall.p3
