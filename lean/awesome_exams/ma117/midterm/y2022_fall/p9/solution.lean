module

public import awesome_exams.ma117.midterm.y2022_fall.p9.statement
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2022_fall.p9

open Filter Topology MeasureTheory

public section

private lemma inner_integral (f : ℝ → ℝ) (hf : Continuous f) (x : ℝ) :
    (∫ t in (0 : ℝ)..x, t * f (x ^ 2 - t ^ 2)) =
      (1 / 2) * (∫ u in (0 : ℝ)..(x ^ 2), f u) := by
  let G : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..s, f u
  let H : ℝ → ℝ := fun t => -(1 / 2 : ℝ) * G (x ^ 2 - t ^ 2)
  have hG : ∀ s : ℝ, HasDerivAt G (f s) s :=
    fun s => (hf.integral_hasStrictDerivAt (0 : ℝ) s).hasDerivAt
  have hquad : ∀ t : ℝ, HasDerivAt (fun s : ℝ => x ^ 2 - s ^ 2) (-2 * t) t := by
    intro t
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have h := hsq.const_sub (x ^ 2)
    convert h using 1
    ring
  have hH : ∀ t : ℝ, HasDerivAt H (t * f (x ^ 2 - t ^ 2)) t := by
    intro t
    have hcomp : HasDerivAt (fun s : ℝ => G (x ^ 2 - s ^ 2))
        (f (x ^ 2 - t ^ 2) * (-2 * t)) t := by
      have h := HasDerivAt.comp t (h := fun s : ℝ => x ^ 2 - s ^ 2)
        (hG (x ^ 2 - t ^ 2)) (hquad t)
      have hfun : (G ∘ fun s : ℝ => x ^ 2 - s ^ 2) =
          fun s : ℝ => G (x ^ 2 - s ^ 2) := by
        funext s
        rfl
      rw [hfun] at h
      exact h
    have hc := hcomp.const_mul (-(1 / 2 : ℝ))
    change HasDerivAt (fun s : ℝ => -(1 / 2 : ℝ) * G (x ^ 2 - s ^ 2))
      (t * f (x ^ 2 - t ^ 2)) t
    have hder : -(1 / 2 : ℝ) * (f (x ^ 2 - t ^ 2) * (-2 * t)) =
        t * f (x ^ 2 - t ^ 2) := by
      ring
    rw [hder] at hc
    exact hc
  have hcont_tf : Continuous (fun t : ℝ => t * f (x ^ 2 - t ^ 2)) := by
    apply Continuous.mul continuous_id
    exact hf.comp (by fun_prop : Continuous fun t : ℝ => x ^ 2 - t ^ 2)
  have hint : IntervalIntegrable (fun t : ℝ => t * f (x ^ 2 - t ^ 2)) volume 0 x :=
    hcont_tf.intervalIntegrable _ _
  have h_int := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := H) (f' := fun t : ℝ => t * f (x ^ 2 - t ^ 2))
    (a := (0 : ℝ)) (b := x) (fun t _ => hH t) hint
  have hHx : H x = 0 := by
    simp [H, G]
  have hH0 : H 0 = -(1 / 2 : ℝ) * G (x ^ 2) := by
    simp [H, G]
  rw [h_int, hHx, hH0]
  simp [G]

theorem p9 : p9_stmt := by
  unfold p9_stmt
  intro f x hf
  let G : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..s, f u
  have hF9_eq : F9 f = fun y : ℝ => (y / 2) * G (y ^ 2) := by
    funext y
    unfold F9
    have hcongr : (∫ t in (0 : ℝ)..y, y * t * f (y ^ 2 - t ^ 2)) =
        ∫ t in (0 : ℝ)..y, y * (t * f (y ^ 2 - t ^ 2)) := by
      apply intervalIntegral.integral_congr
      intro t _
      ring
    have hinner := inner_integral f hf y
    calc (∫ t in (0 : ℝ)..y, y * t * f (y ^ 2 - t ^ 2))
        = ∫ t in (0 : ℝ)..y, y * (t * f (y ^ 2 - t ^ 2)) := hcongr
      _ = y * ∫ t in (0 : ℝ)..y, t * f (y ^ 2 - t ^ 2) := by
          rw [intervalIntegral.integral_const_mul]
      _ = y * ((1 / 2) * ∫ u in (0 : ℝ)..(y ^ 2), f u) := by rw [hinner]
      _ = (y / 2) * G (y ^ 2) := by
          dsimp [G]
          ring
  have hxhalf : HasDerivAt (fun y : ℝ => y / 2) (1 / 2) x := by
    have h := (hasDerivAt_id' x).div_const 2
    simpa using h
  have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hGx : HasDerivAt G (f (x ^ 2)) (x ^ 2) :=
    (hf.integral_hasStrictDerivAt (0 : ℝ) (x ^ 2)).hasDerivAt
  have hGcomp : HasDerivAt (fun y : ℝ => G (y ^ 2)) (f (x ^ 2) * (2 * x)) x := by
    have h := HasDerivAt.comp x (h := fun y : ℝ => y ^ 2) hGx hsq
    have hfun : (G ∘ fun y : ℝ => y ^ 2) = fun y : ℝ => G (y ^ 2) := by
      funext y
      rfl
    rw [hfun] at h
    exact h
  have hprod : HasDerivAt (fun y : ℝ => (y / 2) * G (y ^ 2))
      ((1 / 2) * G (x ^ 2) + (x / 2) * (f (x ^ 2) * (2 * x))) x := by
    have h := hxhalf.mul hGcomp
    have hfun : ((fun y : ℝ => y / 2) * fun y : ℝ => G (y ^ 2)) =
        fun y : ℝ => (y / 2) * G (y ^ 2) := by
      funext y
      rw [Pi.mul_apply]
    rw [hfun] at h
    exact h
  have htarget : HasDerivAt (fun y : ℝ => (y / 2) * G (y ^ 2))
      ((1 / 2) * (∫ u in (0 : ℝ)..(x ^ 2), f u) + x ^ 2 * f (x ^ 2)) x := by
    convert hprod using 1
    dsimp [G]
    ring
  rw [hF9_eq]
  exact htarget

end

end awesome_exams.ma117.midterm.y2022_fall.p9
