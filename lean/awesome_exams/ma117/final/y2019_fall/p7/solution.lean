module

public import awesome_exams.ma117.final.y2019_fall.p7.statement
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2019_fall.p7

open Filter
open scoped Topology

public section

private lemma hasTangentSlopeAt_of_param {a b u₀ : ℝ}
    (hu0_sq : u₀ ^ 2 = 2 / 3)
    (ha : a = (u₀ ^ 3 - u₀) / 2)
    (hb : b = a + u₀) :
    HasTangentSlopeAt a b 3 := by
  let h : ℝ → ℝ := fun u => (u ^ 3 - u) / 2
  have hhu0 : h u₀ = a := ha.symm
  have hh_strict : HasStrictDerivAt h (1 / 2 : ℝ) u₀ := by
    have h1 : HasStrictDerivAt (fun u : ℝ => u ^ 3) (3 * u₀ ^ 2) u₀ := by
      have hp := hasStrictDerivAt_pow 3 u₀
      simpa using hp
    have h2 : HasStrictDerivAt (fun u : ℝ => u ^ 3 - u) (3 * u₀ ^ 2 - 1) u₀ :=
      h1.sub (hasStrictDerivAt_id u₀)
    have h3 : HasStrictDerivAt h ((3 * u₀ ^ 2 - 1) / 2) u₀ := by
      have hm := h2.mul_const (1 / 2 : ℝ)
      convert hm using 1
      · funext u
        simp only [h]
        ring
      · ring
    have hd : (3 * u₀ ^ 2 - 1) / 2 = (1 / 2 : ℝ) := by linarith
    rwa [hd] at h3
  have hne : (1 / 2 : ℝ) ≠ 0 := by norm_num
  let u : ℝ → ℝ := hh_strict.localInverse h (1 / 2 : ℝ) u₀ hne
  have hu_at : u a = u₀ := by
    rw [← hhu0]
    exact (hh_strict.eventually_left_inverse hne).self_of_nhds
  have hu_right : ∀ᶠ x in 𝓝 a, h (u x) = x := by
    rw [← hhu0]
    exact hh_strict.eventually_right_inverse hne
  have hu_deriv : HasDerivAt u 2 a := by
    have hs : HasStrictDerivAt u (1 / 2 : ℝ)⁻¹ (h u₀) :=
      hh_strict.to_localInverse hne
    rw [hhu0] at hs
    have hd : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
    rw [hd] at hs
    exact hs.hasDerivAt
  refine ⟨fun x => x + u x, ?_, ?_, ?_⟩
  · simp [hu_at, hb]
  · filter_upwards [hu_right] with x hx
    unfold onCurve
    have hux : (u x ^ 3 - u x) / 2 = x := hx
    linarith
  · have hsum := (hasDerivAt_id a).add hu_deriv
    convert hsum using 1
    · funext x
      rfl
    · norm_num

theorem p7 : p7_stmt := by
  intro a b
  constructor
  · rintro ⟨y, hya, hcurve, hderiv⟩
    have hc : (b - a) ^ 3 = b + a := by
      have h0 : onCurve a (y a) := hcurve.self_of_nhds
      simpa [onCurve, hya] using h0
    have hF_zero : (fun x : ℝ => (y x - x) ^ 3 - (y x + x)) =ᶠ[𝓝 a] fun _ => (0 : ℝ) := by
      filter_upwards [hcurve] with x hx
      unfold onCurve at hx
      linarith
    have hF_deriv0 : HasDerivAt (fun x : ℝ => (y x - x) ^ 3 - (y x + x)) 0 a :=
      (hasDerivAt_const a (0 : ℝ)).congr_of_eventuallyEq hF_zero
    have hF_deriv : HasDerivAt (fun x : ℝ => (y x - x) ^ 3 - (y x + x))
        (3 * (b - a) ^ 2 * (3 - 1) - (3 + 1)) a := by
      have hsub : HasDerivAt (fun x : ℝ => y x - x) (3 - 1) a :=
        hderiv.sub (hasDerivAt_id a)
      have hpow : HasDerivAt (fun x : ℝ => (y x - x) ^ 3)
          (3 * (y a - a) ^ 2 * (3 - 1)) a := by
        convert hsub.pow 3 using 1
      have hadd : HasDerivAt (fun x : ℝ => y x + x) (3 + 1) a :=
        hderiv.add (hasDerivAt_id a)
      have htot := hpow.sub hadd
      convert htot using 1
      rw [hya]
    have hs : 3 * (b - a) ^ 2 * (3 - 1) - (3 + 1) = 0 :=
      hF_deriv.unique hF_deriv0
    have hd2 : (b - a) ^ 2 = 2 / 3 := by linarith
    have hd3 : (b - a) ^ 3 = (2 / 3) * (b - a) := by
      calc (b - a) ^ 3 = (b - a) * ((b - a) ^ 2) := by ring
        _ = (b - a) * (2 / 3) := by rw [hd2]
        _ = (2 / 3) * (b - a) := by ring
    have ha : a = -(b - a) / 6 := by
      rw [hd3] at hc
      linarith
    have hb : b = 5 * (b - a) / 6 := by
      rw [hd3] at hc
      linarith
    let t : ℝ := Real.sqrt 6 / 3
    have ht2 : t ^ 2 = 2 / 3 := by
      have hs6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
      simp only [t, div_pow, hs6]
      norm_num
    have hd_eq : (b - a) ^ 2 = t ^ 2 := by rw [hd2, ht2]
    have hcases : b - a = t ∨ b - a = -t := sq_eq_sq_iff_eq_or_eq_neg.mp hd_eq
    rcases hcases with hdt | hdt
    · left
      constructor
      · rw [ha, hdt]
        simp only [t]
        ring
      · rw [hb, hdt]
        simp only [t]
        ring
    · right
      constructor
      · rw [ha, hdt]
        simp only [t]
        ring
      · rw [hb, hdt]
        simp only [t]
        ring
  · intro h
    have h6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine hasTangentSlopeAt_of_param (u₀ := Real.sqrt 6 / 3) ?_ ?_ ?_
      · rw [div_pow, h6]
        norm_num
      · have h63 : (Real.sqrt 6) ^ 3 = 6 * Real.sqrt 6 := by
          calc (Real.sqrt 6) ^ 3 = (Real.sqrt 6) ^ 2 * Real.sqrt 6 := by ring
            _ = 6 * Real.sqrt 6 := by rw [h6]
        rw [div_pow, h63]
        ring
      · ring
    · refine hasTangentSlopeAt_of_param (u₀ := -(Real.sqrt 6 / 3)) ?_ ?_ ?_
      · rw [neg_sq, div_pow, h6]
        norm_num
      · have h63 : (Real.sqrt 6) ^ 3 = 6 * Real.sqrt 6 := by
          calc (Real.sqrt 6) ^ 3 = (Real.sqrt 6) ^ 2 * Real.sqrt 6 := by ring
            _ = 6 * Real.sqrt 6 := by rw [h6]
        rw [show (-(Real.sqrt 6 / 3)) ^ 3 = -((Real.sqrt 6) ^ 3 / 3 ^ 3) by ring, h63]
        ring
      · ring

end

end awesome_exams.ma117.final.y2019_fall.p7
