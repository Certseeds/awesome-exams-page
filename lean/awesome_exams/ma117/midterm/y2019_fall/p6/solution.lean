module

public import awesome_exams.ma117.midterm.y2019_fall.p6.statement
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Lemma
import Aesop.Main

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2019_fall.p6

@[expose] public section

open MeasureTheory Set
open scoped ENNReal


private lemma lintegral_Ioc_ofReal {a b : ℝ} (h : a ≤ b)
    {f : ℝ → ℝ} (hf : Continuous f) (hnn : ∀ x ∈ Icc a b, 0 ≤ f x) :
    ∫⁻ x in Ioc a b, ENNReal.ofReal (f x) = ENNReal.ofReal (∫ x in a..b, f x) := by
  rw [intervalIntegral.integral_of_le h]
  have hint : IntegrableOn f (Ioc a b) volume :=
    hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hnn' : 0 ≤ᵐ[volume.restrict (Ioc a b)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hnn x ⟨hx.1.le, hx.2⟩
  exact (ofReal_integral_eq_lintegral_ofReal hint hnn').symm

private lemma region6_measurable : MeasurableSet region6 := by
  unfold region6
  measurability

private lemma revolveY2_measurable : MeasurableSet (revolveY2 region6) := by
  unfold revolveY2
  apply region6_measurable.preimage
  fun_prop

private lemma section6 (q : ℝ × ℝ) :
    volume {x : ℝ | (x, q) ∈ revolveY2 region6} =
      if 1 ≤ Real.sqrt ((q.1 - 2) ^ 2 + q.2 ^ 2) ∧
          Real.sqrt ((q.1 - 2) ^ 2 + q.2 ^ 2) ≤ 2 then
        ENNReal.ofReal (12 * (Real.sqrt ((q.1 - 2) ^ 2 + q.2 ^ 2) - 2) ^ 2 *
          (Real.sqrt ((q.1 - 2) ^ 2 + q.2 ^ 2) - 1))
      else 0 := by
  set r : ℝ := Real.sqrt ((q.1 - 2) ^ 2 + q.2 ^ 2) with hrdef
  change volume {x : ℝ | (x, q) ∈ revolveY2 region6} =
      if 1 ≤ r ∧ r ≤ 2 then ENNReal.ofReal (12 * (r - 2) ^ 2 * (r - 1)) else 0
  by_cases hr : 1 ≤ r ∧ r ≤ 2
  · rw [ite_eq_left hr]
    have hset : {x : ℝ | (x, q) ∈ revolveY2 region6} =
        Icc (0 : ℝ) (12 * ((r - 2) ^ 2 * (r - 1))) := by
      ext x
      have hpoly : ((2 - r) ^ 2 - (2 - r) ^ 3) = (r - 2) ^ 2 * (r - 1) := by ring
      have hy0 : 0 ≤ 2 - r := by linarith [hr.2]
      have hy1 : 2 - r ≤ 1 := by linarith [hr.1]
      simp only [Set.mem_ofPred_eq, revolveY2, region6, Set.mem_Icc]
      constructor
      · rintro ⟨_, _, hx0, hxle⟩
        refine ⟨hx0, ?_⟩
        rw [hpoly] at hxle
        exact hxle
      · rintro ⟨hx0, hxle⟩
        refine ⟨hy0, hy1, hx0, ?_⟩
        rw [hpoly]
        exact hxle
    rw [hset, Real.volume_Icc]
    congr 1
    ring
  · rw [ite_eq_right hr]
    have hempty : {x : ℝ | (x, q) ∈ revolveY2 region6} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, revolveY2, region6, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h0, h1, _, _⟩
      apply hr
      constructor <;> linarith
    rw [hempty, measure_empty]

private lemma integral_Greal :
    (∫ r in (1 : ℝ)..2, r * (12 * (r - 2) ^ 2 * (r - 1))) = 7 / 5 := by
  have hderiv : ∀ x ∈ uIcc (1 : ℝ) 2,
      HasDerivAt (fun u : ℝ => (12 / 5) * u ^ 5 - 15 * u ^ 4 + 32 * u ^ 3 - 24 * u ^ 2)
        (x * (12 * (x - 2) ^ 2 * (x - 1))) x := by
    intro x _
    have h5 : HasDerivAt (fun u : ℝ => (12 / 5) * u ^ 5) ((12 / 5) * (5 * x ^ 4)) x := by
      simpa using (hasDerivAt_pow 5 x).const_mul (12 / 5)
    have h4 : HasDerivAt (fun u : ℝ => 15 * u ^ 4) (15 * (4 * x ^ 3)) x := by
      simpa using (hasDerivAt_pow 4 x).const_mul 15
    have h3 : HasDerivAt (fun u : ℝ => 32 * u ^ 3) (32 * (3 * x ^ 2)) x := by
      simpa using (hasDerivAt_pow 3 x).const_mul 32
    have h2 : HasDerivAt (fun u : ℝ => 24 * u ^ 2) (24 * (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul 24
    have hd := ((h5.sub h4).add h3).sub h2
    convert hd using 1
    ring
  have hint : IntervalIntegrable (fun x : ℝ => x * (12 * (x - 2) ^ 2 * (x - 1)))
      volume (1 : ℝ) 2 := by
    have hc : Continuous (fun x : ℝ => x * (12 * (x - 2) ^ 2 * (x - 1))) := by fun_prop
    exact hc.intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num

private noncomputable def centerFib (q : ℝ × ℝ) : ENNReal :=
  if 1 ≤ Real.sqrt (q.1 ^ 2 + q.2 ^ 2) ∧ Real.sqrt (q.1 ^ 2 + q.2 ^ 2) ≤ 2 then
    ENNReal.ofReal (12 * (Real.sqrt (q.1 ^ 2 + q.2 ^ 2) - 2) ^ 2 *
      (Real.sqrt (q.1 ^ 2 + q.2 ^ 2) - 1))
  else 0

private noncomputable def polarK (r : ℝ) : ENNReal :=
  if 1 ≤ r ∧ r ≤ 2 then
    ENNReal.ofReal (r * (12 * (r - 2) ^ 2 * (r - 1)))
  else 0

private lemma centerFib_polar (p : ℝ × ℝ) (hp : p ∈ polarCoord.target) :
    ENNReal.ofReal p.1 • centerFib (polarCoord.symm p) = polarK p.1 := by
  rw [polarCoord_target] at hp
  have hrpos : 0 < p.1 := hp.1
  have hsq : (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
    rw [polarCoord_symm_apply]
    nlinarith [Real.cos_sq_add_sin_sq p.2]
  have hrad : Real.sqrt ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) = p.1 := by
    rw [hsq, Real.sqrt_sq (le_of_lt hrpos)]
  rw [smul_eq_mul, polarK]
  unfold centerFib
  rw [hrad]
  by_cases hc : 1 ≤ p.1 ∧ p.1 ≤ 2
  · rw [ite_eq_left hc, ite_eq_left hc]
    exact (ENNReal.ofReal_mul (le_of_lt hrpos)).symm
  · rw [ite_eq_right hc, ite_eq_right hc]
    simp

private lemma polarK_measurable : Measurable polarK := by
  unfold polarK
  apply Measurable.ite
  · exact (measurableSet_le measurable_const measurable_id).inter
      (measurableSet_le measurable_id measurable_const)
  · fun_prop
  · fun_prop

theorem p6 : p6_stmt := by
  unfold p6_stmt
  have hmeas : MeasurableSet (revolveY2 region6) := revolveY2_measurable
  rw [Measure.volume_eq_prod ℝ (ℝ × ℝ), Measure.prod_apply_symm hmeas]
  change (∫⁻ q : ℝ × ℝ, volume {x : ℝ | (x, q) ∈ revolveY2 region6}) =
    ENNReal.ofReal (14 * Real.pi / 5)
  simp_rw [section6]
  have htrans : ∀ q : ℝ × ℝ, (if 1 ≤ Real.sqrt ((q.1 - 2) ^ 2 + q.2 ^ 2) ∧
        Real.sqrt ((q.1 - 2) ^ 2 + q.2 ^ 2) ≤ 2 then
        ENNReal.ofReal (12 * (Real.sqrt ((q.1 - 2) ^ 2 + q.2 ^ 2) - 2) ^ 2 *
          (Real.sqrt ((q.1 - 2) ^ 2 + q.2 ^ 2) - 1))
      else 0) = centerFib (q + (-(2, 0))) := by
    intro q
    have hq : q + (-(2, 0)) = (q.1 - 2, q.2) := by
      ext <;> simp [sub_eq_add_neg]
    rw [hq]
    rfl
  simp_rw [htrans]
  rw [lintegral_add_right_eq_self centerFib (-(2, 0))]
  rw [← lintegral_comp_polarCoord_symm centerFib]
  have hpoint : Set.EqOn
      (fun p : ℝ × ℝ => ENNReal.ofReal p.1 • centerFib (polarCoord.symm p))
      (fun p : ℝ × ℝ => polarK p.1) polarCoord.target := by
    intro p hp
    exact centerFib_polar p hp
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hpoint]
  rw [polarCoord_target]
  rw [Measure.volume_eq_prod ℝ ℝ]
  rw [setLIntegral_prod (f := fun p : ℝ × ℝ => polarK p.1)]
  · have hinner : ∀ r : ℝ, (∫⁻ θ in Ioo (-Real.pi) Real.pi, polarK r) =
        polarK r * ENNReal.ofReal (2 * Real.pi) := by
      intro r
      rw [setLIntegral_const]
      congr 1
      rw [Real.volume_Ioo]
      congr 1
      ring
    simp_rw [hinner]
    have hKmeas : Measurable polarK := polarK_measurable
    have hsupport : ∀ r : ℝ, r ∉ Ioi (0 : ℝ) → polarK r = 0 := by
      intro r hr
      have hrle : r ≤ 0 := not_lt.mp (by simpa [Set.mem_Ioi] using hr)
      have hnot : ¬ (1 ≤ r ∧ r ≤ 2) := by
        rintro ⟨h1, _⟩
        linarith
      simp [polarK, hnot]
    have hIoi : (∫⁻ r in Ioi (0 : ℝ), polarK r * ENNReal.ofReal (2 * Real.pi)) =
        ∫⁻ r : ℝ, polarK r * ENNReal.ofReal (2 * Real.pi) := by
      rw [← lintegral_indicator measurableSet_Ioi
        (fun r => polarK r * ENNReal.ofReal (2 * Real.pi))]
      apply lintegral_congr
      intro r
      by_cases hr : r ∈ Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem hr]
      · rw [Set.indicator_of_notMem hr]
        have hz : polarK r = 0 := hsupport r hr
        simp [hz]
    rw [hIoi, lintegral_mul_const _ hKmeas]
    have hKind : polarK = (Icc (1 : ℝ) 2).indicator
        (fun r : ℝ => ENNReal.ofReal (r * (12 * (r - 2) ^ 2 * (r - 1)))) := by
      funext r
      by_cases hr : r ∈ Icc (1 : ℝ) 2
      · have h1 : 1 ≤ r := hr.1
        have h2 : r ≤ 2 := hr.2
        simp [polarK, Set.indicator, hr, h1, h2]
      · have hnot : ¬ (1 ≤ r ∧ r ≤ 2) := by simpa [Set.mem_Icc] using hr
        simp [polarK, Set.indicator, hr, hnot]
    rw [hKind, lintegral_indicator measurableSet_Icc]
    have hcont : Continuous (fun r : ℝ => r * (12 * (r - 2) ^ 2 * (r - 1))) := by fun_prop
    have hnn : ∀ r ∈ Icc (1 : ℝ) 2,
        0 ≤ r * (12 * (r - 2) ^ 2 * (r - 1)) := by
      intro r hr
      have h1 : 0 ≤ r := by linarith [hr.1]
      have h2 : 0 ≤ r - 1 := by linarith [hr.1]
      positivity
    have hInt : IntegrableOn (fun r : ℝ => r * (12 * (r - 2) ^ 2 * (r - 1)))
        (Icc (1 : ℝ) 2) volume := hcont.integrableOn_Icc
    have hnn' : 0 ≤ᵐ[volume.restrict (Icc (1 : ℝ) 2)]
        (fun r : ℝ => r * (12 * (r - 2) ^ 2 * (r - 1))) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      exact hnn r hr
    rw [← ofReal_integral_eq_lintegral_ofReal hInt hnn']
    have hIcc : (∫ r in Icc (1 : ℝ) 2, r * (12 * (r - 2) ^ 2 * (r - 1))) =
        ∫ r in (1 : ℝ)..2, r * (12 * (r - 2) ^ 2 * (r - 1)) := by
      rw [integral_Icc_eq_integral_Ioc]
      rw [← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    rw [hIcc, integral_Greal, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 7 / 5)]
    congr 1
    ring
  · exact (polarK_measurable.comp measurable_fst).aemeasurable

end

end awesome_exams.ma117.midterm.y2019_fall.p6
