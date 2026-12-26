module

public import awesome_exams.ma117.midterm.y2020_fall.p7.statement
import Mathlib.Tactic.Lemma
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus


set_option linter.style.header false
set_option linter.dupNamespace false

open MeasureTheory Filter Topology Set
namespace awesome_exams.ma117.midterm.y2020_fall.p7

public section

private lemma lintegral_Icc_ofReal {a b : ℝ} (h : a ≤ b) {f : ℝ → ℝ} (hf : Continuous f)
    (hnn : ∀ x ∈ Icc a b, 0 ≤ f x) :
    ∫⁻ x in Icc a b, ENNReal.ofReal (f x) = ENNReal.ofReal (∫ x in a..b, f x) := by
  have hint : IntegrableOn f (Icc a b) volume := hf.integrableOn_Icc
  have hnn' : 0 ≤ᵐ[volume.restrict (Icc a b)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact hnn x hx
  have hInt : (∫ x in a..b, f x) = ∫ x in Icc a b, f x := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h]
  rw [hInt]
  exact (ofReal_integral_eq_lintegral_ofReal hint hnn').symm

private lemma region7_measurable : MeasurableSet region7 := by
  have hf : Measurable fun x : ℝ => x ^ 2 := by fun_prop
  have hg : Measurable fun x : ℝ => 2 * x - x ^ 2 := by fun_prop
  have h := measurableSet_region_between_cc (α := ℝ) (s := Icc (0 : ℝ) 1) hf hg
    measurableSet_Icc
  simpa only [region7, Set.mem_Icc, Set.mem_ofPred_eq, and_assoc] using h

private lemma section7 (x : ℝ) :
    volume (Prod.mk x ⁻¹' region7) =
      (Icc (0 : ℝ) 1).indicator (fun x : ℝ => ENNReal.ofReal (2 * x - 2 * x ^ 2)) x := by
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · have hset : Prod.mk x ⁻¹' region7 = Icc (x ^ 2) (2 * x - x ^ 2) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_Icc, region7, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, _, h3, h4⟩
        exact ⟨h3, h4⟩
      · rintro ⟨h3, h4⟩
        exact ⟨hx.1, hx.2, h3, h4⟩
    rw [hset, Real.volume_Icc]
    have hdiff : (2 * x - x ^ 2) - x ^ 2 = 2 * x - 2 * x ^ 2 := by ring
    rw [hdiff]
    simp [Set.indicator, hx]
  · have hnot : ¬ (0 ≤ x ∧ x ≤ 1) := by simpa [Set.mem_Icc] using hx
    have hset : Prod.mk x ⁻¹' region7 = ∅ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, region7, Set.mem_ofPred_eq,
        iff_false]
      rintro ⟨h0, h1, _, _⟩
      exact hnot ⟨h0, h1⟩
    rw [hset, measure_empty]
    simp [Set.indicator, hx]

theorem p7 : p7_stmt := by
  unfold p7_stmt
  have hmeas : MeasurableSet region7 := region7_measurable
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply hmeas]
  simp_rw [section7]
  rw [lintegral_indicator measurableSet_Icc]
  have hcont : Continuous (fun x : ℝ => 2 * x - 2 * x ^ 2) := by fun_prop
  have hnn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ 2 * x - 2 * x ^ 2 := by
    intro x hx
    have hmul : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
    nlinarith
  rw [lintegral_Icc_ofReal (by norm_num : (0 : ℝ) ≤ 1) hcont hnn]
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => u ^ 2 - (2 / 3) * u ^ 3) (2 * x - 2 * x ^ 2) x := by
    intro x _
    have h1 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have h2 : HasDerivAt (fun u : ℝ => (2 / 3) * u ^ 3) ((2 / 3) * (3 * x ^ 2)) x := by
      simpa using (hasDerivAt_pow 3 x).const_mul (2 / 3 : ℝ)
    have hd := h1.sub h2
    convert hd using 1
    ring
  have hint2 : IntervalIntegrable (fun x : ℝ => 2 * x - 2 * x ^ 2) volume (0 : ℝ) 1 :=
    hcont.intervalIntegrable _ _
  have hcalc : (∫ x in (0 : ℝ)..1, 2 * x - 2 * x ^ 2) = 1 / 3 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint2]
    norm_num
  rw [hcalc]

end

end awesome_exams.ma117.midterm.y2020_fall.p7
