module

public import awesome_exams.ma212.final.y2022_spring.p3_6.statement
import Mathlib.Tactic.NormNum.RealSqrt
import Aesop.Main
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2022_spring.p3_6

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

public section

private lemma mem_tInterval_generic (μ q xbar s2 : ℝ) (hs2 : 0 < s2) :
    μ ∈ Set.Icc (xbar - q * Real.sqrt s2 / Real.sqrt 9)
        (xbar + q * Real.sqrt s2 / Real.sqrt 9) ↔
      -(q) ≤ (xbar - μ) / (Real.sqrt s2 / Real.sqrt 9) ∧
        (xbar - μ) / (Real.sqrt s2 / Real.sqrt 9) ≤ q := by
  have hs2pos : 0 < Real.sqrt s2 := Real.sqrt_pos.mpr hs2
  have h9pos : 0 < Real.sqrt 9 := Real.sqrt_pos.mpr (by norm_num)
  have hdpos : 0 < Real.sqrt s2 / Real.sqrt 9 := div_pos hs2pos h9pos
  have hleft : xbar - q * Real.sqrt s2 / Real.sqrt 9
      = xbar - q * (Real.sqrt s2 / Real.sqrt 9) := by ring
  have hright : xbar + q * Real.sqrt s2 / Real.sqrt 9
      = xbar + q * (Real.sqrt s2 / Real.sqrt 9) := by ring
  rw [hleft, hright, Set.mem_Icc]
  constructor
  · rintro ⟨h1,h2⟩
    constructor
    · rw [le_div_iff₀ hdpos]
      linarith
    · rw [div_le_iff₀ hdpos]
      linarith
  · rintro ⟨h1,h2⟩
    constructor
    · rw [div_le_iff₀ hdpos] at h2
      linarith
    · rw [le_div_iff₀ hdpos] at h1
      linarith


private lemma cdf_real_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    cdf μ x = μ.real (Set.Iic x) := cdf_eq_real μ x

private lemma quantile_Icc_prob (q : ℝ) (hT : T8QuantileModel q) :
    (tMeasure 8).real (Set.Icc (-q) q) = 19 / 20 := by
  rcases hT with ⟨hprob, hquant⟩
  unfold IsSymmetricQuantile IsQuantile at hquant
  rcases hquant with ⟨hq39, hq1⟩
  have hq : cdf (tMeasure 8) q = 39 / 40 := hq39
  have hnq : cdf (tMeasure 8) (-q) = 1 / 40 := by
    rw [hq1]
    norm_num
  have hmono : Monotone (cdf (tMeasure 8)) := (cdf (tMeasure 8)).mono
  have hqpos : 0 < q := by
    by_contra h
    have hle : q ≤ -q := by linarith
    have := hmono hle
    rw [hq, hnq] at this
    norm_num at this
  have hmeas : (tMeasure 8).real (Set.Iic q) = 39 / 40 := by
    rw [← cdf_eq_real (tMeasure 8) q]
    exact hq
  have hmeasn : (tMeasure 8).real (Set.Iic (-q)) = 1 / 40 := by
    rw [← cdf_eq_real (tMeasure 8) (-q)]
    exact hnq
  have : NullSingletonClass (tMeasure 8) := by
    unfold tMeasure
    infer_instance
  have hIio : (tMeasure 8).real (Set.Iio (-q)) = 1 / 40 := by
    rw [measureReal_congr (MeasureTheory.Iio_ae_eq_Iic (μ := tMeasure 8) (a := -q))]
    exact hmeasn
  have hsubset : Set.Iio (-q) ⊆ Set.Iic q := by
    intro x hx
    simp only [Set.mem_Iio, Set.mem_Iic] at hx ⊢
    linarith
  have hseteq : Set.Icc (-q) q = Set.Iic q \ Set.Iio (-q) := by
    ext x
    simp only [Set.mem_Icc, Set.mem_sdiff, Set.mem_Iic, Set.mem_Iio]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, h1⟩
  rw [hseteq, measureReal_sdiff hsubset measurableSet_Iio, hmeas, hIio]
  norm_num

private lemma tInterval_eq_760 (q : ℝ) :
    tInterval9 q 760 64 = Set.Icc (760 - 8 * q / 3 : ℝ) (760 + 8 * q / 3 : ℝ) := by
  have h64 : Real.sqrt (64 : ℝ) = 8 := by
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h9 : Real.sqrt (9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  unfold tInterval9
  rw [h64, h9]
  congr 1 <;> ring


theorem p3_6_1 : p3_6_1_stmt := by
  intro μ v hmodel q hqT
  rcases hmodel with ⟨hv, hlaw, hae⟩
  constructor
  · have hae_set : {x : Fin 9 → ℝ |
          μ ∈ tInterval9 q (sampleMeanN 9 x) (sampleVarN 9 x)}
        =ᵐ[normalSampleMeasure9 μ v] {x : Fin 9 → ℝ |
          pivot9 μ x ∈ Set.Icc (-q) q} := by
      filter_upwards [hae] with x hx
      have h := mem_tInterval_generic μ q (sampleMeanN 9 x) (sampleVarN 9 x) hx
      simpa [tInterval9, pivot9, Set.mem_Icc] using h
    rw [measureReal_congr hae_set]
    have hmeas := hlaw.measureReal_eq
      (p := fun t : ℝ => -q ≤ t ∧ t ≤ q)
      (by
        show MeasurableSet {x : ℝ | -q ≤ x ∧ x ≤ q}
        exact measurableSet_Icc)
    change (normalSampleMeasure9 μ v).real
      {x : Fin 9 → ℝ | -q ≤ pivot9 μ x ∧ pivot9 μ x ≤ q} = 19 / 20
    rw [hmeas]
    change (tMeasure 8).real {x : ℝ | -q ≤ x ∧ x ≤ q} = 19 / 20
    exact quantile_Icc_prob q hqT
  · exact tInterval_eq_760 q

theorem p3_6_2 : p3_6_2_stmt := by
  have hmean : sampleMeanN 4 data36 = 8 := by
    simp [sampleMeanN, data36, Fin.sum_univ_four]
    norm_num
  have hz : zStat36 10 = -2 := by
    simp [zStat36, sampleMean36, hmean, sigma36]
    norm_num
  refine ⟨hmean, hz, ?_⟩
  intro q hq hqle
  unfold rejectH0_36
  rw [hz]
  norm_num
  linarith

theorem p3_6 : p3_6_stmt := ⟨p3_6_1, p3_6_2⟩


end

end awesome_exams.ma212.final.y2022_spring.p3_6
