module

public import awesome_exams.ma212.final.y2022_fall.p2_2.statement
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2022_fall.p2_2

open MeasureTheory Set
open scoped NNReal

public section

theorem p2_2 : p2_2_stmt := by
  intro σ hσ h24
  haveI : IsProbabilityMeasure (normalWithVariance 2 σ) := by
    unfold normalWithVariance
    exact ProbabilityTheory.instIsProbabilityMeasureGaussianReal 2 ⟨σ ^ 2, sq_nonneg σ⟩
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := by
    intro hv0
    have hzero : (v : ℝ) = 0 := by rw [hv0]; rfl
    have hcoe : (v : ℝ) = σ ^ 2 := rfl
    rw [hcoe] at hzero
    have hpos : 0 < σ ^ 2 := pow_pos hσ 2
    linarith
  haveI : NullSingletonClass (normalWithVariance 2 σ) := by
    unfold normalWithVariance
    change NullSingletonClass (ProbabilityTheory.gaussianReal 2 v)
    exact ProbabilityTheory.nullSingletonClass_gaussianReal hv
  have hmap : (normalWithVariance 2 σ).map (fun x : ℝ => 4 - x) =
      normalWithVariance 2 σ := by
    unfold normalWithVariance
    change (ProbabilityTheory.gaussianReal 2 v).map (fun x : ℝ => 4 - x) =
      ProbabilityTheory.gaussianReal 2 v
    rw [ProbabilityTheory.gaussianReal_map_const_sub]
    norm_num
  have hfm : Measurable (fun x : ℝ => 4 - x) := by fun_prop
  have hsymm : (normalWithVariance 2 σ).real (Set.Ioo 0 2) = 3 / 10 := by
    have hset : Set.Ioo (0 : ℝ) 2 = (fun x : ℝ => 4 - x) ⁻¹' Set.Ioo 2 4 := by
      ext x
      simp only [Set.mem_Ioo, Set.mem_preimage]
      constructor <;> intro h <;> constructor <;> linarith
    calc (normalWithVariance 2 σ).real (Set.Ioo 0 2)
        = (normalWithVariance 2 σ).real ((fun x : ℝ => 4 - x) ⁻¹' Set.Ioo 2 4) := by
            rw [hset]
      _ = ((normalWithVariance 2 σ).map (fun x : ℝ => 4 - x)).real (Set.Ioo 2 4) := by
            rw [measureReal_def, measureReal_def, Measure.map_apply hfm measurableSet_Ioo]
      _ = (normalWithVariance 2 σ).real (Set.Ioo 2 4) := by rw [hmap]
      _ = 3 / 10 := h24
  have hcomp : (normalWithVariance 2 σ).real (Set.Ioi 2) =
      (normalWithVariance 2 σ).real (Set.Iio 2) := by
    have hpre : Set.Ioi (2 : ℝ) = (fun x : ℝ => 4 - x) ⁻¹' Set.Iio 2 := by
      ext x
      simp only [Set.mem_Ioi, Set.mem_preimage, Set.mem_Iio]
      constructor <;> intro h <;> linarith
    calc (normalWithVariance 2 σ).real (Set.Ioi 2)
        = (normalWithVariance 2 σ).real ((fun x : ℝ => 4 - x) ⁻¹' Set.Iio 2) := by
            rw [hpre]
      _ = ((normalWithVariance 2 σ).map (fun x : ℝ => 4 - x)).real (Set.Iio 2) := by
            rw [measureReal_def, measureReal_def, Measure.map_apply hfm measurableSet_Iio]
      _ = (normalWithVariance 2 σ).real (Set.Iio 2) := by rw [hmap]
  have hIio2 : (normalWithVariance 2 σ).real (Set.Iio 2) = 1 / 2 := by
    have htot := measureReal_add_measureReal_compl (μ := normalWithVariance 2 σ)
      (s := Set.Iic 2) measurableSet_Iic
    rw [compl_Iic] at htot
    have hreal_univ : (normalWithVariance 2 σ).real Set.univ = 1 := probReal_univ
    rw [hreal_univ] at htot
    have hIio_eq : (normalWithVariance 2 σ).real (Set.Iio 2) =
        (normalWithVariance 2 σ).real (Set.Iic 2) :=
      measureReal_congr (MeasureTheory.Iio_ae_eq_Iic
        (μ := normalWithVariance 2 σ) (a := 2))
    linarith
  have hIic0 : (normalWithVariance 2 σ).real (Set.Iic 0) = 1 / 5 := by
    have hset : Set.Iio (2 : ℝ) = Set.Iic 0 ∪ Set.Ioo 0 2 := by
      ext x
      simp only [Set.mem_Iio, Set.mem_union, Set.mem_Iic, Set.mem_Ioo]
      constructor
      · intro h
        by_cases hx : x ≤ 0
        · left; exact hx
        · right
          have hx' : 0 < x := not_le.mp hx
          exact ⟨hx', h⟩
      · rintro (h | h)
        · exact lt_of_le_of_lt h (by norm_num)
        · exact h.2
    have hdisj : Disjoint (Set.Iic 0) (Set.Ioo (0 : ℝ) 2) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      simp only [Set.mem_Iic, Set.mem_Ioo] at hx1 hx2
      linarith [hx1, hx2.1]
    have hunion := measureReal_union (μ := normalWithVariance 2 σ)
      (s₁ := Set.Iic 0) (s₂ := Set.Ioo 0 2) hdisj measurableSet_Ioo
      (measure_ne_top (normalWithVariance 2 σ) (Set.Iic 0))
      (measure_ne_top (normalWithVariance 2 σ) (Set.Ioo 0 2))
    rw [← hset] at hunion
    linarith
  have hIio0 : (normalWithVariance 2 σ).real (Set.Iio 0) =
      (normalWithVariance 2 σ).real (Set.Iic 0) :=
    measureReal_congr (MeasureTheory.Iio_ae_eq_Iic
      (μ := normalWithVariance 2 σ) (a := 0))
  exact hIio0.trans hIic0

end

end awesome_exams.ma212.final.y2022_fall.p2_2
