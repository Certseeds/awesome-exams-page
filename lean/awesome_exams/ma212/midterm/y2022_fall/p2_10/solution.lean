module

public import awesome_exams.ma212.midterm.y2022_fall.p2_10.statement
import Aesop.Main
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Topology.UniformSpace.Uniformizable

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace awesome_exams.ma212.midterm.y2022_fall.p2_10

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

@[expose] public section

private lemma joint210_prob : IsProbabilityMeasure joint210 := by
  unfold joint210
  infer_instance

private lemma gaussian01_map_neg :
    (gaussianReal (0 : ℝ) (1 : ℝ≥0)).map (fun x : ℝ => -x) =
      gaussianReal (0 : ℝ) (1 : ℝ≥0) := by
  calc (gaussianReal (0 : ℝ) (1 : ℝ≥0)).map (fun x : ℝ => -x)
      = (gaussianReal (0 : ℝ) (1 : ℝ≥0)).map (fun x : ℝ => (-1 : ℝ) * x) := by
        congr 1
        funext x
        ring
    _ = gaussianReal ((-1) * (0 : ℝ))
          (⟨(-1 : ℝ) ^ 2, sq_nonneg _⟩ * (1 : ℝ≥0)) := by
        exact gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (-1)
    _ = gaussianReal (0 : ℝ) (1 : ℝ≥0) := by
        rw [gaussianReal_ext_iff]
        constructor
        · norm_num
        · apply NNReal.eq
          change ((-1 : ℝ) ^ 2) * 1 = (1 : ℝ)
          norm_num

private lemma gaussian01_real_Ioi_eq_Iio :
    (gaussianReal (0 : ℝ) (1 : ℝ≥0)).real (Set.Ioi (0 : ℝ)) =
      (gaussianReal (0 : ℝ) (1 : ℝ≥0)).real (Set.Iio (0 : ℝ)) := by
  let μ := gaussianReal (0 : ℝ) (1 : ℝ≥0)
  have hmap : μ.map (fun x : ℝ => -x) = μ := by
    unfold μ
    exact gaussian01_map_neg
  have hpre : (fun x : ℝ => -x) ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi]
    constructor <;> intro h <;> linarith
  calc μ.real (Set.Ioi (0 : ℝ))
      = μ.real ((fun x : ℝ => -x) ⁻¹' Set.Iio (0 : ℝ)) := by rw [hpre]
    _ = (μ.map (fun x : ℝ => -x)).real (Set.Iio (0 : ℝ)) :=
        (map_measureReal_apply measurable_neg measurableSet_Iio).symm
    _ = μ.real (Set.Iio (0 : ℝ)) := by rw [hmap]

private lemma gaussian01_real_Iio_zero :
    (gaussianReal (0 : ℝ) (1 : ℝ≥0)).real (Set.Iio (0 : ℝ)) = 1 / 2 := by
  let μ := gaussianReal (0 : ℝ) (1 : ℝ≥0)
  haveI hprob : IsProbabilityMeasure μ := by
    unfold μ
    infer_instance
  haveI hnull : NullSingletonClass μ := by
    unfold μ
    exact ProbabilityTheory.nullSingletonClass_gaussianReal (by norm_num : (1 : ℝ≥0) ≠ 0)
  have hsing : μ.real ({0} : Set ℝ) = 0 := by
    rw [measureReal_def, measure_singleton]
    simp
  have hsym : μ.real (Set.Ioi (0 : ℝ)) = μ.real (Set.Iio (0 : ℝ)) := by
    unfold μ
    exact gaussian01_real_Ioi_eq_Iio
  have hIic : μ.real (Set.Iic (0 : ℝ)) = μ.real (Set.Iio (0 : ℝ)) := by
    have hset : Set.Iic (0 : ℝ) = Set.Iio (0 : ℝ) ∪ ({0} : Set ℝ) := by
      ext x
      simp only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff]
      constructor
      · intro hx
        by_cases hx0 : x = 0
        · exact Or.inr hx0
        · exact Or.inl (lt_of_le_of_ne hx hx0)
      · rintro (h | rfl)
        · linarith
        · rfl
    have hdisj : Disjoint (Set.Iio (0 : ℝ)) ({0} : Set ℝ) := by
      rw [Set.disjoint_left]
      intro x hx hx0
      simp only [Set.mem_Iio] at hx
      simp only [Set.mem_singleton_iff] at hx0
      linarith
    rw [hset, measureReal_union hdisj (measurableSet_singleton 0), hsing, add_zero]
  have htot := measureReal_add_measureReal_compl (μ := μ) (s := Set.Iic (0 : ℝ))
    measurableSet_Iic
  have hcompl : (Set.Iic (0 : ℝ))ᶜ = Set.Ioi (0 : ℝ) := by
    ext x
    simp [Set.mem_Ioi]
  rw [hcompl, probReal_univ, hIic, hsym] at htot
  linarith

private lemma gaussian01_real_Ioi_zero :
    (gaussianReal (0 : ℝ) (1 : ℝ≥0)).real (Set.Ioi (0 : ℝ)) = 1 / 2 := by
  rw [gaussian01_real_Ioi_eq_Iio, gaussian01_real_Iio_zero]

private lemma prod_gaussian_event :
    ((gaussianReal (0 : ℝ) (1 : ℝ≥0)).prod (gaussianReal (0 : ℝ) (1 : ℝ≥0))).real
      {q : ℝ × ℝ | q.1 * q.2 < 0} = 1 / 2 := by
  let μ := gaussianReal (0 : ℝ) (1 : ℝ≥0)
  have hset : {q : ℝ × ℝ | q.1 * q.2 < 0} =
      (Set.Iio (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) ∪
        (Set.Ioi (0 : ℝ) ×ˢ Set.Iio (0 : ℝ)) := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_Iio, Set.mem_Ioi]
    constructor
    · intro h
      rcases lt_trichotomy (0 : ℝ) q.1 with h1 | h1 | h1
      · have hq2 : q.2 < 0 := by
          by_contra hq2
          have hle : 0 ≤ q.2 := le_of_not_gt hq2
          have hprod : 0 ≤ q.1 * q.2 := mul_nonneg (le_of_lt h1) hle
          linarith
        exact Or.inr ⟨h1, hq2⟩
      · rw [← h1] at h
        simp at h
      · have hq2 : 0 < q.2 := by
          by_contra hq2
          have hle : q.2 ≤ 0 := le_of_not_gt hq2
          have hprod : 0 ≤ q.1 * q.2 :=
            mul_nonneg_of_nonpos_of_nonpos (le_of_lt h1) hle
          linarith
        exact Or.inl ⟨h1, hq2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact mul_neg_of_neg_of_pos h1 h2
      · exact mul_neg_of_pos_of_neg h1 h2
  have hA : MeasurableSet (Set.Iio (0 : ℝ)) := measurableSet_Iio
  have hB : MeasurableSet (Set.Ioi (0 : ℝ)) := measurableSet_Ioi
  have hdisj : Disjoint (Set.Iio (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Iio (0 : ℝ)) := by
    rw [Set.disjoint_left]
    rintro q ⟨h1, _⟩ ⟨h2, _⟩
    simp only [Set.mem_Iio, Set.mem_Ioi] at h1 h2
    linarith
  rw [hset, measureReal_union hdisj (hB.prod hA),
    measureReal_prod_prod, measureReal_prod_prod]
  change μ.real (Set.Iio (0 : ℝ)) * μ.real (Set.Ioi (0 : ℝ)) +
    μ.real (Set.Ioi (0 : ℝ)) * μ.real (Set.Iio (0 : ℝ)) = 1 / 2
  rw [gaussian01_real_Iio_zero, gaussian01_real_Ioi_zero]
  norm_num

private lemma joint210_map_shift :
    joint210.map (fun p : ℝ × ℝ => (p.1 - 1, p.2)) =
      (gaussianReal (0 : ℝ) (1 : ℝ≥0)).prod (gaussianReal (0 : ℝ) (1 : ℝ≥0)) := by
  let f : ℝ → ℝ := fun x => x - 1
  have hf : Measurable f := measurable_id.sub measurable_const
  have hmap_f : (gaussianReal (1 : ℝ) (1 : ℝ≥0)).map f =
      gaussianReal (0 : ℝ) (1 : ℝ≥0) := by
    simpa [f] using
      (ProbabilityTheory.gaussianReal_map_sub_const (μ := (1 : ℝ)) (v := (1 : ℝ≥0)) (1 : ℝ))
  have hmap := Measure.map_prod_map
    (μa := gaussianReal (1 : ℝ) (1 : ℝ≥0))
    (μc := gaussianReal (0 : ℝ) (1 : ℝ≥0))
    (f := f) (g := id) hf measurable_id
  rw [hmap_f, Measure.map_id] at hmap
  exact hmap.symm

theorem p2_10 : p2_10_stmt := by
  refine ⟨joint210_prob, ?_⟩
  let f : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 - 1, p.2)
  let E0 : Set (ℝ × ℝ) := {q | q.1 * q.2 < 0}
  have hf : Measurable f := by
    exact Measurable.prodMk (measurable_fst.sub measurable_const) measurable_snd
  have hE0 : MeasurableSet E0 := by
    unfold E0
    exact measurableSet_lt (measurable_fst.mul measurable_snd) measurable_const
  have hE : {p : ℝ × ℝ | p.1 * p.2 - p.2 < 0} = f ⁻¹' E0 := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, E0]
    have hval : (f p).1 * (f p).2 = p.1 * p.2 - p.2 := by
      dsimp [f]
      ring
    rw [hval]
  change joint210.real {p : ℝ × ℝ | p.1 * p.2 - p.2 < 0} = 1 / 2
  rw [hE]
  calc joint210.real (f ⁻¹' E0)
      = (joint210.map f).real E0 := (map_measureReal_apply hf hE0).symm
    _ = ((gaussianReal (0 : ℝ) (1 : ℝ≥0)).prod
          (gaussianReal (0 : ℝ) (1 : ℝ≥0))).real E0 := by
        rw [joint210_map_shift]
    _ = 1 / 2 := prod_gaussian_event

end

end awesome_exams.ma212.midterm.y2022_fall.p2_10
