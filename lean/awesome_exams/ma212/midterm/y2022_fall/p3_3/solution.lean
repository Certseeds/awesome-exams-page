module

public import awesome_exams.ma212.midterm.y2022_fall.p3_3.statement
import Aesop.Main
import Mathlib.CategoryTheory.Countable
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace awesome_exams.ma212.midterm.y2022_fall.p3_3

open MeasureTheory
open scoped ENNReal Function

@[expose] public section

private lemma uniformOfFinset_prob {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (s : Finset α) (hs : s.Nonempty) :
    IsProbabilityMeasure (Measure.uniformOfFinset s) := by
  rw [isProbabilityMeasure_iff, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true]
  have hne : (s.card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.mpr hs
  have htop : (s.card : ℝ≥0∞) ≠ ∞ := by simp
  rw [ENNReal.div_eq_inv_mul, ENNReal.inv_mul_cancel hne htop]

private lemma geomWeight_nonneg (k : ℕ) :
    0 ≤ (1 / 3 : ℝ) * ((2 : ℝ) / 3) ^ k := by positivity

private lemma geomMeasure33_real_singleton (k : ℕ) :
    geomMeasure33.real ({k + 1} : Set ℕ) =
      (1 / 3 : ℝ) * ((2 : ℝ) / 3) ^ k := by
  unfold geomMeasure33
  rw [measureReal_def, Measure.sum_apply _ (measurableSet_singleton (k + 1))]
  have hsum : (∑' j : ℕ,
      (ENNReal.ofReal ((1 / 3 : ℝ) * ((2 : ℝ) / 3) ^ j) • Measure.dirac (j + 1))
        ({k + 1} : Set ℕ)) = ENNReal.ofReal ((1 / 3 : ℝ) * ((2 : ℝ) / 3) ^ k) := by
    rw [tsum_eq_single k]
    · rw [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_singleton _)]
      simp
    · intro j hj
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton (k + 1))]
      have hmem : (j + 1) ∉ ({k + 1} : Set ℕ) := by
        simp only [Set.mem_singleton_iff]
        omega
      simp [hmem]
  rw [hsum, ENNReal.toReal_ofReal (geomWeight_nonneg k)]

private lemma geomMeasure33_real_zero :
    geomMeasure33.real ({0} : Set ℕ) = 0 := by
  unfold geomMeasure33
  rw [measureReal_def, Measure.sum_apply _ (measurableSet_singleton 0)]
  have hzero : ∀ j : ℕ,
      (ENNReal.ofReal ((1 / 3 : ℝ) * ((2 : ℝ) / 3) ^ j) • Measure.dirac (j + 1))
        ({0} : Set ℕ) = 0 := by
    intro j
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton 0)]
    have hmem : (j + 1) ∉ ({0} : Set ℕ) := by
      simp only [Set.mem_singleton_iff]
      omega
    simp [hmem]
  simp [hzero]

private lemma geomMeasure33_prob : IsProbabilityMeasure geomMeasure33 := by
  rw [isProbabilityMeasure_iff_real]
  unfold geomMeasure33
  rw [measureReal_def, Measure.sum_apply _ MeasurableSet.univ]
  have hterm : ∀ j : ℕ,
      (ENNReal.ofReal ((1 / 3 : ℝ) * ((2 : ℝ) / 3) ^ j) • Measure.dirac (j + 1))
        Set.univ = ENNReal.ofReal ((1 / 3 : ℝ) * ((2 : ℝ) / 3) ^ j) := by
    intro j
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _)]
    simp
  simp_rw [hterm]
  have hsummable : Summable (fun k : ℕ => (1 / 3 : ℝ) * ((2 : ℝ) / 3) ^ k) := by
    have hbase : Summable (fun k : ℕ => ((2 : ℝ) / 3) ^ k) :=
      summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3)
        (by norm_num : (2 : ℝ) / 3 < 1)
    exact hbase.mul_left (1 / 3)
  have hgeom : (∑' k : ℕ, (1 / 3 : ℝ) * ((2 : ℝ) / 3) ^ k) = 1 := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3)
      (by norm_num : (2 : ℝ) / 3 < 1)]
    norm_num
  have htsum : (∑' k : ℕ, ENNReal.ofReal ((1 / 3 : ℝ) * ((2 : ℝ) / 3) ^ k)) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (geomWeight_nonneg) hsummable, hgeom,
      ENNReal.ofReal_one]
  rw [htsum]
  simp

private lemma yMeasure33_prob : IsProbabilityMeasure yMeasure33 := by
  unfold yMeasure33
  exact uniformOfFinset_prob _ Finset.univ_nonempty

private lemma yMeasure33_real_singleton (k : Fin 3) :
    yMeasure33.real ({k} : Set (Fin 3)) = 1 / 3 := by
  unfold yMeasure33
  rw [measureReal_def, Measure.uniformOfFinset_apply_singleton]
  have hmem : k ∈ (Finset.univ : Finset (Fin 3)) := Finset.mem_univ k
  rw [ite_eq_left hmem]
  have hcard : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
  rw [hcard]
  norm_num

private lemma geomMeasure33_real_Iio_one :
    geomMeasure33.real {x : ℕ | x < 1} = 0 := by
  have hset : {x : ℕ | x < 1} = ({0} : Set ℕ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    omega
  rw [hset, geomMeasure33_real_zero]

private lemma geomMeasure33_real_Iio_two :
    geomMeasure33.real {x : ℕ | x < 2} = 1 / 3 := by
  haveI : IsProbabilityMeasure geomMeasure33 := geomMeasure33_prob
  have hset : {x : ℕ | x < 2} = ({0} : Set ℕ) ∪ ({1} : Set ℕ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
    omega
  have hdisj : Disjoint ({0} : Set ℕ) ({1} : Set ℕ) := by
    rw [Set.disjoint_left]
    intro x h1 h2
    simp only [Set.mem_singleton_iff] at h1 h2
    omega
  rw [hset, measureReal_union hdisj (measurableSet_singleton 1), geomMeasure33_real_zero]
  have h1 : geomMeasure33.real ({1} : Set ℕ) = 1 / 3 := by
    have := geomMeasure33_real_singleton 0
    norm_num at this
    simpa using this
  rw [h1]
  norm_num

private lemma geomMeasure33_real_Iio_three :
    geomMeasure33.real {x : ℕ | x < 3} = 5 / 9 := by
  haveI : IsProbabilityMeasure geomMeasure33 := geomMeasure33_prob
  have hset : {x : ℕ | x < 3} = {x : ℕ | x < 2} ∪ ({2} : Set ℕ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
    omega
  have hdisj : Disjoint {x : ℕ | x < 2} ({2} : Set ℕ) := by
    rw [Set.disjoint_left]
    intro x hx h2
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hx h2
    omega
  rw [hset, measureReal_union hdisj (measurableSet_singleton 2),
    geomMeasure33_real_Iio_two]
  have h2 : geomMeasure33.real ({2} : Set ℕ) = 2 / 9 := by
    have := geomMeasure33_real_singleton 1
    norm_num at this
    simpa using this
  rw [h2]
  norm_num

theorem p3_3_1 : p3_3_1_stmt :=
  ⟨geomMeasure33_prob, geomMeasure33_real_singleton⟩

theorem p3_3_2 : p3_3_2_stmt :=
  ⟨yMeasure33_prob, yMeasure33_real_singleton⟩

theorem p3_3_3 : p3_3_3_stmt := by
  classical
  haveI hG : IsProbabilityMeasure geomMeasure33 := geomMeasure33_prob
  haveI hY : IsProbabilityMeasure yMeasure33 := yMeasure33_prob
  refine ⟨?_, ?_⟩
  · unfold pairMeasure33
    infer_instance
  · change (geomMeasure33.prod yMeasure33).real
      {p : ℕ × Fin 3 | p.1 < yVal33 p.2} = 8 / 27
    let A : Fin 3 → Set ℕ := fun j => {x : ℕ | x < yVal33 j}
    have hE : {p : ℕ × Fin 3 | p.1 < yVal33 p.2} =
        ⋃ j : Fin 3, A j ×ˢ ({j} : Set (Fin 3)) := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff, A]
      constructor
      · intro h
        exact ⟨p.2, h, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact hj
    have hpair : Pairwise (Disjoint on fun j : Fin 3 => A j ×ˢ ({j} : Set (Fin 3))) := by
      intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      rintro p ⟨_, hi⟩ ⟨_, hj⟩
      simp only [Set.mem_singleton_iff] at hi hj
      exact hij (hi.symm.trans hj)
    have hmeas : ∀ j : Fin 3,
        MeasurableSet (A j ×ˢ ({j} : Set (Fin 3))) := by
      intro j
      exact MeasurableSet.prod (Set.to_countable _).measurableSet (measurableSet_singleton j)
    rw [hE, measureReal_iUnion_fintype hpair hmeas]
    simp only [measureReal_prod_prod]
    rw [Fin.sum_univ_three]
    have h0 : geomMeasure33.real (A 0) = 0 := by
      have : A 0 = {x : ℕ | x < 1} := by
        ext x
        simp [A, yVal33]
      rw [this, geomMeasure33_real_Iio_one]
    have h1 : geomMeasure33.real (A 1) = 1 / 3 := by
      have : A 1 = {x : ℕ | x < 2} := by
        ext x
        simp [A, yVal33]
      rw [this, geomMeasure33_real_Iio_two]
    have h2 : geomMeasure33.real (A 2) = 5 / 9 := by
      have : A 2 = {x : ℕ | x < 3} := by
        ext x
        simp [A, yVal33]
        omega
      rw [this, geomMeasure33_real_Iio_three]
    have hy0 : yMeasure33.real ({0} : Set (Fin 3)) = 1 / 3 := yMeasure33_real_singleton 0
    have hy1 : yMeasure33.real ({1} : Set (Fin 3)) = 1 / 3 := yMeasure33_real_singleton 1
    have hy2 : yMeasure33.real ({2} : Set (Fin 3)) = 1 / 3 := yMeasure33_real_singleton 2
    rw [h0, h1, h2, hy0, hy1, hy2]
    norm_num

theorem p3_3 : p3_3_stmt := ⟨p3_3_1, p3_3_2, p3_3_3⟩

end

end awesome_exams.ma212.midterm.y2022_fall.p3_3
