module

public import awesome_exams.ma212.midterm.y2021_spring.p2_7.statement
import Aesop.Main
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Topology.UniformSpace.Uniformizable

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2021_spring.p2_7

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

private lemma gaussianReal_real_Iic_self {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal m v).real (Set.Iic m) = 1 / 2 := by
  haveI : NullSingletonClass (gaussianReal m v) := nullSingletonClass_gaussianReal hv
  have hmap : (gaussianReal m v).map (fun y : ℝ => 2 * m - y) = gaussianReal m v := by
    have h := gaussianReal_map_const_sub (μ := m) (v := v) (2 * m)
    simpa [show 2 * m - m = m by ring] using h
  have hpre : (fun y : ℝ => 2 * m - y) ⁻¹' Set.Iic m = Set.Ici m := by
    ext y
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici]
    constructor <;> intro h <;> linarith
  have hsymm : (gaussianReal m v).real (Set.Ici m) = (gaussianReal m v).real (Set.Iic m) := by
    have h := map_measureReal_apply (μ := gaussianReal m v)
      (f := fun y : ℝ => 2 * m - y) (measurable_const.sub measurable_id)
      (measurableSet_Iic : MeasurableSet (Set.Iic m))
    rw [hmap, hpre] at h
    exact h.symm
  have hIci : (gaussianReal m v).real (Set.Ici m) = (gaussianReal m v).real (Set.Ioi m) := by
    have hIci_eq : Set.Ici m = Set.Ioi m ∪ ({m} : Set ℝ) := by
      ext y
      simp only [Set.mem_Ici, Set.mem_union, Set.mem_Ioi, Set.mem_singleton_iff]
      constructor
      · intro hy
        by_cases h : y = m
        · exact Or.inr h
        · exact Or.inl (lt_of_le_of_ne hy (Ne.symm h))
      · rintro (h | h)
        · exact le_of_lt h
        · exact le_of_eq h.symm
    have hdisj : Disjoint (Set.Ioi m) ({m} : Set ℝ) := by
      rw [Set.disjoint_left]
      intro y hy hmem
      rw [Set.mem_singleton_iff] at hmem
      rw [hmem] at hy
      exact (lt_irrefl m) hy
    have hmeas : MeasurableSet ({m} : Set ℝ) := measurableSet_singleton m
    rw [hIci_eq, measureReal_union hdisj hmeas]
    simp [Measure.real]
  have hcompl : (gaussianReal m v).real (Set.Iic m) +
      (gaussianReal m v).real (Set.Ioi m) = 1 := by
    have h := measureReal_add_measureReal_compl (μ := gaussianReal m v)
      (s := Set.Iic m) measurableSet_Iic
    have hset : (Set.Iic m)ᶜ = Set.Ioi m := by
      ext y
      simp only [Set.mem_compl_iff, Set.mem_Iic, Set.mem_Ioi, not_le]
    rw [hset, probReal_univ] at h
    exact h
  have hIoi_eq : (gaussianReal m v).real (Set.Ioi m) =
      (gaussianReal m v).real (Set.Iic m) := hIci.symm.trans hsymm
  have h2 : 2 * (gaussianReal m v).real (Set.Iic m) = 1 := by
    rw [← hcompl, hIoi_eq]
    ring
  linarith

theorem p2_7 : p2_7_stmt := by
  have hP : IsProbabilityMeasure normalPair27 := by
    unfold normalPair27
    infer_instance
  constructor
  · exact hP
  · let P : Measure (ℝ × ℝ) := normalPair27
    haveI : IsProbabilityMeasure P := hP
    let X : (ℝ × ℝ) → ℝ := fun p => p.1
    let Y : (ℝ × ℝ) → ℝ := fun p => p.2
    have hX : HasLaw X (gaussianReal (0 : ℝ) (1 : ℝ≥0)) P := by
      refine ⟨measurable_fst.aemeasurable, ?_⟩
      unfold P normalPair27
      exact measurePreserving_fst.map_eq
    have hY : HasLaw Y (gaussianReal (1 : ℝ) (1 : ℝ≥0)) P := by
      refine ⟨measurable_snd.aemeasurable, ?_⟩
      unfold P normalPair27
      exact measurePreserving_snd.map_eq
    have hIndep : IndepFun X Y P := by
      have h := indepFun_prod (μ := gaussianReal (0 : ℝ) (1 : ℝ≥0))
        (ν := gaussianReal (1 : ℝ) (1 : ℝ≥0))
        (X := id) (Y := id) measurable_id measurable_id
      simpa [P, normalPair27, X, Y, Function.comp_def] using h
    have hSum : P.map (fun p : ℝ × ℝ => p.1 + p.2) = gaussianReal 1 2 := by
      have h := gaussianReal_add_gaussianReal_of_indepFun
        (m₁ := (0 : ℝ)) (m₂ := (1 : ℝ)) (v₁ := (1 : ℝ≥0)) (v₂ := (1 : ℝ≥0))
        hIndep hX hY
      have h01 : (0 : ℝ) + 1 = 1 := by norm_num
      have hvv : (1 : ℝ≥0) + 1 = 2 := by norm_num
      rw [h01, hvv] at h
      have hfun : X + Y = fun p : ℝ × ℝ => p.1 + p.2 := by
        funext p
        rfl
      rwa [hfun] at h
    have hmeas : Measurable (fun p : ℝ × ℝ => p.1 + p.2) :=
      measurable_fst.add measurable_snd
    have hset : {p : ℝ × ℝ | p.1 + p.2 ≤ 1} =
        (fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Set.Iic (1 : ℝ) := rfl
    rw [hset, ← map_measureReal_apply hmeas measurableSet_Iic, hSum]
    exact gaussianReal_real_Iic_self (m := 1) (v := 2) (by norm_num)

end

end awesome_exams.ma212.midterm.y2021_spring.p2_7
