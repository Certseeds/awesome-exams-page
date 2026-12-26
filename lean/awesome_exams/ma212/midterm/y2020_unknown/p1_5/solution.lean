module

public import awesome_exams.ma212.midterm.y2020_unknown.p1_5.statement
import Aesop.Main
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Topology.UniformSpace.Uniformizable

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2020_unknown.p1_5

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
        · exact Or.inl (lt_of_le_of_ne hy (fun hmy => h hmy.symm))
      · rintro (h | h)
        · linarith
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
      (gaussianReal m v).real (Set.Iic m) :=
    hIci.symm.trans hsymm
  have h2 : 2 * (gaussianReal m v).real (Set.Iic m) = 1 := by
    rw [← hcompl, hIoi_eq]
    ring
  linarith

theorem p1_5 : p1_5_stmt := by
  have hP : IsProbabilityMeasure normalPair15 := by
    unfold normalPair15
    infer_instance
  constructor
  · exact hP
  · let P : Measure (ℝ × ℝ) := normalPair15
    haveI : IsProbabilityMeasure P := hP
    let X : (ℝ × ℝ) → ℝ := fun p => p.1
    let Y : (ℝ × ℝ) → ℝ := fun p => p.2
    have hX : HasLaw X (gaussianReal 0 1) P := by
      refine ⟨measurable_fst.aemeasurable, ?_⟩
      unfold P normalPair15
      exact measurePreserving_fst.map_eq
    have hY : HasLaw Y (gaussianReal 1 1) P := by
      refine ⟨measurable_snd.aemeasurable, ?_⟩
      unfold P normalPair15
      exact measurePreserving_snd.map_eq
    have hIndep : IndepFun X Y P := by
      have h := indepFun_prod (μ := gaussianReal 0 1) (ν := gaussianReal 1 1)
        (X := id) (Y := id) measurable_id measurable_id
      simpa [P, normalPair15, X, Y, Function.comp_def] using h
    have hSum : P.map (fun p : ℝ × ℝ => p.1 + p.2) = gaussianReal 1 2 := by
      have h := gaussianReal_add_gaussianReal_of_indepFun
        (m₁ := 0) (m₂ := 1) (v₁ := 1) (v₂ := 1) hIndep hX hY
      have h01 : (0 : ℝ) + 1 = 1 := by norm_num
      have hvv : (1 : ℝ≥0) + 1 = 2 := by norm_num
      rw [h01, hvv] at h
      have hcongr : (fun p : ℝ × ℝ => p.1 + p.2) = X + Y := by
        funext p
        rfl
      rwa [hcongr]
    have hmeas : Measurable (fun p : ℝ × ℝ => p.1 + p.2) :=
      measurable_fst.add measurable_snd
    have hset : {p : ℝ × ℝ | p.1 + p.2 ≤ 1} =
        (fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Set.Iic (1 : ℝ) := rfl
    rw [hset, ← map_measureReal_apply hmeas measurableSet_Iic, hSum]
    exact gaussianReal_real_Iic_self (m := 1) (v := 2) (by norm_num)

end

end awesome_exams.ma212.midterm.y2020_unknown.p1_5
