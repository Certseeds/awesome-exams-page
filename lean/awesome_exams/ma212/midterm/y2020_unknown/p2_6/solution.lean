module

public import awesome_exams.ma212.midterm.y2020_unknown.p2_6.statement
import Aesop.Main
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Topology.UniformSpace.Uniformizable

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2020_unknown.p2_6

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
      (gaussianReal m v).real (Set.Iic m) :=
    hIci.symm.trans hsymm
  have h2 : 2 * (gaussianReal m v).real (Set.Iic m) = 1 := by
    rw [← hcompl, hIoi_eq]
    ring
  linarith

private lemma gaussianReal_Ioi_eq_half_iff {m a : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (h : (gaussianReal m v).real (Set.Ioi a) = 1 / 2) : a = m := by
  haveI : IsProbabilityMeasure (gaussianReal m v) := inferInstance
  have htail_m : (gaussianReal m v).real (Set.Ioi m) = 1 / 2 := by
    have hIic := gaussianReal_real_Iic_self (m := m) hv
    have hcompl := measureReal_add_measureReal_compl (μ := gaussianReal m v)
      (s := Set.Iic m) measurableSet_Iic
    have hset : (Set.Iic m)ᶜ = Set.Ioi m := by
      ext y
      simp only [Set.mem_compl_iff, Set.mem_Iic, Set.mem_Ioi, not_le]
    rw [hset, probReal_univ] at hcompl
    linarith
  have habs : volume ≪ gaussianReal m v := gaussianReal_absolutelyContinuous' m hv
  rcases lt_trichotomy a m with hlt | heq | hgt
  · exfalso
    have hsubset : Set.Ioi m ⊆ Set.Ioi a := fun x hx => lt_trans hlt hx
    have hdiff : (gaussianReal m v).real (Set.Ioi a \ Set.Ioi m) = 0 := by
      rw [measureReal_sdiff hsubset measurableSet_Ioi, h, htail_m]
      ring
    have hIoc : Set.Ioi a \ Set.Ioi m = Set.Ioc a m := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_Ioc, not_lt]
    have hzero : (gaussianReal m v) (Set.Ioc a m) = 0 := by
      rw [← hIoc]
      exact (measureReal_eq_zero_iff (by finiteness)).1 hdiff
    have hvol : volume (Set.Ioc a m) = 0 := habs (s := Set.Ioc a m) hzero
    have hpos : 0 < volume (Set.Ioc a m) := by
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    exact hpos.ne' hvol
  · exact heq
  · exfalso
    have hsubset : Set.Ioi a ⊆ Set.Ioi m := fun x hx => lt_trans hgt hx
    have hdiff : (gaussianReal m v).real (Set.Ioi m \ Set.Ioi a) = 0 := by
      rw [measureReal_sdiff hsubset measurableSet_Ioi, htail_m, h]
      ring
    have hIoc : Set.Ioi m \ Set.Ioi a = Set.Ioc m a := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_Ioc, not_lt]
    have hzero : (gaussianReal m v) (Set.Ioc m a) = 0 := by
      rw [← hIoc]
      exact (measureReal_eq_zero_iff (by finiteness)).1 hdiff
    have hvol : volume (Set.Ioc m a) = 0 := habs (s := Set.Ioc m a) hzero
    have hpos : 0 < volume (Set.Ioc m a) := by
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    exact hpos.ne' hvol

theorem p2_6 : p2_6_stmt := by
  intro mu v1 v2 hv1 hv2 hprob
  let P : Measure (ℝ × ℝ) := normalPair26 mu v1 v2
  haveI hP : IsProbabilityMeasure P := by
    unfold P normalPair26
    infer_instance
  let X : (ℝ × ℝ) → ℝ := fun p => p.1
  let Y : (ℝ × ℝ) → ℝ := fun p => p.2
  have hX : HasLaw X (gaussianReal mu v1) P := by
    refine ⟨measurable_fst.aemeasurable, ?_⟩
    unfold P normalPair26
    exact measurePreserving_fst.map_eq
  have hY : HasLaw Y (gaussianReal (2 * mu) v2) P := by
    refine ⟨measurable_snd.aemeasurable, ?_⟩
    unfold P normalPair26
    exact measurePreserving_snd.map_eq
  have hIndep : IndepFun X Y P := by
    have h := indepFun_prod (μ := gaussianReal mu v1) (ν := gaussianReal (2 * mu) v2)
      (X := id) (Y := id) measurable_id measurable_id
    simpa [P, normalPair26, X, Y, Function.comp_def] using h
  have hYneg : HasLaw (fun p : ℝ × ℝ => -Y p) (gaussianReal (-(2 * mu)) v2) P := by
    have h := gaussianReal_neg hY
    simpa [Y, Pi.neg_def] using h
  have hIndepNeg : IndepFun X (fun p : ℝ × ℝ => -Y p) P := by
    have h := hIndep.neg_right
    simpa [Pi.neg_def] using h
  have hLaw : P.map (fun p : ℝ × ℝ => p.1 - p.2) = gaussianReal (-mu) (v1 + v2) := by
    have h := gaussianReal_add_gaussianReal_of_indepFun
      (m₁ := mu) (m₂ := -(2 * mu)) (v₁ := v1) (v₂ := v2) hIndepNeg hX hYneg
    have hmean : mu + -(2 * mu) = -mu := by ring
    rw [hmean] at h
    have hfun : (fun p : ℝ × ℝ => p.1 - p.2) = X + (fun p : ℝ × ℝ => -Y p) := by
      funext p
      rfl
    rwa [hfun]
  have hmeas : Measurable (fun p : ℝ × ℝ => p.1 - p.2) := measurable_fst.sub measurable_snd
  have hprob' : (gaussianReal (-mu) (v1 + v2)).real (Set.Ici (1 : ℝ)) = 1 / 2 :=
    calc (gaussianReal (-mu) (v1 + v2)).real (Set.Ici (1 : ℝ))
        = (P.map (fun p : ℝ × ℝ => p.1 - p.2)).real (Set.Ici (1 : ℝ)) := by rw [hLaw]
      _ = P.real ((fun p : ℝ × ℝ => p.1 - p.2) ⁻¹' Set.Ici (1 : ℝ)) :=
          map_measureReal_apply hmeas measurableSet_Ici
      _ = P.real {p : ℝ × ℝ | 1 ≤ p.1 - p.2} := rfl
      _ = 1 / 2 := hprob
  have hvsum : v1 + v2 ≠ 0 := by
    have hpos : (0 : ℝ≥0) < v1 + v2 := add_pos_of_pos_of_nonneg hv1 (by positivity)
    exact ne_of_gt hpos
  have hIoi : (gaussianReal (-mu) (v1 + v2)).real (Set.Ioi (1 : ℝ)) = 1 / 2 := by
    haveI : NullSingletonClass (gaussianReal (-mu) (v1 + v2)) :=
      nullSingletonClass_gaussianReal hvsum
    have hset : Set.Ici (1 : ℝ) = Set.Ioi (1 : ℝ) ∪ ({1} : Set ℝ) := by
      ext y
      simp only [Set.mem_Ici, Set.mem_union, Set.mem_Ioi, Set.mem_singleton_iff]
      constructor
      · intro hy
        by_cases h : y = 1
        · exact Or.inr h
        · exact Or.inl (lt_of_le_of_ne hy (Ne.symm h))
      · rintro (h | h)
        · exact le_of_lt h
        · exact le_of_eq h.symm
    have hdisj : Disjoint (Set.Ioi (1 : ℝ)) ({1} : Set ℝ) := by
      rw [Set.disjoint_left]
      intro y hy hmem
      rw [Set.mem_singleton_iff] at hmem
      rw [hmem] at hy
      exact (lt_irrefl 1) hy
    have hIci_eq : (gaussianReal (-mu) (v1 + v2)).real (Set.Ici (1 : ℝ)) =
        (gaussianReal (-mu) (v1 + v2)).real (Set.Ioi (1 : ℝ)) := by
      rw [hset, measureReal_union hdisj (measurableSet_singleton 1)]
      simp [Measure.real]
    rw [← hIci_eq]
    exact hprob'
  have h1 : (1 : ℝ) = -mu :=
    gaussianReal_Ioi_eq_half_iff (m := -mu) (a := 1) (v := v1 + v2) hvsum hIoi
  linarith

end

end awesome_exams.ma212.midterm.y2020_unknown.p2_6
