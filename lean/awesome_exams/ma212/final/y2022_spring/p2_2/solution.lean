module

public import awesome_exams.ma212.final.y2022_spring.p2_2.statement
import Mathlib.Order.CompletePartialOrder
import Mathlib.Topology.UniformSpace.Uniformizable
import Aesop.Main
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2022_spring.p2_2

open MeasureTheory ProbabilityTheory
open scoped NNReal

public section

theorem p2_2 : p2_2_stmt := by
  intro Ω _ P _ μ v X Y hv hLaw
  let ν : Measure ℝ := gaussianReal μ v
  let Q : Measure (ℝ × ℝ) := jointLaw22 μ v
  haveI : IsProbabilityMeasure Q := by
    dsimp only [Q, jointLaw22, ν]
    infer_instance
  have hvne : v ≠ 0 := by
    intro h
    have : (v : ℝ) = 0 := by simp [h]
    linarith
  have : NullSingletonClass ν := nullSingletonClass_gaussianReal hvne
  let H : Set (ℝ × ℝ) := {p | p.1 < p.2}
  let H' : Set (ℝ × ℝ) := {p | p.2 < p.1}
  let D : Set (ℝ × ℝ) := {p | p.1 = p.2}
  have hH : MeasurableSet H := measurableSet_lt measurable_fst measurable_snd
  have hH' : MeasurableSet H' := measurableSet_lt measurable_snd measurable_fst
  have hD : MeasurableSet D := measurableSet_eq_fun measurable_fst measurable_snd
  have hdiag_Q : Q D = 0 := by
    dsimp only [Q, jointLaw22, ν]
    rw [Measure.prod_apply_symm hD]
    have hzero : ∀ y : ℝ, gaussianReal μ v ((fun x : ℝ => (x, y)) ⁻¹' D) = 0 := by
      intro y
      have hset : (fun x : ℝ => (x, y)) ⁻¹' D = {y} := by
        ext x
        simp [D]
      rw [hset]
      exact measure_singleton y
    simp [hzero]
  have hDreal : Q.real D = 0 := by
    rw [measureReal_def, hdiag_Q, ENNReal.toReal_zero]
  have hswap : Q.map Prod.swap = Q := by
    dsimp only [Q, jointLaw22, ν]
    exact Measure.prod_swap
  have hH'eqH : Q.real H' = Q.real H := by
    have hpre : Prod.swap ⁻¹' H = H' := by
      ext p
      simp [H, H']
    calc Q.real H' = Q.real (Prod.swap ⁻¹' H) := by rw [hpre]
      _ = (Q.map Prod.swap).real H := (map_measureReal_apply measurable_swap hH).symm
      _ = Q.real H := by rw [hswap]
  have hunion : H ∪ H' = Dᶜ := by
    ext p
    simp only [H, H', D, Set.mem_union, Set.mem_ofPred_eq, Set.mem_compl_iff]
    constructor
    · rintro (h | h) <;> linarith
    · intro hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl h
      · exact Or.inr h
  have hdisj : Disjoint H H' := by
    rw [Set.disjoint_left]
    intro p hp hp'
    simp only [H, H', Set.mem_ofPred_eq] at hp hp'
    linarith
  have hunion_real : Q.real (H ∪ H') = 1 := by
    rw [hunion, probReal_compl_eq_one_sub hD, hDreal, sub_zero]
  have hsum : Q.real (H ∪ H') = Q.real H + Q.real H' :=
    measureReal_union hdisj hH'
  have hhalf : Q.real H = 1 / 2 := by linarith
  have hprob : prob P {ω | X ω < Y ω} = Q.real H := by
    dsimp only [prob, Q, H]
    have h := hLaw.measureReal_eq (p := fun p : ℝ × ℝ => p.1 < p.2)
      (measurableSet_lt measurable_fst measurable_snd)
    simpa using h
  rw [hprob, hhalf]

end

end awesome_exams.ma212.final.y2022_spring.p2_2
