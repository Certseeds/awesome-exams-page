module

public import awesome_exams.ma212.midterm.y2023_fall.p2_4.statement
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Topology.UniformSpace.Uniformizable

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2023_fall.p2_4

open MeasureTheory
open scoped NNReal

@[expose] public section

private lemma preimage_Iic_one :
    ((Nat.cast : ℕ → ℝ) ⁻¹' Set.Iic (1 : ℝ)) = ({0, 1} : Finset ℕ) := by
  ext n
  simp only [Set.mem_preimage, Set.mem_Iic, Finset.coe_insert, Finset.coe_singleton,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    have hn : n ≤ 1 := by exact_mod_cast h
    omega
  · rintro (rfl | rfl) <;> norm_num

private lemma poisson_exp_neg_log_two :
    Real.exp (-((Real.toNNReal (Real.log 2) : ℝ≥0) : ℝ)) = 1 / 2 := by
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  have hr : (Real.toNNReal (Real.log 2) : ℝ) = Real.log 2 := Real.coe_toNNReal _ hlog2
  rw [hr, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

theorem p2_4 : p2_4_stmt := by
  haveI hprob : IsProbabilityMeasure poissonLog2_24 := by
    unfold poissonLog2_24
    infer_instance
  have hmap : poissonRealLog2_24.real (Set.Iic (1 : ℝ)) =
      poissonLog2_24.real ((Nat.cast : ℕ → ℝ) ⁻¹' Set.Iic 1) := by
    unfold poissonRealLog2_24
    exact map_measureReal_apply measurable_from_nat measurableSet_Iic
  have h0 : poissonLog2_24.real ({0} : Set ℕ) = 1 / 2 := by
    unfold poissonLog2_24
    rw [ProbabilityTheory.poissonMeasure_real_singleton]
    rw [poisson_exp_neg_log_two]
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    rw [Real.coe_toNNReal _ hlog2]
    simp
  have h1 : poissonLog2_24.real ({1} : Set ℕ) = Real.log 2 / 2 := by
    unfold poissonLog2_24
    rw [ProbabilityTheory.poissonMeasure_real_singleton]
    rw [poisson_exp_neg_log_two]
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    rw [Real.coe_toNNReal _ hlog2]
    simp
    ring
  have hsum : poissonLog2_24.real ({0, 1} : Finset ℕ) =
      poissonLog2_24.real ({0} : Set ℕ) + poissonLog2_24.real ({1} : Set ℕ) := by
    rw [← sum_measureReal_singleton (μ := poissonLog2_24) ({0, 1} : Finset ℕ)]
    simp [Finset.sum_insert, Finset.mem_singleton]
  refine ⟨hprob, ?_⟩
  rw [hmap, preimage_Iic_one]
  change poissonLog2_24.real ({0, 1} : Finset ℕ) = (1 + Real.log 2) / 2
  rw [hsum, h0, h1]
  ring

end

end awesome_exams.ma212.midterm.y2023_fall.p2_4
