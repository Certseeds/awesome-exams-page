module

public import awesome_exams.ma212.final.y2020_spring.p2_10.statement
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.unusedSimpArgs false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false

namespace awesome_exams.ma212.final.y2020_spring.p2_10

public section

open MeasureTheory ProbabilityTheory

theorem p2_10 : p2_10_stmt := by
  intro ν _ hν2 hvarν
  change (∫ x : Fin 10 → ℝ, statistic210 x ∂(Measure.pi (fun _ : Fin 10 => ν))) = 27
  let P : Measure (Fin 10 → ℝ) := Measure.pi (fun _ : Fin 10 => ν)
  haveI : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  let m : ℝ := ∫ y : ℝ, y ∂ν
  have hmem_coord : ∀ i : Fin 10, MemLp (fun x : Fin 10 → ℝ => x i) 2 P := by
    intro i
    have h := hν2.comp_measurePreserving (measurePreserving_eval (fun _ : Fin 10 => ν) i)
    simpa [P, Function.comp_def] using h
  have hm_coord : ∀ i : Fin 10, ∫ x : Fin 10 → ℝ, x i ∂P = m := by
    intro i
    have hmap : P.map (Function.eval i) = ν :=
      (measurePreserving_eval (fun _ : Fin 10 => ν) i).map_eq
    have hφ : AEMeasurable (Function.eval i) P := (measurable_pi_apply i).aemeasurable
    have hfm : AEStronglyMeasurable (fun y : ℝ => y) (P.map (Function.eval i)) := by
      rw [hmap]; exact measurable_id.aestronglyMeasurable
    have hint := integral_map hφ hfm
    rw [hmap] at hint
    exact hint.symm
  have hvar_sq_ν : ∫ y : ℝ, y ^ 2 ∂ν = 3 + m ^ 2 := by
    have hv := variance_eq_sub hν2
    simp only [Pi.pow_apply, id_eq] at hv
    have hmean : (∫ y : ℝ, y ∂ν) = m := rfl
    rw [hvarν, hmean] at hv
    linarith
  have hsq_coord : ∀ i : Fin 10, ∫ x : Fin 10 → ℝ, (x i) ^ 2 ∂P = 3 + m ^ 2 := by
    intro i
    have hmap : P.map (Function.eval i) = ν :=
      (measurePreserving_eval (fun _ : Fin 10 => ν) i).map_eq
    have hφ : AEMeasurable (Function.eval i) P := (measurable_pi_apply i).aemeasurable
    have hfm : AEStronglyMeasurable (fun y : ℝ => y ^ 2) (P.map (Function.eval i)) := by
      rw [hmap]; exact (measurable_id.pow_const 2).aestronglyMeasurable
    have hint := integral_map hφ hfm
    rw [hmap] at hint
    rw [← hint, hvar_sq_ν]
  have hmem_sum : MemLp (fun x : Fin 10 → ℝ => ∑ i : Fin 10, x i) 2 P := by
    have h := memLp_finsetSum Finset.univ (f := fun i : Fin 10 => fun x : Fin 10 → ℝ => x i)
      (fun i _ => hmem_coord i)
    simpa using h
  have hint_coord : ∀ i : Fin 10, Integrable (fun x : Fin 10 → ℝ => x i) P := by
    intro i
    exact (hmem_coord i).integrable (by norm_num)
  have hm_sum : ∫ x : Fin 10 → ℝ, (∑ i : Fin 10, x i) ∂P = 10 * m := by
    rw [integral_finsetSum _ (fun i _ => hint_coord i)]
    simp only [hm_coord]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hmem_sm : MemLp sampleMean210 2 P := by
    have h := hmem_sum.const_mul (1 / 10 : ℝ)
    unfold sampleMean210
    simpa using h
  have hm_sm : ∫ x : Fin 10 → ℝ, sampleMean210 x ∂P = m := by
    change (∫ x : Fin 10 → ℝ, (1 / 10 : ℝ) * (∑ i : Fin 10, x i) ∂P) = m
    rw [integral_const_mul, hm_sum]
    ring
  have hvsum : variance (fun x : Fin 10 → ℝ => ∑ i : Fin 10, x i) P = 10 * 3 := by
    have h := variance_sum_pi (μ := fun _ : Fin 10 => ν)
      (X := fun _ : Fin 10 => (fun y : ℝ => y)) (fun _ => hν2)
    rw [show (∑ i : Fin 10, (fun ω : Fin 10 → ℝ => ω i)) =
        (fun x : Fin 10 → ℝ => ∑ i : Fin 10, x i) from by funext x; simp] at h
    rw [show (Measure.pi (fun _ : Fin 10 => ν)) = P from rfl] at h
    rw [hvarν] at h
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using h
  have hvar_sm : variance sampleMean210 P = 3 / 10 := by
    change variance (fun x : Fin 10 → ℝ => (1 / 10 : ℝ) * (∑ i : Fin 10, x i)) P = 3 / 10
    rw [variance_const_mul, hvsum]
    norm_num
  have hsq_sm : ∫ x : Fin 10 → ℝ, (sampleMean210 x) ^ 2 ∂P = 3 / 10 + m ^ 2 := by
    have hv := variance_eq_sub hmem_sm
    simp only [Pi.pow_apply] at hv
    rw [hm_sm, hvar_sm] at hv
    linarith
  have hsumsq_int : Integrable (fun x : Fin 10 → ℝ => ∑ i : Fin 10, (x i) ^ 2) P := by
    have h := integrable_finsetSum Finset.univ
      (f := fun i : Fin 10 => fun x : Fin 10 → ℝ => (x i) ^ 2)
      (fun i _ => (hmem_coord i).integrable_sq)
    simpa using h
  have hsumsq : ∫ x : Fin 10 → ℝ, (∑ i : Fin 10, (x i) ^ 2) ∂P = 10 * (3 + m ^ 2) := by
    rw [integral_finsetSum _ (fun i _ => (hmem_coord i).integrable_sq)]
    simp only [hsq_coord]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hsm2_int : Integrable (fun x : Fin 10 → ℝ => 10 * (sampleMean210 x) ^ 2) P := by
    have h := hmem_sm.integrable_sq.const_mul (10 : ℝ)
    simpa [Pi.pow_apply] using h
  unfold statistic210
  rw [integral_sub hsumsq_int hsm2_int]
  rw [integral_const_mul]
  rw [hsumsq, hsq_sm]
  norm_num
  ring

end

end awesome_exams.ma212.final.y2020_spring.p2_10
