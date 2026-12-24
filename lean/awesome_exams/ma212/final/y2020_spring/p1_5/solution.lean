module

public import awesome_exams.ma212.final.y2020_spring.p1_5.statement
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false

namespace awesome_exams.ma212.final.y2020_spring.p1_5

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

theorem p1_5 : p1_5_stmt := by
  intro m hm mean v hv K
  change (K * (∫ x : Fin (m + 1) → ℝ, diffSquares15 m x
      ∂(productGaussian15 (m + 1) mean v)) = (v : ℝ)) ↔
    K = 1 / (2 * (m : ℝ))
  let P : Measure (Fin (m + 1) → ℝ) := productGaussian15 (m + 1) mean v
  haveI : IsProbabilityMeasure P := by
    dsimp only [P, productGaussian15]
    infer_instance
  have hbase : MemLp (fun y : ℝ => y) 2 (gaussianReal mean v) := by
    exact memLp_id_gaussianReal (μ := mean) (v := v) (2 : ℝ≥0)
  have hmem_coord : ∀ i : Fin (m + 1), MemLp (fun x : Fin (m + 1) → ℝ => x i) 2 P := by
    intro i
    have hmp := measurePreserving_eval (fun _ : Fin (m + 1) => gaussianReal mean v) i
    have h := hbase.comp_measurePreserving hmp
    simpa [P, productGaussian15, Function.comp_def] using h
  have hmean_coord : ∀ i : Fin (m + 1), ∫ x : Fin (m + 1) → ℝ, x i ∂P = mean := by
    intro i
    have hmap : P.map (Function.eval i) = gaussianReal mean v := by
      have h := (measurePreserving_eval (fun _ : Fin (m + 1) => gaussianReal mean v) i).map_eq
      simpa [P, productGaussian15] using h
    have hφ : AEMeasurable (Function.eval i) P := (measurable_pi_apply i).aemeasurable
    have hfm : AEStronglyMeasurable (fun y : ℝ => y) (P.map (Function.eval i)) := by
      rw [hmap]; exact measurable_id.aestronglyMeasurable
    have h := integral_map hφ hfm
    rw [hmap, integral_id_gaussianReal] at h
    exact h.symm
  have hvar_coord : ∀ i : Fin (m + 1), variance (fun x : Fin (m + 1) → ℝ => x i) P = (v : ℝ) := by
    intro i
    have hmp := measurePreserving_eval (fun _ : Fin (m + 1) => gaussianReal mean v) i
    have h := hmp.variance_fun_comp (μ := P) (f := fun y : ℝ => y)
      (by fun_prop : AEMeasurable (fun y : ℝ => y) (gaussianReal mean v))
    simpa [Function.comp_def, P, productGaussian15] using h
  have hindep : iIndepFun (fun (i : Fin (m + 1)) (x : Fin (m + 1) → ℝ) => x i) P := by
    have h := iIndepFun_pi (μ := fun _ : Fin (m + 1) => gaussianReal mean v)
      (X := fun _ : Fin (m + 1) => (fun y : ℝ => y))
      (fun _ => (measurable_id.aemeasurable : AEMeasurable (fun y : ℝ => y)
        (gaussianReal mean v)))
    simpa [P, productGaussian15] using h
  have hcov_zero : ∀ i j : Fin (m + 1), i ≠ j →
      covariance (fun x : Fin (m + 1) → ℝ => x i)
        (fun x : Fin (m + 1) → ℝ => x j) P = 0 := by
    intro i j hij
    have h := hindep.indepFun hij
    exact h.covariance_eq_zero (hmem_coord i) (hmem_coord j)
  have hsq_each : ∀ i : Fin m,
      ∫ x : Fin (m + 1) → ℝ, (x i.succ - x i.castSucc) ^ 2 ∂P = 2 * (v : ℝ) := by
    intro i
    let d : (Fin (m + 1) → ℝ) → ℝ := fun x => x i.succ - x i.castSucc
    have hmemD : MemLp d 2 P := (hmem_coord i.succ).sub (hmem_coord i.castSucc)
    have hne : i.succ ≠ i.castSucc := by
      intro h
      have hv' := congrArg Fin.val h
      simp at hv'
    have hmeanD : ∫ x : Fin (m + 1) → ℝ, d x ∂P = 0 := by
      have hi := (hmem_coord i.succ).integrable (by norm_num : (1 : ENNReal) ≤ 2)
      have hj := (hmem_coord i.castSucc).integrable (by norm_num : (1 : ENNReal) ≤ 2)
      rw [show d = fun x : Fin (m + 1) → ℝ => x i.succ - x i.castSucc from rfl]
      rw [integral_sub hi hj, hmean_coord i.succ, hmean_coord i.castSucc]
      ring
    have hcov0 : covariance (fun x : Fin (m + 1) → ℝ => x i.succ)
        (fun x : Fin (m + 1) → ℝ => x i.castSucc) P = 0 :=
      hcov_zero i.succ i.castSucc hne
    have hvarD : variance d P = 2 * (v : ℝ) := by
      have h := variance_sub (μ := P) (X := fun x : Fin (m + 1) → ℝ => x i.succ)
        (Y := fun x : Fin (m + 1) → ℝ => x i.castSucc)
        (hmem_coord i.succ) (hmem_coord i.castSucc)
      rw [hvar_coord i.succ, hvar_coord i.castSucc, hcov0] at h
      have hd : (fun x : Fin (m + 1) → ℝ => x i.succ) -
          (fun x : Fin (m + 1) → ℝ => x i.castSucc) = d := by
        funext x; rfl
      rw [hd] at h
      rw [h]
      ring
    have hvEq := variance_eq_sub hmemD
    simp only [Pi.pow_apply] at hvEq
    rw [hvarD, hmeanD] at hvEq
    norm_num at hvEq
    exact hvEq.symm
  have hintD : ∀ i : Fin m, Integrable
      (fun x : Fin (m + 1) → ℝ => (x i.succ - x i.castSucc) ^ 2) P := by
    intro i
    have h := ((hmem_coord i.succ).sub (hmem_coord i.castSucc)).integrable_sq
    simpa [Pi.pow_apply] using h
  have hIntegral : ∫ x : Fin (m + 1) → ℝ, diffSquares15 m x ∂P =
      2 * (m : ℝ) * (v : ℝ) := by
    unfold diffSquares15
    rw [integral_finsetSum _ (fun i _ => hintD i)]
    simp only [hsq_each]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hmR : (m : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    linarith
  have hvR : (v : ℝ) ≠ 0 := by
    exact_mod_cast hv
  have hP : P = productGaussian15 (m + 1) mean v := rfl
  rw [← hP, hIntegral]
  constructor
  · intro hK
    field_simp [hmR, hvR] at hK ⊢
    linarith [hK]
  · intro hK
    subst hK
    field_simp [hmR, hvR]

end

end awesome_exams.ma212.final.y2020_spring.p1_5
