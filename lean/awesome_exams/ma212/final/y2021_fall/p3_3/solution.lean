module

public import awesome_exams.ma212.final.y2021_fall.p3_3.statement
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.unusedSimpArgs false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.final.y2021_fall.p3_3

open MeasureTheory ProbabilityTheory

public section

private instance bivar33_isProbabilityMeasure : IsProbabilityMeasure bivar33 := by
  unfold bivar33
  infer_instance

private instance bivar33_isFiniteMeasure : IsFiniteMeasure bivar33 := by
  unfold bivar33
  infer_instance

private instance bivar33_isGaussian : IsGaussian bivar33 := by
  unfold bivar33
  infer_instance

private lemma cov33_posSemidef : cov33.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · refine Matrix.IsHermitian.ext ?_
    intro i j
    fin_cases i <;> fin_cases j <;> simp [cov33]
  · intro x
    have hstar : star x = x := by
      funext i
      simp
    rw [hstar]
    have hcalc : x ⬝ᵥ cov33.mulVec x = (3 * x 0 - 2 * x 1) ^ 2 + 12 * (x 1) ^ 2 := by
      simp [cov33, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    rw [hcalc]
    positivity

private lemma coord_mean (i : Fin 2) :
    (∫ z : EuclideanSpace ℝ (Fin 2), z i ∂bivar33) = mean33 i := by
  have hmp := measurePreserving_eval_multivariateGaussian
    (μ := mean33) (S := cov33) cov33_posSemidef (i := i)
  have h := hmp.hasLaw.integral_eq
  rw [integral_id_gaussianReal] at h
  simpa [bivar33] using h

private lemma coord_variance (i : Fin 2) :
    variance (fun z : EuclideanSpace ℝ (Fin 2) => z i) bivar33 = cov33 i i := by
  have h := variance_eval_multivariateGaussian
    (μ := mean33) (S := cov33) cov33_posSemidef i
  simpa [bivar33] using h

private lemma coord_covariance (i j : Fin 2) :
    covariance (fun z : EuclideanSpace ℝ (Fin 2) => z i)
      (fun z : EuclideanSpace ℝ (Fin 2) => z j) bivar33 = cov33 i j := by
  have h := covariance_eval_multivariateGaussian
    (μ := mean33) (S := cov33) cov33_posSemidef i j
  simpa [bivar33] using h

private lemma coord_memLp (i : Fin 2) :
    MemLp (fun z : EuclideanSpace ℝ (Fin 2) => z i) 2 bivar33 := by
  have hmp := measurePreserving_eval_multivariateGaussian
    (μ := mean33) (S := cov33) cov33_posSemidef (i := i)
  have hlaw : HasLaw (fun z : EuclideanSpace ℝ (Fin 2) => z i)
      (gaussianReal (mean33 i) (cov33 i i).toNNReal) bivar33 := by
    simpa [bivar33] using hmp.hasLaw
  exact hlaw.memLp (IsGaussian.memLp_two_id (μ := gaussianReal (mean33 i) (cov33 i i).toNNReal))

private lemma Z33_eq_linear :
    Z33 = fun z : EuclideanSpace ℝ (Fin 2) =>
      (1 / 3 : ℝ) * z 0 + (1 / 2 : ℝ) * z 1 := by
  funext z
  unfold Z33
  ring

private lemma X33_eq_coord :
    X33 = fun z : EuclideanSpace ℝ (Fin 2) => z 0 := rfl

private lemma covariance_X33_Z33 :
    covariance X33 Z33 bivar33 = 0 := by
  rw [X33_eq_coord, Z33_eq_linear]
  have hm0 := coord_memLp 0
  have hm1 := coord_memLp 1
  have hfun : (fun z : EuclideanSpace ℝ (Fin 2) =>
      (1 / 3 : ℝ) * z 0 + (1 / 2 : ℝ) * z 1) =
      (fun z : EuclideanSpace ℝ (Fin 2) => (1 / 3 : ℝ) * z 0) +
      (fun z : EuclideanSpace ℝ (Fin 2) => (1 / 2 : ℝ) * z 1) := by
    funext z
    rfl
  rw [hfun]
  rw [covariance_add_right hm0 (hm0.const_mul (1 / 3)) (hm1.const_mul (1 / 2))]
  rw [covariance_const_mul_right (1 / 3), covariance_const_mul_right (1 / 2)]
  have h01 : covariance (fun z : EuclideanSpace ℝ (Fin 2) => z 0)
      (fun z : EuclideanSpace ℝ (Fin 2) => z 1) bivar33 = -6 := by
    have h := coord_covariance 0 1
    simpa [cov33] using h
  have h00 : covariance (fun z : EuclideanSpace ℝ (Fin 2) => z 0)
      (fun z : EuclideanSpace ℝ (Fin 2) => z 0) bivar33 = 9 := by
    rw [covariance_self hm0.aemeasurable]
    have h := coord_variance 0
    simpa [cov33] using h
  rw [h00, h01]
  ring

private lemma pair_hasGaussianLaw :
    HasGaussianLaw (fun z : EuclideanSpace ℝ (Fin 2) => (X33 z, Z33 z)) bivar33 := by
  let Lx : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let Lz : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (1 / 3 : ℝ) • EuclideanSpace.proj (0 : Fin 2) +
      (1 / 2 : ℝ) • EuclideanSpace.proj (1 : Fin 2)
  let Lpair : EuclideanSpace ℝ (Fin 2) →L[ℝ] (ℝ × ℝ) := Lx.prod Lz
  have hbase : HasGaussianLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) bivar33 :=
    IsGaussian.hasGaussianLaw_id
  have h := hbase.map_fun Lpair
  have hfun : (fun z : EuclideanSpace ℝ (Fin 2) => Lpair (id z)) =
      fun z : EuclideanSpace ℝ (Fin 2) => (X33 z, Z33 z) := by
    funext z
    apply Prod.ext
    · simp [Lpair, Lx, EuclideanSpace.coe_proj, X33]
    · simp [Lpair, Lz, EuclideanSpace.coe_proj, Z33, ContinuousLinearMap.prod_apply]
      ring
  rw [hfun] at h
  exact h

theorem p3_3_1 : p3_3_1_stmt := by
  constructor
  · rw [Z33_eq_linear]
    have hm0 := coord_memLp 0
    have hm1 := coord_memLp 1
    have hint0 : Integrable (fun z : EuclideanSpace ℝ (Fin 2) => (1 / 3 : ℝ) * z 0) bivar33 :=
      (hm0.integrable one_le_two).const_mul (1 / 3)
    have hint1 : Integrable (fun z : EuclideanSpace ℝ (Fin 2) => (1 / 2 : ℝ) * z 1) bivar33 :=
      (hm1.integrable one_le_two).const_mul (1 / 2)
    rw [integral_add hint0 hint1, integral_const_mul, integral_const_mul,
      coord_mean 0, coord_mean 1]
    simp [mean33]
  · rw [Z33_eq_linear]
    have hm0 := coord_memLp 0
    have hm1 := coord_memLp 1
    rw [variance_fun_add (hm0.const_mul (1 / 3)) (hm1.const_mul (1 / 2))]
    rw [variance_const_mul, variance_const_mul]
    rw [covariance_const_mul_left, covariance_const_mul_right]
    have hvar0 : variance (fun z : EuclideanSpace ℝ (Fin 2) => z 0) bivar33 = 9 := by
      have h := coord_variance 0
      simpa [cov33] using h
    have hvar1 : variance (fun z : EuclideanSpace ℝ (Fin 2) => z 1) bivar33 = 16 := by
      have h := coord_variance 1
      simpa [cov33] using h
    have hcov01 : covariance (fun z : EuclideanSpace ℝ (Fin 2) => z 0)
        (fun z : EuclideanSpace ℝ (Fin 2) => z 1) bivar33 = -6 := by
      have h := coord_covariance 0 1
      simpa [cov33] using h
    rw [hvar0, hvar1, hcov01]
    norm_num

theorem p3_3_2 : p3_3_2_stmt := by
  change corr33 X33 Z33 = 0
  unfold corr33
  rw [covariance_X33_Z33]
  simp

theorem p3_3_3 : p3_3_3_stmt := by
  refine ⟨p3_3_2, ?_⟩
  exact pair_hasGaussianLaw.indepFun_of_covariance_eq_zero covariance_X33_Z33

theorem p3_3 : p3_3_stmt := ⟨p3_3_1, p3_3_2, p3_3_3⟩

end

end awesome_exams.ma212.final.y2021_fall.p3_3
