module

public import awesome_exams.ma212.final.y2023_spring.p1_5.statement
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.style.longLine false

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace awesome_exams.ma212.final.y2023_spring.p1_5

public section

private lemma hasLaw_sum_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι : Type*} [Fintype ι]
    (X : ι → Ω → ℝ) (μ : ℝ) (v : NNReal)
    (hLaw : ∀ i : ι, HasLaw (X i) (gaussianReal μ v) P)
    (hIndep : iIndepFun X P) :
    HasLaw (fun ω : Ω => ∑ i : ι, X i ω)
      (gaussianReal ((Fintype.card ι : ℝ) * μ)
        ((Fintype.card ι : NNReal) * v)) P := by
  have hmeas : ∀ i : ι, AEMeasurable (X i) P := fun i => (hLaw i).aemeasurable
  have hmap : Measure.map (fun ω : Ω => ∑ i : ι, X i ω) P =
      gaussianReal ((Fintype.card ι : ℝ) * μ) ((Fintype.card ι : NNReal) * v) := by
    apply Measure.ext_of_charFun
    ext t
    rw [hIndep.charFun_map_fun_sum_eq_prod hmeas, Finset.prod_apply]
    have hprod : (∏ i : ι, charFun (Measure.map (X i) P) t) =
        ∏ _i : ι, charFun (gaussianReal μ v) t := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [(hLaw i).map_eq]
    rw [hprod, Finset.prod_const, Finset.card_univ]
    rw [charFun_gaussianReal, charFun_gaussianReal]
    rw [← Complex.exp_nat_mul]
    congr 1
    have hcard : ((Fintype.card ι : ℝ)) = ((Fintype.card ι : ℕ) : ℝ) := by norm_cast
    rw [hcard]
    push_cast
    ring
  refine ⟨Finset.aemeasurable_fun_sum _ (fun i _ => hmeas i), hmap⟩

private lemma scale_sampleMean_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (μ : ℝ) (X : Fin 4 → Ω → ℝ)
    (hLaw : ∀ i : Fin 4, HasLaw (X i) (gaussianReal μ 25) P)
    (hIndep : iIndepFun X P) :
    HasLaw (fun ω : Ω => sampleMean15 X ω) (gaussianReal μ ((25 : NNReal) / 4)) P := by
  have hsum := hasLaw_sum_gaussian X μ 25 hLaw hIndep
  have hsum' : HasLaw (fun ω : Ω => ∑ i : Fin 4, X i ω)
      (gaussianReal (4 * μ) (100 : NNReal)) P := by
    convert hsum using 1
    norm_num
  have hscale := gaussianReal_const_mul (P := P) (μ := 4 * μ) (v := 100) (X := fun ω : Ω => ∑ i : Fin 4, X i ω)
    hsum' (1 / 4)
  have hfun : (fun ω : Ω => sampleMean15 X ω) =
      fun ω : Ω => (1 / 4) * (∑ i : Fin 4, X i ω) := by
    ext ω
    rfl
  rw [hfun]
  convert hscale using 1
  rw [gaussianReal_ext_iff]
  constructor
  · ring
  · apply NNReal.coe_injective
    simp [NNReal.coe_div]
    norm_num


private lemma gaussianReal_affine (μ : ℝ) (v : NNReal) (hv : 0 < v) :
    gaussianReal μ v =
      (gaussianReal 0 1).map (fun z : ℝ => μ + Real.sqrt (v : ℝ) * z) := by
  have hvpos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have hscale : (gaussianReal 0 1).map (fun z : ℝ => Real.sqrt (v : ℝ) * z) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul (μ := 0) (v := 1) (c := Real.sqrt (v : ℝ))]
    congr 1
    · ring
    · apply NNReal.coe_injective
      simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, mul_one]
      rw [Real.sq_sqrt (le_of_lt hvpos)]
  have htrans : (gaussianReal 0 v).map (fun y : ℝ => μ + y) = gaussianReal μ v := by
    have h := gaussianReal_map_const_add (μ := (0 : ℝ)) (v := v) (y := μ)
    simpa using h
  rw [← htrans, ← hscale]
  rw [Measure.map_map (by fun_prop : Measurable fun y : ℝ => μ + y)
    (by fun_prop : Measurable fun z : ℝ => Real.sqrt (v : ℝ) * z)]
  congr 1

private lemma cdf_gaussianReal_eq_standard {μ : ℝ} {v : NNReal} (hv : 0 < v) (c : ℝ) :
    cdf (gaussianReal μ v) c =
      cdf (gaussianReal 0 1) ((c - μ) / Real.sqrt (v : ℝ)) := by
  have hvpos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have hs : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr hvpos
  rw [cdf_eq_real (gaussianReal μ v) c, cdf_eq_real (gaussianReal 0 1)
    ((c - μ) / Real.sqrt (v : ℝ))]
  rw [gaussianReal_affine μ v hv]
  rw [map_measureReal_apply_of_aemeasurable
    (f := fun z : ℝ => μ + Real.sqrt (v : ℝ) * z)
    (by fun_prop : AEMeasurable (fun z : ℝ => μ + Real.sqrt (v : ℝ) * z) (gaussianReal 0 1))
    measurableSet_Iic]
  have hset : (fun z : ℝ => μ + Real.sqrt (v : ℝ) * z) ⁻¹' Set.Iic c =
      Set.Iic ((c - μ) / Real.sqrt (v : ℝ)) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Iic]
    constructor
    · intro h
      rw [le_div_iff₀ hs]
      linarith
    · intro h
      rw [le_div_iff₀ hs] at h
      linarith
  rw [hset]

private lemma law_real_Ici_eq_one_sub_cdf {μ : ℝ} {v : NNReal} (hv : v ≠ 0) (c : ℝ) :
    (gaussianReal μ v).real (Set.Ici c) = 1 - cdf (gaussianReal μ v) c := by
  haveI : NullSingletonClass (gaussianReal μ v) := nullSingletonClass_gaussianReal hv
  have hcompl : Set.Ici c = (Set.Iio c)ᶜ := by
    ext x
    simp only [Set.mem_Ici, Set.mem_compl_iff, Set.mem_Iio, not_lt]
  rw [hcompl, measureReal_compl (μ := gaussianReal μ v) measurableSet_Iio,
    cdf_eq_real, probReal_univ]
  congr 1
  rw [measureReal_congr (Iio_ae_eq_Iic' (μ := gaussianReal μ v) (measure_singleton c))]

private lemma sqrt_25_div_4 : Real.sqrt (((25 : NNReal) / 4 : NNReal) : ℝ) =
    5 / Real.sqrt 4 := by
  have h1 : (((25 : NNReal) / 4 : NNReal) : ℝ) = (5 / 2 : ℝ) ^ 2 := by
    simp [NNReal.coe_div]
    norm_num
  have h2 : Real.sqrt 4 = 2 := by norm_num
  rw [h1, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2), h2]

theorem p1_5 : p1_5_stmt := by
  constructor
  · intro Ω _ P _ X hLaw hIndep
    let v : NNReal := (25 : NNReal) / 4
    have hvpos : 0 < v := by norm_num [v]
    have hvne : v ≠ 0 := hvpos.ne'
    have hYlaw : HasLaw (fun ω : Ω => sampleMean15 X ω) (gaussianReal 80 v) P := by
      simpa [v] using scale_sampleMean_law 80 X hLaw hIndep
    unfold rejectProb15
    rw [hYlaw.measureReal_eq measurableSet_Ici]
    change (gaussianReal 80 v).real (Set.Ici (849 / 10 : ℝ)) = _
    rw [law_real_Ici_eq_one_sub_cdf hvne, cdf_gaussianReal_eq_standard hvpos,
      sqrt_25_div_4]
  · intro μ hμ Ω _ P _ X hLaw hIndep
    let v : NNReal := (25 : NNReal) / 4
    have hvpos : 0 < v := by norm_num [v]
    have hvne : v ≠ 0 := hvpos.ne'
    have hYlaw : HasLaw (fun ω : Ω => sampleMean15 X ω) (gaussianReal μ v) P := by
      simpa [v] using scale_sampleMean_law μ X hLaw hIndep
    unfold rejectProb15
    rw [hYlaw.measureReal_eq measurableSet_Ici]
    change (gaussianReal μ v).real (Set.Ici (849 / 10 : ℝ)) ≤ _
    rw [law_real_Ici_eq_one_sub_cdf hvne, cdf_gaussianReal_eq_standard hvpos,
      sqrt_25_div_4]
    have harg : (849 / 10 - 80) / (5 / Real.sqrt 4) ≤
        (849 / 10 - μ) / (5 / Real.sqrt 4) := by
      refine div_le_div_of_nonneg_right ?_ ?_
      · linarith
      · have h2 : Real.sqrt 4 = 2 := by norm_num
        rw [h2]
        norm_num
    have hmono := monotone_cdf (gaussianReal 0 1) harg
    linarith

end

end awesome_exams.ma212.final.y2023_spring.p1_5
