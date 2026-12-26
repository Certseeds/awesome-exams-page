module

public import awesome_exams.ma212.midterm.y2023_fall.p3_3.statement
import Aesop.Main
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2023_fall.p3_3

open MeasureTheory
open scoped NNReal

@[expose] public section

private lemma standard_strictMono :
    StrictMono (fun x : ℝ => (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic x)) := by
  intro x y hxy
  let μ0 := ProbabilityTheory.gaussianReal 0 1
  have hdecomp : μ0.real (Set.Iic y) =
      μ0.real (Set.Iic x) + μ0.real (Set.Ioc x y) := by
    rw [← Set.Iic_union_Ioc_eq_Iic hxy.le]
    exact measureReal_union (μ := μ0)
      (by
        rw [Set.disjoint_left]
        intro z hz1 hz2
        exact not_lt_of_ge hz1 hz2.1)
      measurableSet_Ioc (measure_ne_top μ0 _) (measure_ne_top μ0 _)
  have hpos : 0 < μ0.real (Set.Ioc x y) := by
    have hvol : volume (Set.Ioc x y) ≠ 0 := by
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hxy)
    have hAC : volume ≪ μ0 := by
      simpa [μ0] using ProbabilityTheory.gaussianReal_absolutelyContinuous' (μ := 0) (v := 1)
        (by norm_num : (1 : ℝ≥0) ≠ 0)
    have hne : μ0 (Set.Ioc x y) ≠ 0 := by
      intro h0
      exact hvol (hAC h0)
    have hneR : μ0.real (Set.Ioc x y) ≠ 0 := by
      rwa [measureReal_ne_zero_iff]
    exact lt_of_le_of_ne measureReal_nonneg (Ne.symm hneR)
  linarith

private lemma standard_real_Iic_neg (a : ℝ) :
    (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic (-a)) =
      1 - (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic a) := by
  let μ0 := ProbabilityTheory.gaussianReal 0 1
  haveI : NullSingletonClass μ0 :=
    ProbabilityTheory.nullSingletonClass_gaussianReal (by norm_num : (1 : ℝ≥0) ≠ 0)
  have hmap : μ0.map (fun x : ℝ => -x) = μ0 := by
    simpa [μ0] using ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := 1)
  have h1 : μ0.real (Set.Iic (-a)) = μ0.real (Set.Ici a) := by
    calc μ0.real (Set.Iic (-a))
        = (μ0.map (fun x : ℝ => -x)).real (Set.Iic (-a)) := by rw [hmap]
      _ = μ0.real ((fun x : ℝ => -x) ⁻¹' Set.Iic (-a)) :=
          map_measureReal_apply (by fun_prop) measurableSet_Iic
      _ = μ0.real (Set.Ici a) := by
          congr 1
          ext x
          simp
  have h2 : μ0.real (Set.Ici a) = 1 - μ0.real (Set.Iio a) := by
    have h := measureReal_compl (μ := μ0) (s := Set.Iio a) measurableSet_Iio
    have hc : (Set.Iio a)ᶜ = Set.Ici a := by ext x; simp
    rw [hc, probReal_univ] at h
    exact h
  have h3 : μ0.real (Set.Iio a) = μ0.real (Set.Iic a) :=
    measureReal_congr (Iio_ae_eq_Iic (a := a))
  linarith

private lemma standard_real_Ioo_symm (a : ℝ) (ha : 0 < a) :
    (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioo (-a) a) =
      2 * (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic a) - 1 := by
  let μ0 := ProbabilityTheory.gaussianReal 0 1
  haveI : NullSingletonClass μ0 :=
    ProbabilityTheory.nullSingletonClass_gaussianReal (by norm_num : (1 : ℝ≥0) ≠ 0)
  have h1 : μ0.real (Set.Ioo (-a) a) = μ0.real (Set.Ioc (-a) a) :=
    measureReal_congr (Ioo_ae_eq_Ioc (a := -a) (b := a))
  have h2 : μ0.real (Set.Ioc (-a) a) = μ0.real (Set.Iic a) - μ0.real (Set.Iic (-a)) := by
    have hset : Set.Ioc (-a) a = Set.Iic a \ Set.Iic (-a) := by
      ext x
      simp only [Set.mem_Ioc, Set.mem_sdiff, Set.mem_Iic]
      constructor
      · intro hx; exact ⟨hx.2, not_le.mpr hx.1⟩
      · intro hx; exact ⟨lt_of_not_ge hx.2, hx.1⟩
    rw [hset]
    exact measureReal_sdiff (Set.Iic_subset_Iic.mpr (by linarith)) measurableSet_Iic
  rw [h1, h2, standard_real_Iic_neg a]
  ring

private lemma affine_map_normalX33 :
    (ProbabilityTheory.gaussianReal 0 1).map (fun z : ℝ => 5 + z * 5) = normalX33 := by
  unfold normalX33
  have hcompose : (fun z : ℝ => 5 + z * 5) =
      (fun w : ℝ => 5 + w) ∘ (fun z : ℝ => z * 5) := rfl
  rw [hcompose, ← Measure.map_map (by fun_prop) (by fun_prop)]
  rw [ProbabilityTheory.gaussianReal_map_mul_const,
    ProbabilityTheory.gaussianReal_map_const_add]
  have hmean : (5 : ℝ) * 0 + 5 = 5 := by ring
  have hvar : (NNReal.mk ((5 : ℝ) ^ 2) (sq_nonneg 5)) * 1 = (25 : ℝ≥0) := by
    rw [mul_one]
    ext
    norm_num
  rw [hmean, hvar]

private lemma normalX33_real_Ioo_3_7 :
    normalX33.real (Set.Ioo (3 : ℝ) 7) = 2 * Phi33 (2 / 5) - 1 := by
  rw [← affine_map_normalX33]
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ioo]
  have hpre : (fun z : ℝ => 5 + z * 5) ⁻¹' Set.Ioo (3 : ℝ) 7 =
      Set.Ioo (-(2 / 5)) (2 / 5) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  rw [hpre, standard_real_Ioo_symm (2 / 5) (by norm_num)]
  rfl

private lemma normalX33_real_Ioi (x : ℝ) :
    normalX33.real (Set.Ioi x) = 1 - Phi33 ((x - 5) / 5) := by
  rw [← affine_map_normalX33]
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ioi]
  have hpre : (fun z : ℝ => 5 + z * 5) ⁻¹' Set.Ioi x = Set.Ioi ((x - 5) / 5) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Ioi]
    constructor
    · intro hz; rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 5)]; linarith
    · intro hz; have := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 5)).mp hz; linarith
  rw [hpre]
  let μ0 := ProbabilityTheory.gaussianReal 0 1
  have hc : μ0.real (Set.Ioi ((x - 5) / 5)) = 1 - μ0.real (Set.Iic ((x - 5) / 5)) := by
    have h := measureReal_compl (μ := μ0) (s := Set.Iic ((x - 5) / 5)) measurableSet_Iic
    have hceq : (Set.Iic ((x - 5) / 5))ᶜ = Set.Ioi ((x - 5) / 5) := by ext z; simp
    rw [hceq, probReal_univ] at h
    exact h
  rw [hc]
  rfl

private lemma gaussianReal_real_eq_integral {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (s : Set ℝ) :
    (ProbabilityTheory.gaussianReal m v).real s =
      ∫ x in s, ProbabilityTheory.gaussianPDFReal m v x ∂volume := by
  rw [measureReal_def, ProbabilityTheory.gaussianReal_apply_eq_integral m hv s,
    ENNReal.toReal_ofReal]
  exact integral_nonneg fun x => ProbabilityTheory.gaussianPDFReal_nonneg m v x

private lemma pdfY33_nonneg (y : ℝ) : 0 ≤ pdfY33 y := by
  unfold pdfY33
  split_ifs with hy
  · have hsqrt : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    positivity
  · rfl

private lemma pdfY33_measurable :
    Measurable (fun y : ℝ => ENNReal.ofReal (pdfY33 y)) := by
  apply Measurable.ennreal_ofReal
  unfold pdfY33
  apply Measurable.ite measurableSet_Ioi
  · fun_prop
  · exact measurable_const

private lemma mul_pdfY33_eq_gauss {y : ℝ} (hy : 0 < y) :
    y * pdfY33 y = ProbabilityTheory.gaussianPDFReal 5 25 (Real.log y) := by
  unfold pdfY33
  rw [ite_eq_left hy]
  unfold ProbabilityTheory.gaussianPDFReal
  have hcast : ((25 : ℝ≥0) : ℝ) = 25 := by norm_num
  have hsqrt : Real.sqrt (2 * Real.pi * ((25 : ℝ≥0) : ℝ)) =
      5 * Real.sqrt (2 * Real.pi) := by
    rw [hcast, show 2 * Real.pi * 25 = 25 * (2 * Real.pi) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 25),
      show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
  rw [hsqrt]
  simp only [hcast]
  have hpos : y ≠ 0 := ne_of_gt hy
  have hsqrt2 : Real.sqrt (2 * Real.pi) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne'
  field_simp [hpos, hsqrt2]
  congr 1
  ring

theorem p3_3_1 : p3_3_1_stmt := by
  constructor
  · exact normalX33_real_Ioo_3_7
  · intro hphi
    rw [normalX33_real_Ioo_3_7, hphi]
    norm_num

theorem p3_3_2 : p3_3_2_stmt := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [normalX33_real_Ioi x]
    constructor <;> intro h <;> linarith
  · intro hphi
    rw [normalX33_real_Ioi (32 / 5)]
    have harg : ((32 : ℝ) / 5 - 5) / 5 = (7 : ℝ) / 25 := by norm_num
    rw [harg, hphi]
    norm_num
  · intro hphi x hx
    have hxPhi : Phi33 ((x - 5) / 5) = 61 / 100 := by
      have h := normalX33_real_Ioi x
      rw [h] at hx
      linarith
    have heqarg : (x - 5) / 5 = 7 / 25 :=
      standard_strictMono.injective (hxPhi.trans hphi.symm)
    linarith

theorem p3_3_3 : p3_3_3_stmt := by
  haveI hNXprob : IsProbabilityMeasure normalX33 := by
    unfold normalX33
    infer_instance
  have hprob : IsProbabilityMeasure lawY33 := by
    unfold lawY33
    infer_instance
  have hIoi0 : lawY33.real (Set.Ioi (0 : ℝ)) = 1 := by
    unfold lawY33
    rw [map_measureReal_apply Real.continuous_exp.measurable measurableSet_Ioi]
    have hpre : (Real.exp : ℝ → ℝ) ⁻¹' Set.Ioi (0 : ℝ) = Set.univ := by
      ext x
      simp [Real.exp_pos]
    rw [hpre, probReal_univ]
  have hIic0 : lawY33.real (Set.Iic (0 : ℝ)) = 0 := by
    unfold lawY33
    rw [map_measureReal_apply Real.continuous_exp.measurable measurableSet_Iic]
    have hpre : (Real.exp : ℝ → ℝ) ⁻¹' Set.Iic (0 : ℝ) = ∅ := by
      ext x
      simp [Real.exp_pos]
    rw [hpre, measureReal_empty]
  have hpdf_eq : ∀ y : ℝ, 0 < y →
      pdfY33 y = 1 / (5 * y * Real.sqrt (2 * Real.pi)) *
        Real.exp (-((Real.log y - 5) ^ 2) / 50) := by
    intro y hy
    unfold pdfY33
    rw [ite_eq_left hy]
  have hreal : ∀ s : Set ℝ, MeasurableSet s →
      lawY33.real s =
        (volume.withDensity (fun y : ℝ => ENNReal.ofReal (pdfY33 y))).real s := by
    intro s hs
    have hL : lawY33.real s =
        ∫ x in (Real.exp : ℝ → ℝ) ⁻¹' s,
          ProbabilityTheory.gaussianPDFReal 5 25 x ∂volume := by
      unfold lawY33 normalX33
      rw [map_measureReal_apply Real.continuous_exp.measurable hs]
      exact gaussianReal_real_eq_integral (by norm_num : (25 : ℝ≥0) ≠ 0) _
    have hR : (volume.withDensity (fun y : ℝ => ENNReal.ofReal (pdfY33 y))).real s =
        ∫ y in s, pdfY33 y ∂volume := by
      rw [withDensity_real_apply_eq_integral]
      · simp_rw [ENNReal.toReal_ofReal (pdfY33_nonneg _)]
      · exact pdfY33_measurable.aemeasurable
      · filter_upwards with x hx using ENNReal.ofReal_lt_top
      · exact hs.nullMeasurableSet
    let g : ℝ → ℝ := s.indicator (fun y => pdfY33 y)
    have hRg : (∫ y in s, pdfY33 y ∂volume) = ∫ y, g y ∂volume := by
      unfold g
      exact (integral_indicator hs).symm
    have hzero_out : ∀ y : ℝ, y ∉ Set.Ioi (0 : ℝ) → g y = 0 := by
      intro y hy
      have hyle : y ≤ 0 := le_of_not_gt hy
      unfold g
      simp [Set.indicator, pdfY33, not_lt.mpr hyle]
    have hIoi : (∫ y, g y ∂volume) = ∫ y in Set.Ioi (0 : ℝ), g y ∂volume :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out).symm
    have hsub := (integral_comp_exp g).symm
    have hfun : (fun x : ℝ => Real.exp x • g (Real.exp x)) =
        ((Real.exp : ℝ → ℝ) ⁻¹' s).indicator
          (fun x : ℝ => ProbabilityTheory.gaussianPDFReal 5 25 x) := by
      funext x
      have hxpos : 0 < Real.exp x := Real.exp_pos x
      have hgauss : Real.exp x * pdfY33 (Real.exp x) =
          ProbabilityTheory.gaussianPDFReal 5 25 x := by
        have h := mul_pdfY33_eq_gauss (y := Real.exp x) hxpos
        rw [Real.log_exp] at h
        exact h
      by_cases hx : Real.exp x ∈ s
      · have hmem : x ∈ (Real.exp : ℝ → ℝ) ⁻¹' s := hx
        rw [Set.indicator_of_mem hmem]
        simp only [g, Set.indicator_of_mem hx, smul_eq_mul]
        exact hgauss
      · have hnot : x ∉ (Real.exp : ℝ → ℝ) ⁻¹' s := hx
        rw [Set.indicator_of_notMem hnot]
        simp only [g, Set.indicator_of_notMem hx, smul_eq_mul, mul_zero]
    have hL_ind : (∫ x in (Real.exp : ℝ → ℝ) ⁻¹' s,
          ProbabilityTheory.gaussianPDFReal 5 25 x ∂volume) =
        ∫ x, ((Real.exp : ℝ → ℝ) ⁻¹' s).indicator
          (fun x : ℝ => ProbabilityTheory.gaussianPDFReal 5 25 x) x ∂volume :=
      (integral_indicator (Real.continuous_exp.measurable hs)).symm
    rw [hL, hR, hRg, hIoi, hsub, hfun, ← hL_ind]
  have hνprob : IsProbabilityMeasure
      (volume.withDensity (fun y : ℝ => ENNReal.ofReal (pdfY33 y))) := by
    rw [isProbabilityMeasure_iff_real]
    have h := hreal Set.univ MeasurableSet.univ
    rw [← h]
    exact probReal_univ
  have hνeq : lawY33 =
      volume.withDensity (fun y : ℝ => ENNReal.ofReal (pdfY33 y)) := by
    apply Measure.ext
    intro s hs
    exact (measureReal_eq_measureReal_iff (μ := lawY33)
      (ν := volume.withDensity (fun y : ℝ => ENNReal.ofReal (pdfY33 y)))
      (s := s) (t := s) (measure_ne_top lawY33 s) (measure_ne_top _ s)).mp (hreal s hs)
  exact ⟨hprob, hIoi0, hIic0, hνeq, hpdf_eq⟩

theorem p3_3 : p3_3_stmt := ⟨p3_3_1, p3_3_2, p3_3_3⟩

end

end awesome_exams.ma212.midterm.y2023_fall.p3_3
