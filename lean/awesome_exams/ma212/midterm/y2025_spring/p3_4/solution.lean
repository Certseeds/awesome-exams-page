module

public import awesome_exams.ma212.midterm.y2025_spring.p3_4.statement
import Mathlib.Order.CompletePartialOrder
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2025_spring.p3_4

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

private lemma pointwise_exp (x : ℝ) :
    ENNReal.ofReal |Real.exp x| * ENNReal.ofReal (pdfExpX34 (Real.exp x)) =
      ProbabilityTheory.gaussianPDF 0 1 x := by
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [ProbabilityTheory.gaussianPDF_def]
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  have habs : |Real.exp x| = Real.exp x := abs_of_pos hexp_pos
  rw [habs]
  unfold pdfExpX34 ProbabilityTheory.gaussianPDFReal
  rw [ite_eq_left hexp_pos, Real.log_exp]
  simp only [sub_zero]
  field_simp [hexp_pos.ne', hsqrt_pos.ne']
  norm_num
  ring

private lemma pdfExp_zero_of_nonpos {y : ℝ} (hy : y ≤ 0) :
    ENNReal.ofReal (pdfExpX34 y) = 0 := by
  unfold pdfExpX34
  rw [ite_eq_right (by linarith : ¬ 0 < y), ENNReal.ofReal_zero]

private lemma lawExpX34_eq_withDensity :
    lawExpX34 = volume.withDensity (fun y : ℝ => ENNReal.ofReal (pdfExpX34 y)) := by
  ext S hS
  haveI : IsProbabilityMeasure normal34 := by unfold normal34; infer_instance
  rw [lawExpX34, Measure.map_apply (by fun_prop) hS]
  unfold normal34
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero (0 : ℝ)
    (by norm_num : (1 : ℝ≥0) ≠ 0)]
  have hpre : MeasurableSet (Real.exp ⁻¹' S) :=
    hS.preimage Real.continuous_exp.measurable
  rw [withDensity_apply _ hpre, withDensity_apply _ hS]
  have hchg := lintegral_image_eq_lintegral_abs_deriv_mul
    (s := Real.exp ⁻¹' S) (f := Real.exp) (f' := Real.exp)
    hpre
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    Real.exp_injective.injOn
    (fun y : ℝ => ENNReal.ofReal (pdfExpX34 y))
  have hrhs : ∫⁻ x in Real.exp ⁻¹' S,
      ENNReal.ofReal |Real.exp x| * ENNReal.ofReal (pdfExpX34 (Real.exp x)) =
      ∫⁻ x in Real.exp ⁻¹' S, ProbabilityTheory.gaussianPDF 0 1 x := by
    apply setLIntegral_congr_fun hpre
    intro x _
    exact pointwise_exp x
  have himg : Real.exp '' (Real.exp ⁻¹' S) = S ∩ Set.Ioi (0 : ℝ) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, Real.exp_pos x⟩
    · rintro ⟨hyS, hypos⟩
      refine ⟨Real.log y, ?_, Real.exp_log hypos⟩
      rw [Set.mem_preimage]
      rwa [Real.exp_log hypos]
  have hf_zero : ∀ y : ℝ, y ≤ 0 → ENNReal.ofReal (pdfExpX34 y) = 0 :=
    fun y hy => pdfExp_zero_of_nonpos hy
  have hlhs : ∫⁻ y in S ∩ Set.Ioi (0 : ℝ), ENNReal.ofReal (pdfExpX34 y) =
      ∫⁻ y in S, ENNReal.ofReal (pdfExpX34 y) := by
    have hind : S.indicator (fun y : ℝ => ENNReal.ofReal (pdfExpX34 y)) =
        (S ∩ Set.Ioi (0 : ℝ)).indicator (fun y : ℝ => ENNReal.ofReal (pdfExpX34 y)) := by
      funext y
      by_cases hy : 0 < y
      · by_cases hys : y ∈ S
        · rw [Set.indicator_of_mem hys, Set.indicator_of_mem]
          exact ⟨hys, hy⟩
        · rw [Set.indicator_of_notMem hys, Set.indicator_of_notMem]
          intro h
          exact hys h.1
      · have hz := hf_zero y (le_of_not_gt hy)
        have hnS : y ∉ S ∩ Set.Ioi (0 : ℝ) := by
          intro h
          exact hy h.2
        rw [Set.indicator_of_notMem hnS]
        by_cases hys : y ∈ S
        · rw [Set.indicator_of_mem hys, hz]
        · rw [Set.indicator_of_notMem hys]
    rw [← lintegral_indicator hS, hind,
      lintegral_indicator (hS.inter measurableSet_Ioi)]
  rw [himg] at hchg
  rw [← hrhs, ← hchg, hlhs]

private lemma hasDerivAt_sq_add_one (x : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ 2 + 1) (2 * x) x := by
  have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x)
  simpa using h2.add_const 1

private lemma hasDerivAt_neg_one (x : ℝ) :
    HasDerivAt (fun x : ℝ => -x) (-1) x := by
  simpa using hasDerivAt_neg x

private lemma gaussianPDF_neg (x : ℝ) :
    ProbabilityTheory.gaussianPDF 0 1 (-x) = ProbabilityTheory.gaussianPDF 0 1 x := by
  simp only [ProbabilityTheory.gaussianPDF_def, ProbabilityTheory.gaussianPDFReal]
  congr 1
  norm_num [neg_sq]

private lemma pointwise_square_pos (x : ℝ) (hx : 0 < x) :
    ENNReal.ofReal |2 * x| * ENNReal.ofReal (pdfSquarePlusOne34 (x ^ 2 + 1)) =
      ENNReal.ofReal (2 * ProbabilityTheory.gaussianPDFReal 0 1 x) := by
  have hcond : (1 : ℝ) < x ^ 2 + 1 := by nlinarith [sq_pos_of_pos hx]
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  have habs : |2 * x| = 2 * x := abs_of_pos (by positivity)
  rw [habs]
  unfold pdfSquarePlusOne34 ProbabilityTheory.gaussianPDFReal
  rw [ite_eq_left hcond]
  have hx2 : x ^ 2 + 1 - 1 = x ^ 2 := by ring
  rw [hx2]
  have hsqrt_sq : Real.sqrt (2 * Real.pi * x ^ 2) = x * Real.sqrt (2 * Real.pi) := by
    rw [show 2 * Real.pi * x ^ 2 = (2 * Real.pi) * x ^ 2 by ring,
      Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), Real.sqrt_sq hx.le]
    ring
  rw [hsqrt_sq]
  simp only [sub_zero]
  field_simp [hx.ne', hsqrt_pos.ne']
  norm_num
  ring

private lemma pointwise_square_neg (x : ℝ) (hx : x < 0) :
    ENNReal.ofReal |2 * x| * ENNReal.ofReal (pdfSquarePlusOne34 (x ^ 2 + 1)) =
      ENNReal.ofReal (2 * ProbabilityTheory.gaussianPDFReal 0 1 x) := by
  have hcond : (1 : ℝ) < x ^ 2 + 1 := by nlinarith [sq_pos_of_ne_zero (ne_of_lt hx)]
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  have h2xneg : 2 * x < 0 := by linarith
  have habs : |2 * x| = -(2 * x) := abs_of_neg h2xneg
  rw [habs]
  unfold pdfSquarePlusOne34 ProbabilityTheory.gaussianPDFReal
  rw [ite_eq_left hcond]
  have hx2 : x ^ 2 + 1 - 1 = x ^ 2 := by ring
  rw [hx2]
  have hsqrt_sq : Real.sqrt (2 * Real.pi * x ^ 2) = -x * Real.sqrt (2 * Real.pi) := by
    rw [show 2 * Real.pi * x ^ 2 = (2 * Real.pi) * x ^ 2 by ring,
      Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), Real.sqrt_sq_eq_abs, abs_of_neg hx]
    ring
  rw [hsqrt_sq]
  simp only [sub_zero]
  field_simp [ne_of_lt hx, hsqrt_pos.ne']
  norm_num
  ring

private lemma pdfSquare_zero_of_le_one {y : ℝ} (hy : y ≤ 1) :
    ENNReal.ofReal (pdfSquarePlusOne34 y) = 0 := by
  unfold pdfSquarePlusOne34
  rw [ite_eq_right (by linarith : ¬ 1 < y), ENNReal.ofReal_zero]

private lemma setLIntegral_eq_inter_Ioi_one (S : Set ℝ) (hS : MeasurableSet S) :
    ∫⁻ y in S, ENNReal.ofReal (pdfSquarePlusOne34 y) =
      ∫⁻ y in S ∩ Set.Ioi (1 : ℝ), ENNReal.ofReal (pdfSquarePlusOne34 y) := by
  have hind : S.indicator (fun y : ℝ => ENNReal.ofReal (pdfSquarePlusOne34 y)) =
      (S ∩ Set.Ioi (1 : ℝ)).indicator
        (fun y : ℝ => ENNReal.ofReal (pdfSquarePlusOne34 y)) := by
    funext y
    by_cases hy : 1 < y
    · by_cases hys : y ∈ S
      · rw [Set.indicator_of_mem hys, Set.indicator_of_mem]
        exact ⟨hys, hy⟩
      · rw [Set.indicator_of_notMem hys, Set.indicator_of_notMem]
        intro h
        exact hys h.1
    · have hz := pdfSquare_zero_of_le_one (le_of_not_gt hy)
      have hnS : y ∉ S ∩ Set.Ioi (1 : ℝ) := by
        intro h
        exact hy h.2
      rw [Set.indicator_of_notMem hnS]
      by_cases hys : y ∈ S
      · rw [Set.indicator_of_mem hys, hz]
      · rw [Set.indicator_of_notMem hys]
  rw [← lintegral_indicator hS, hind,
    lintegral_indicator (hS.inter measurableSet_Ioi)]

private lemma setLIntegral_split_pos_neg {A : Set ℝ} (hA : MeasurableSet A) (f : ℝ → ENNReal) :
    ∫⁻ x in A, f x = (∫⁻ x in A ∩ Set.Ioi (0 : ℝ), f x) +
      (∫⁻ x in A ∩ Set.Iio (0 : ℝ), f x) := by
  have hAunion : A = (A ∩ Set.Ioi (0 : ℝ)) ∪ (A ∩ Set.Iio (0 : ℝ)) ∪ (A ∩ ({0} : Set ℝ)) := by
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Iio, Set.mem_singleton_iff]
    constructor
    · intro hx
      rcases lt_trichotomy x 0 with h | rfl | h
      · exact Or.inl (Or.inr ⟨hx, h⟩)
      · exact Or.inr ⟨hx, rfl⟩
      · exact Or.inl (Or.inl ⟨hx, h⟩)
    · intro h
      rcases h with (⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩ <;> exact hx
  have hd1 : Disjoint (A ∩ Set.Ioi (0 : ℝ)) (A ∩ Set.Iio (0 : ℝ)) := by
    rw [Set.disjoint_left]
    intro x h1 h2
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Iio] at h1 h2
    linarith [h1.2, h2.2]
  have hd2 : Disjoint ((A ∩ Set.Ioi (0 : ℝ)) ∪ (A ∩ Set.Iio (0 : ℝ)))
      (A ∩ ({0} : Set ℝ)) := by
    rw [Set.disjoint_left]
    intro x hx h0
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Iio,
      Set.mem_singleton_iff] at hx h0
    rcases hx with h1 | h2
    · linarith [h1.2, h0.2]
    · linarith [h2.2, h0.2]
  conv_lhs => rw [hAunion]
  rw [lintegral_union (hB := hA.inter (measurableSet_singleton 0)) hd2,
    lintegral_union (hB := hA.inter measurableSet_Iio) hd1]
  have hzero : ∫⁻ x in A ∩ ({0} : Set ℝ), f x = 0 := by
    apply setLIntegral_measure_zero
    apply measure_mono_null Set.inter_subset_right Real.volume_singleton
  rw [hzero, add_zero]


private lemma lawSquarePlusOne34_eq_withDensity :
    lawSquarePlusOne34 =
      volume.withDensity (fun y : ℝ => ENNReal.ofReal (pdfSquarePlusOne34 y)) := by
  ext S hS
  haveI : IsProbabilityMeasure normal34 := by unfold normal34; infer_instance
  rw [lawSquarePlusOne34, Measure.map_apply (by fun_prop) hS]
  unfold normal34
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero (0 : ℝ)
    (by norm_num : (1 : ℝ≥0) ≠ 0)]
  set A : Set ℝ := (fun x : ℝ => x ^ 2 + 1) ⁻¹' S
  have hA : MeasurableSet A := hS.preimage (by fun_prop)
  have hBpos : MeasurableSet (A ∩ Set.Ioi (0 : ℝ)) := hA.inter measurableSet_Ioi
  have hBneg : MeasurableSet (A ∩ Set.Iio (0 : ℝ)) := hA.inter measurableSet_Iio
  rw [withDensity_apply _ hA, withDensity_apply _ hS]
  have hpos_chg := lintegral_image_eq_lintegral_abs_deriv_mul
    (s := A ∩ Set.Ioi (0 : ℝ))
    (f := fun x : ℝ => x ^ 2 + 1) (f' := fun x : ℝ => 2 * x)
    hBpos
    (fun x _ => (hasDerivAt_sq_add_one x).hasDerivWithinAt)
    (by
      intro x hx y hy hxy
      simp only [Set.mem_inter_iff, Set.mem_Ioi] at hx hy
      change x ^ 2 + 1 = y ^ 2 + 1 at hxy
      have hsq : x ^ 2 = y ^ 2 := by linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · exact h
      · linarith [hx.2, hy.2, h])
    (fun y : ℝ => ENNReal.ofReal (pdfSquarePlusOne34 y))
  have himg_pos : (fun x : ℝ => x ^ 2 + 1) '' (A ∩ Set.Ioi (0 : ℝ)) =
      S ∩ Set.Ioi (1 : ℝ) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp only [Set.mem_inter_iff, Set.mem_Ioi] at hx
      have hxS : x ^ 2 + 1 ∈ S := by simpa [A] using hx.1
      exact ⟨hxS, by simp only [Set.mem_Ioi]; nlinarith [sq_pos_of_pos hx.2]⟩
    · rintro ⟨hyS, hygt⟩
      simp only [Set.mem_Ioi] at hygt
      have hy1 : 0 < y - 1 := by linarith
      refine ⟨Real.sqrt (y - 1), ?_, ?_⟩
      · constructor
        · change Real.sqrt (y - 1) ^ 2 + 1 ∈ S
          have hsq : Real.sqrt (y - 1) ^ 2 = y - 1 := Real.sq_sqrt hy1.le
          have : Real.sqrt (y - 1) ^ 2 + 1 = y := by linarith
          rwa [this]
        · exact Real.sqrt_pos.mpr hy1
      · change Real.sqrt (y - 1) ^ 2 + 1 = y
        have hsq := Real.sq_sqrt hy1.le
        linarith
  rw [himg_pos] at hpos_chg
  have hrhs_pos : ∫⁻ x in A ∩ Set.Ioi (0 : ℝ),
      ENNReal.ofReal |2 * x| * ENNReal.ofReal (pdfSquarePlusOne34 (x ^ 2 + 1)) =
    ENNReal.ofReal (2 : ℝ) * ∫⁻ x in A ∩ Set.Ioi (0 : ℝ),
      ProbabilityTheory.gaussianPDF 0 1 x := by
    have hpt : ∀ x ∈ A ∩ Set.Ioi (0 : ℝ),
        ENNReal.ofReal |2 * x| * ENNReal.ofReal (pdfSquarePlusOne34 (x ^ 2 + 1)) =
          ENNReal.ofReal (2 : ℝ) * ProbabilityTheory.gaussianPDF 0 1 x := by
      intro x hx
      simp only [Set.mem_inter_iff, Set.mem_Ioi] at hx
      rw [pointwise_square_pos x hx.2, ProbabilityTheory.gaussianPDF_def,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      ∫⁻ x in A ∩ Set.Ioi (0 : ℝ),
          ENNReal.ofReal |2 * x| * ENNReal.ofReal (pdfSquarePlusOne34 (x ^ 2 + 1))
          = ∫⁻ x in A ∩ Set.Ioi (0 : ℝ),
              ENNReal.ofReal (2 : ℝ) * ProbabilityTheory.gaussianPDF 0 1 x := by
            apply setLIntegral_congr_fun hBpos
            exact hpt
      _ = ENNReal.ofReal (2 : ℝ) * ∫⁻ x in A ∩ Set.Ioi (0 : ℝ),
              ProbabilityTheory.gaussianPDF 0 1 x := by
            rw [lintegral_const_mul (ENNReal.ofReal (2 : ℝ))
              (ProbabilityTheory.measurable_gaussianPDF 0 1)]
  have hpos_eq : ∫⁻ y in S ∩ Set.Ioi (1 : ℝ), ENNReal.ofReal (pdfSquarePlusOne34 y) =
      ENNReal.ofReal (2 : ℝ) * ∫⁻ x in A ∩ Set.Ioi (0 : ℝ),
        ProbabilityTheory.gaussianPDF 0 1 x := by
    rw [hpos_chg]
    exact hrhs_pos
  have himg_neg : (fun x : ℝ => -x) '' (A ∩ Set.Ioi (0 : ℝ)) =
      A ∩ Set.Iio (0 : ℝ) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Iio] at hx ⊢
      have hxS : x ^ 2 + 1 ∈ S := by simpa [A] using hx.1
      have hnegS : (-x) ^ 2 + 1 ∈ S := by
        simpa [show (-x) ^ 2 + 1 = x ^ 2 + 1 by ring] using hxS
      exact ⟨by simpa [A] using hnegS, by linarith [hx.2]⟩
    · rintro hy
      simp only [Set.mem_inter_iff, Set.mem_Iio] at hy
      have hyS : y ^ 2 + 1 ∈ S := by simpa [A] using hy.1
      have hx : -y ∈ A ∩ Set.Ioi (0 : ℝ) := by
        constructor
        · have hnegS : (-y) ^ 2 + 1 ∈ S := by
            simpa [show (-y) ^ 2 + 1 = y ^ 2 + 1 by ring] using hyS
          simpa [A] using hnegS
        · simp only [Set.mem_Ioi]
          linarith [hy.2]
      exact ⟨-y, hx, by ring⟩
  have hneg_chg := lintegral_image_eq_lintegral_abs_deriv_mul
    (s := A ∩ Set.Ioi (0 : ℝ))
    (f := fun x : ℝ => -x) (f' := fun _ : ℝ => (-1 : ℝ))
    hBpos
    (fun x _ => (hasDerivAt_neg_one x).hasDerivWithinAt)
    (by intro x _ y _ h; linarith)
    (fun x : ℝ => ProbabilityTheory.gaussianPDF 0 1 x)
  rw [himg_neg] at hneg_chg
  have hneg_eq : ∫⁻ x in A ∩ Set.Iio (0 : ℝ), ProbabilityTheory.gaussianPDF 0 1 x =
      ∫⁻ x in A ∩ Set.Ioi (0 : ℝ), ProbabilityTheory.gaussianPDF 0 1 x := by
    rw [hneg_chg]
    apply setLIntegral_congr_fun hBpos
    intro x _
    change ENNReal.ofReal |(-1 : ℝ)| * ProbabilityTheory.gaussianPDF 0 1 (-x) =
      ProbabilityTheory.gaussianPDF 0 1 x
    rw [show |(-1 : ℝ)| = (1 : ℝ) by norm_num, ENNReal.ofReal_one, one_mul,
      gaussianPDF_neg]
  rw [setLIntegral_split_pos_neg hA
    (fun x : ℝ => ProbabilityTheory.gaussianPDF 0 1 x)]
  rw [hneg_eq, setLIntegral_eq_inter_Ioi_one S hS]
  rw [hpos_eq]
  rw [show ENNReal.ofReal (2 : ℝ) = (2 : ENNReal) by norm_num]
  rw [two_mul]


private lemma lawExpX34_Ioi_real : lawExpX34.real (Set.Ioi (0 : ℝ)) = 1 := by
  haveI : IsProbabilityMeasure normal34 := by
    unfold normal34
    infer_instance
  rw [lawExpX34, map_measureReal_apply (by fun_prop) measurableSet_Ioi]
  have hpre : Real.exp ⁻¹' Set.Ioi (0 : ℝ) = Set.univ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_univ, iff_true]
    exact Real.exp_pos x
  rw [hpre, probReal_univ]

private lemma lawSquarePlusOne34_Ioi_real :
    lawSquarePlusOne34.real (Set.Ioi (1 : ℝ)) = 1 := by
  haveI : IsProbabilityMeasure normal34 := by
    unfold normal34
    infer_instance
  haveI : NullSingletonClass normal34 := by
    unfold normal34
    exact ProbabilityTheory.nullSingletonClass_gaussianReal (by norm_num : (1 : ℝ≥0) ≠ 0)
  rw [lawSquarePlusOne34, map_measureReal_apply (by fun_prop) measurableSet_Ioi]
  have hpre : (fun x : ℝ => x ^ 2 + 1) ⁻¹' Set.Ioi (1 : ℝ) = ({0} : Set ℝ)ᶜ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · intro h hx
      subst hx
      norm_num at h
    · intro hx
      nlinarith [sq_pos_of_ne_zero hx]
  rw [hpre, measureReal_compl (measurableSet_singleton (0 : ℝ)), probReal_univ]
  have hsing : normal34.real {0} = 0 := by
    rw [measureReal_def, MeasureTheory.NullSingletonClass.measure_singleton]
    simp
  rw [hsing, sub_zero]

theorem p3_4_1 : p3_4_1_stmt := by
  haveI hnorm : IsProbabilityMeasure normal34 := by
    unfold normal34
    infer_instance
  have hlawprob : IsProbabilityMeasure lawExpX34 := by
    unfold lawExpX34
    infer_instance
  exact ⟨hnorm, hlawprob, lawExpX34_Ioi_real, lawExpX34_eq_withDensity⟩

theorem p3_4_2 : p3_4_2_stmt := by
  haveI : IsProbabilityMeasure normal34 := by
    unfold normal34
    infer_instance
  have hlawprob : IsProbabilityMeasure lawSquarePlusOne34 := by
    unfold lawSquarePlusOne34
    infer_instance
  exact ⟨hlawprob, lawSquarePlusOne34_Ioi_real, lawSquarePlusOne34_eq_withDensity⟩

theorem p3_4 : p3_4_stmt := ⟨p3_4_1, p3_4_2⟩

end

end awesome_exams.ma212.midterm.y2025_spring.p3_4
