module

public import awesome_exams.ma212.final.y2019_spring.p3_2.statement
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false

namespace awesome_exams.ma212.final.y2019_spring.p3_2

open MeasureTheory
open scoped ENNReal

public section

private lemma fX32_nonneg (x : ℝ) : 0 ≤ fX32 x := by
  unfold fX32
  split_ifs <;> norm_num

private lemma fX32_measurable : Measurable fX32 := by
  unfold fX32
  have h1 : MeasurableSet {x : ℝ | -1 < x ∧ x < 0} := measurableSet_Ioo
  have h2 : MeasurableSet {x : ℝ | 0 ≤ x ∧ x < 2} := measurableSet_Ico
  exact Measurable.ite h1 measurable_const (Measurable.ite h2 measurable_const measurable_const)

private lemma fY32_nonneg (y : ℝ) : 0 ≤ fY32 y := by
  unfold fY32
  split_ifs with h1 h2
  · have hypos : 0 < y := h1.1
    positivity
  · have hypos : 0 < y := by linarith [h2.1]
    positivity
  · exact le_rfl

private lemma fY32_measurable : Measurable fY32 := by
  unfold fY32
  have h1 : MeasurableSet {y : ℝ | 0 < y ∧ y < 1} := measurableSet_Ioo
  have h2 : MeasurableSet {y : ℝ | 1 ≤ y ∧ y < 4} := measurableSet_Ico
  exact Measurable.ite h1
    (by fun_prop : Measurable fun y : ℝ => 3 / (8 * Real.sqrt y))
    (Measurable.ite h2
      (by fun_prop : Measurable fun y : ℝ => 1 / (8 * Real.sqrt y))
      measurable_const)

private lemma muX32_apply_eq_lintegral (s : Set ℝ) (hs : MeasurableSet s) :
    μX32 s = ∫⁻ x in s, ENNReal.ofReal (fX32 x) := by
  unfold μX32
  exact withDensity_apply (fun x => ENNReal.ofReal (fX32 x)) hs

private lemma muY32_apply_eq_lintegral (s : Set ℝ) (hs : MeasurableSet s) :
    μY32 s = ∫⁻ y in s, ENNReal.ofReal (fY32 y) := by
  unfold μY32
  exact withDensity_apply (fun y => ENNReal.ofReal (fY32 y)) hs

private lemma invNegSqrt_image :
    (fun y : ℝ => -Real.sqrt y) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (-1 : ℝ) 0 := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hypos : 0 < y := hy.1
    have hy1 : y < 1 := hy.2
    have hsqrtpos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hypos
    have hsqrtlt : Real.sqrt y < 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt hypos.le hy1
    exact ⟨by linarith, by linarith⟩
  · intro hx
    have hx0 : x < 0 := hx.2
    have hx1 : -1 < x := hx.1
    refine ⟨x ^ 2, ?_, ?_⟩
    · constructor
      · exact sq_pos_of_ne_zero (by linarith)
      · nlinarith [hx.1, hx.2]
    · change -Real.sqrt (x ^ 2) = x
      rw [Real.sqrt_sq_eq_abs, abs_of_neg hx0]
      ring

private lemma sqrt_image :
    (fun y : ℝ => Real.sqrt y) '' Set.Ioo (0 : ℝ) 4 = Set.Ioo (0 : ℝ) 2 := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hypos : 0 < y := hy.1
    have hy4 : y < 4 := hy.2
    have hsqrtpos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hypos
    have hsqrtlt : Real.sqrt y < 2 := by
      have h4 : Real.sqrt y < Real.sqrt 4 := Real.sqrt_lt_sqrt hypos.le hy4
      simpa [show Real.sqrt (4 : ℝ) = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] using h4
    exact ⟨hsqrtpos, hsqrtlt⟩
  · intro hx
    have hx0 : 0 < x := hx.1
    have hx2 : x < 2 := hx.2
    refine ⟨x ^ 2, ?_, ?_⟩
    · constructor
      · exact sq_pos_of_ne_zero (by linarith)
      · nlinarith [hx.1, hx.2]
    · change Real.sqrt (x ^ 2) = x
      rw [Real.sqrt_sq_eq_abs, abs_of_pos hx0]

private lemma branch_one_lintegral (T : Set ℝ) (hT : MeasurableSet T)
    [DecidablePred (· ∈ T)] :
    ∫⁻ x in Set.Ioo (-1 : ℝ) 0,
      ((fun x : ℝ => x ^ 2) ⁻¹' T).indicator (fun x => ENNReal.ofReal (fX32 x)) x
      = ∫⁻ y in Set.Ioo (0 : ℝ) 1,
          if y ∈ T then ENNReal.ofReal (1 / (4 * Real.sqrt y)) else 0 := by
  classical
  let U : ℝ → ENNReal :=
    ((fun x : ℝ => x ^ 2) ⁻¹' T).indicator (fun x => ENNReal.ofReal (fX32 x))
  change ∫⁻ x in Set.Ioo (-1 : ℝ) 0, U x = _
  let f' : ℝ → ℝ := fun y => -(1 / (2 * Real.sqrt y))
  have hderiv : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun y : ℝ => -Real.sqrt y) (f' y) (Set.Ioo (0 : ℝ) 1) y := by
    intro y hy
    have hypos : 0 < y := hy.1
    have hd : HasDerivAt (fun z : ℝ => -Real.sqrt z) (-(1 / (2 * Real.sqrt y))) y := by
      have h := Real.hasDerivAt_sqrt (x := y) (by linarith : y ≠ 0)
      exact h.neg
    exact hd.hasDerivWithinAt
  have hanti : AntitoneOn (fun y : ℝ => -Real.sqrt y) (Set.Ioo (0 : ℝ) 1) := by
    intro a ha b hb hab
    have hsqrt : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
    linarith
  calc ∫⁻ x in Set.Ioo (-1 : ℝ) 0, U x
      = ∫⁻ x in (fun y : ℝ => -Real.sqrt y) '' Set.Ioo (0 : ℝ) 1, U x := by
          rw [invNegSqrt_image]
    _ = ∫⁻ y in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (-f' y) * U (-Real.sqrt y) := by
          rw [lintegral_image_eq_lintegral_deriv_mul_of_antitoneOn
            measurableSet_Ioo hderiv hanti U]
    _ = ∫⁻ y in Set.Ioo (0 : ℝ) 1,
          if y ∈ T then ENNReal.ofReal (1 / (4 * Real.sqrt y)) else 0 := by
          refine setLIntegral_congr_fun measurableSet_Ioo ?_
          intro y hy
          have hypos : 0 < y := hy.1
          have hy1 : y < 1 := hy.2
          have hsqrtpos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hypos
          have hsqrtlt : Real.sqrt y < 1 := by
            rw [← Real.sqrt_one]
            exact Real.sqrt_lt_sqrt hypos.le hy1
          have hmemA : -1 < -Real.sqrt y ∧ -Real.sqrt y < 0 :=
            ⟨by linarith, by linarith⟩
          have hsq : (-Real.sqrt y) ^ 2 = y := by
            rw [neg_sq, Real.sq_sqrt hypos.le]
          have hnot2 : ¬ (0 ≤ -Real.sqrt y ∧ -Real.sqrt y < 2) := by
            rintro ⟨h0, _⟩
            linarith
          have hfX : fX32 (-Real.sqrt y) = 1 / 2 := by
            unfold fX32
            rw [ite_eq_left hmemA]
          have hU : U (-Real.sqrt y) =
              if y ∈ T then ENNReal.ofReal (1 / 2) else 0 := by
            unfold U
            by_cases hyT : y ∈ T
            · have hpre : -Real.sqrt y ∈ (fun x : ℝ => x ^ 2) ⁻¹' T := by
                simp only [Set.mem_preimage]
                rw [hsq]
                exact hyT
              rw [Set.indicator_of_mem hpre]
              simp [hfX, hyT]
            · have hpre : -Real.sqrt y ∉ (fun x : ℝ => x ^ 2) ⁻¹' T := by
                simp only [Set.mem_preimage]
                rw [hsq]
                exact hyT
              rw [Set.indicator_of_notMem hpre]
              simp [hyT]
          have hneg : -f' y = 1 / (2 * Real.sqrt y) := by
            unfold f'
            ring
          change ENNReal.ofReal (-f' y) * U (-Real.sqrt y) =
            (if y ∈ T then ENNReal.ofReal (1 / (4 * Real.sqrt y)) else 0)
          rw [hneg, hU]
          by_cases hyT : y ∈ T
          · rw [if_pos hyT, if_pos hyT,
              ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (2 * Real.sqrt y))]
            congr 1
            field_simp [hsqrtpos.ne']
            ring
          · simp [hyT]

private lemma branch_two_lintegral (T : Set ℝ) (hT : MeasurableSet T)
    [DecidablePred (· ∈ T)] :
    ∫⁻ x in Set.Ioo (0 : ℝ) 2,
      ((fun x : ℝ => x ^ 2) ⁻¹' T).indicator (fun x => ENNReal.ofReal (fX32 x)) x
      = ∫⁻ y in Set.Ioo (0 : ℝ) 4,
          if y ∈ T then ENNReal.ofReal (1 / (8 * Real.sqrt y)) else 0 := by
  classical
  let U : ℝ → ENNReal :=
    ((fun x : ℝ => x ^ 2) ⁻¹' T).indicator (fun x => ENNReal.ofReal (fX32 x))
  change ∫⁻ x in Set.Ioo (0 : ℝ) 2, U x = _
  let f' : ℝ → ℝ := fun y => 1 / (2 * Real.sqrt y)
  have hderiv : ∀ y ∈ Set.Ioo (0 : ℝ) 4,
      HasDerivWithinAt (fun y : ℝ => Real.sqrt y) (f' y) (Set.Ioo (0 : ℝ) 4) y := by
    intro y hy
    have hypos : 0 < y := hy.1
    have hd : HasDerivAt (fun z : ℝ => Real.sqrt z) (1 / (2 * Real.sqrt y)) y :=
      Real.hasDerivAt_sqrt (x := y) (by linarith : y ≠ 0)
    exact hd.hasDerivWithinAt
  have hmono : MonotoneOn (fun y : ℝ => Real.sqrt y) (Set.Ioo (0 : ℝ) 4) := by
    intro a ha b hb hab
    exact Real.sqrt_le_sqrt hab
  calc ∫⁻ x in Set.Ioo (0 : ℝ) 2, U x
      = ∫⁻ x in (fun y : ℝ => Real.sqrt y) '' Set.Ioo (0 : ℝ) 4, U x := by
          rw [sqrt_image]
    _ = ∫⁻ y in Set.Ioo (0 : ℝ) 4, ENNReal.ofReal (f' y) * U (Real.sqrt y) := by
          rw [lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn
            measurableSet_Ioo hderiv hmono U]
    _ = ∫⁻ y in Set.Ioo (0 : ℝ) 4,
          if y ∈ T then ENNReal.ofReal (1 / (8 * Real.sqrt y)) else 0 := by
          refine setLIntegral_congr_fun measurableSet_Ioo ?_
          intro y hy
          have hypos : 0 < y := hy.1
          have hy4 : y < 4 := hy.2
          have hsqrtpos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hypos
          have hsqrtlt : Real.sqrt y < 2 := by
            have h4 : Real.sqrt y < Real.sqrt 4 := Real.sqrt_lt_sqrt hypos.le hy4
            simpa [show Real.sqrt (4 : ℝ) = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] using h4
          have hmem2 : 0 ≤ Real.sqrt y ∧ Real.sqrt y < 2 := ⟨le_of_lt hsqrtpos, hsqrtlt⟩
          have hnot1 : ¬ (-1 < Real.sqrt y ∧ Real.sqrt y < 0) := by
            rintro ⟨_, hneg⟩
            linarith
          have hsq : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt hypos.le
          have hfX : fX32 (Real.sqrt y) = 1 / 4 := by
            unfold fX32
            rw [ite_eq_right hnot1, ite_eq_left hmem2]
          have hU : U (Real.sqrt y) =
              if y ∈ T then ENNReal.ofReal (1 / 4) else 0 := by
            unfold U
            by_cases hyT : y ∈ T
            · have hpre : Real.sqrt y ∈ (fun x : ℝ => x ^ 2) ⁻¹' T := by
                simp only [Set.mem_preimage]
                rw [hsq]
                exact hyT
              rw [Set.indicator_of_mem hpre]
              simp [hfX, hyT]
            · have hpre : Real.sqrt y ∉ (fun x : ℝ => x ^ 2) ⁻¹' T := by
                simp only [Set.mem_preimage]
                rw [hsq]
                exact hyT
              rw [Set.indicator_of_notMem hpre]
              simp [hyT]
          change ENNReal.ofReal (f' y) * U (Real.sqrt y) =
            (if y ∈ T then ENNReal.ofReal (1 / (8 * Real.sqrt y)) else 0)
          rw [hU]
          by_cases hyT : y ∈ T
          · rw [if_pos hyT, if_pos hyT,
              ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (2 * Real.sqrt y))]
            congr 1
            field_simp [hsqrtpos.ne']
            ring
          · simp [hyT]

private lemma measurable_F1 (T : Set ℝ) (hT : MeasurableSet T)
    [DecidablePred (· ∈ T)] :
    Measurable (fun y : ℝ => if y ∈ T then ENNReal.ofReal (1 / (4 * Real.sqrt y)) else 0) := by
  have hfun : Measurable (fun y : ℝ => ENNReal.ofReal (1 / (4 * Real.sqrt y))) := by fun_prop
  have hind : (fun y : ℝ => if y ∈ T then ENNReal.ofReal (1 / (4 * Real.sqrt y)) else 0) =
      T.indicator (fun y : ℝ => ENNReal.ofReal (1 / (4 * Real.sqrt y))) := by
    funext y
    by_cases hy : y ∈ T <;> simp [Set.indicator, hy]
  rw [hind]
  exact hfun.indicator hT

private lemma measurable_F2 (T : Set ℝ) (hT : MeasurableSet T)
    [DecidablePred (· ∈ T)] :
    Measurable (fun y : ℝ => if y ∈ T then ENNReal.ofReal (1 / (8 * Real.sqrt y)) else 0) := by
  have hfun : Measurable (fun y : ℝ => ENNReal.ofReal (1 / (8 * Real.sqrt y))) := by fun_prop
  have hind : (fun y : ℝ => if y ∈ T then ENNReal.ofReal (1 / (8 * Real.sqrt y)) else 0) =
      T.indicator (fun y : ℝ => ENNReal.ofReal (1 / (8 * Real.sqrt y))) := by
    funext y
    by_cases hy : y ∈ T <;> simp [Set.indicator, hy]
  rw [hind]
  exact hfun.indicator hT

theorem p3_2_1 : p3_2_1_stmt := by
  classical
  change Measure.map (fun x : ℝ => x ^ 2) μX32 = μY32
  apply Measure.ext
  intro T hT
  have hpre : MeasurableSet ((fun x : ℝ => x ^ 2) ⁻¹' T) := hT.preimage (by fun_prop)
  rw [Measure.map_apply (by fun_prop : Measurable fun x : ℝ => x ^ 2) hT]
  rw [muX32_apply_eq_lintegral _ hpre]
  rw [muY32_apply_eq_lintegral T hT]
  let U : ℝ → ENNReal :=
    ((fun x : ℝ => x ^ 2) ⁻¹' T).indicator (fun x => ENNReal.ofReal (fX32 x))
  let F : ℝ → ENNReal := T.indicator (fun y => ENNReal.ofReal (fY32 y))
  let F1 : ℝ → ENNReal := fun y =>
    if y ∈ T then ENNReal.ofReal (1 / (4 * Real.sqrt y)) else 0
  let F2 : ℝ → ENNReal := fun y =>
    if y ∈ T then ENNReal.ofReal (1 / (8 * Real.sqrt y)) else 0
  have hU_eq : ∫⁻ x in ((fun x : ℝ => x ^ 2) ⁻¹' T), ENNReal.ofReal (fX32 x) = ∫⁻ x, U x := by
    rw [← lintegral_indicator hpre (fun x => ENNReal.ofReal (fX32 x))]
  have hF_eq : ∫⁻ y in T, ENNReal.ofReal (fY32 y) = ∫⁻ y, F y := by
    rw [← lintegral_indicator hT (fun y => ENNReal.ofReal (fY32 y))]
  rw [hU_eq, hF_eq]
  let A1 : Set ℝ := Set.Ioo (-1 : ℝ) 0
  let A2 : Set ℝ := Set.Ioo (0 : ℝ) 2
  let A : Set ℝ := A1 ∪ A2
  have hA1m : MeasurableSet A1 := measurableSet_Ioo
  have hA2m : MeasurableSet A2 := measurableSet_Ioo
  have hAm : MeasurableSet A := hA1m.union hA2m
  have hdisjA : Disjoint A1 A2 := by
    rw [Set.disjoint_left]
    intro x h1 h2
    simp only [A1, A2, Set.mem_Ioo] at h1 h2
    linarith [h1.2, h2.1]
  have hUmeas : Measurable U := by
    change Measurable (((fun x : ℝ => x ^ 2) ⁻¹' T).indicator
      (fun x => ENNReal.ofReal (fX32 x)))
    exact fX32_measurable.ennreal_ofReal.indicator hpre
  have hbr1 : ∫⁻ x in A1, U x = ∫⁻ y in Set.Ioo (0 : ℝ) 1, F1 y := by
    change ∫⁻ x in Set.Ioo (-1 : ℝ) 0,
      ((fun x : ℝ => x ^ 2) ⁻¹' T).indicator (fun x => ENNReal.ofReal (fX32 x)) x
      = ∫⁻ y in Set.Ioo (0 : ℝ) 1,
          if y ∈ T then ENNReal.ofReal (1 / (4 * Real.sqrt y)) else 0
    exact branch_one_lintegral T hT
  have hbr2 : ∫⁻ x in A2, U x = ∫⁻ y in Set.Ioo (0 : ℝ) 4, F2 y := by
    change ∫⁻ x in Set.Ioo (0 : ℝ) 2,
      ((fun x : ℝ => x ^ 2) ⁻¹' T).indicator (fun x => ENNReal.ofReal (fX32 x)) x
      = ∫⁻ y in Set.Ioo (0 : ℝ) 4,
          if y ∈ T then ENNReal.ofReal (1 / (8 * Real.sqrt y)) else 0
    exact branch_two_lintegral T hT
  have hcompl_zero : ∫⁻ x in Aᶜ, U x = 0 := by
    have hzero_ae : U =ᵐ[volume.restrict Aᶜ] 0 := by
      have hne0 : ∀ᵐ x ∂(volume.restrict Aᶜ), x ≠ 0 :=
        ae_restrict_of_ae (Measure.ae_ne (μ := volume) 0)
      filter_upwards [hne0, ae_restrict_mem hAm.compl] with x hxne hxAc
      have hfXzero : fX32 x = 0 := by
        unfold fX32
        by_cases h1 : -1 < x ∧ x < 0
        · exact absurd (Or.inl h1) hxAc
        · by_cases h2 : 0 ≤ x ∧ x < 2
          · have hxpos : 0 < x := lt_of_le_of_ne h2.1 (Ne.symm hxne)
            exact absurd (Or.inr ⟨hxpos, h2.2⟩) hxAc
          · rw [ite_eq_right h1, ite_eq_right h2]
      unfold U
      simp [hfXzero]
    change ∫⁻ x, U x ∂(volume.restrict Aᶜ) = 0
    exact (lintegral_eq_zero_iff' hUmeas.aemeasurable).mpr hzero_ae
  have hA_split : ∫⁻ x in A, U x =
      (∫⁻ x in A1, U x) + (∫⁻ x in A2, U x) := by
    change ∫⁻ x in A1 ∪ A2, U x = _
    exact lintegral_union (μ := volume) (f := U) hA2m hdisjA
  have hUall : (∫⁻ x, U x) = (∫⁻ x in A1, U x) + (∫⁻ x in A2, U x) := by
    have hc := lintegral_add_compl (μ := volume) U hAm
    rw [hA_split, hcompl_zero, add_zero] at hc
    exact hc.symm
  have hFzero_out : ∀ y : ℝ, y ∉ Set.Ioo (0 : ℝ) 4 → F y = 0 := by
    intro y hy
    unfold F
    by_cases hyT : y ∈ T
    · rw [Set.indicator_of_mem hyT]
      have hfy0 : fY32 y = 0 := by
        unfold fY32
        have h1 : ¬ (0 < y ∧ y < 1) := by
          rintro ⟨h0, h1⟩
          exact hy ⟨h0, by linarith⟩
        have h2 : ¬ (1 ≤ y ∧ y < 4) := by
          rintro ⟨h1, h4⟩
          exact hy ⟨by linarith, h4⟩
        rw [ite_eq_right h1, ite_eq_right h2]
      simp [hfy0]
    · rw [Set.indicator_of_notMem hyT]
  have hFall : (∫⁻ y, F y) = ∫⁻ y in Set.Ioo (0 : ℝ) 4, F y := by
    have hind : (Set.Ioo (0 : ℝ) 4).indicator F = F := by
      funext y
      by_cases hy : y ∈ Set.Ioo (0 : ℝ) 4
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy, hFzero_out y hy]
    calc (∫⁻ y, F y) = ∫⁻ y, (Set.Ioo (0 : ℝ) 4).indicator F y := by rw [hind]
      _ = ∫⁻ y in Set.Ioo (0 : ℝ) 4, F y := lintegral_indicator measurableSet_Ioo F
  have hsplit04 : Set.Ioo (0 : ℝ) 4 = Set.Ioo (0 : ℝ) 1 ∪ Set.Ico (1 : ℝ) 4 := by
    ext y
    constructor
    · intro hy
      simp only [Set.mem_Ioo] at hy
      rcases lt_or_ge y 1 with h | h
      · exact Or.inl ⟨hy.1, h⟩
      · exact Or.inr ⟨h, hy.2⟩
    · intro hy
      simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ico] at hy
      rcases hy with ⟨h0, h1⟩ | ⟨h1, h4⟩
      · exact ⟨h0, by linarith⟩
      · exact ⟨by linarith, h4⟩
  have hdisj04 : Disjoint (Set.Ioo (0 : ℝ) 1) (Set.Ico (1 : ℝ) 4) := by
    rw [Set.disjoint_left]
    intro y h1 h2
    simp only [Set.mem_Ioo, Set.mem_Ico] at h1 h2
    linarith [h1.2, h2.1]
  have hF04_split : ∫⁻ y in Set.Ioo (0 : ℝ) 4, F y =
      (∫⁻ y in Set.Ioo (0 : ℝ) 1, F y) +
        (∫⁻ y in Set.Ico (1 : ℝ) 4, F y) := by
    rw [hsplit04]
    exact lintegral_union (μ := volume) (f := F) measurableSet_Ico hdisj04
  have hF2_split : ∫⁻ y in Set.Ioo (0 : ℝ) 4, F2 y =
      (∫⁻ y in Set.Ioo (0 : ℝ) 1, F2 y) +
        (∫⁻ y in Set.Ico (1 : ℝ) 4, F2 y) := by
    rw [hsplit04]
    exact lintegral_union (μ := volume) (f := F2) measurableSet_Ico hdisj04
  have hF_eq12 : Set.EqOn F (fun y => F1 y + F2 y) (Set.Ioo (0 : ℝ) 1) := by
    intro y hy
    have hypos : 0 < y := hy.1
    have hy1 : y < 1 := hy.2
    have hsqrtpos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hypos
    unfold F F1 F2
    by_cases hyT : y ∈ T
    · rw [Set.indicator_of_mem hyT]
      simp only [hyT, ite_true]
      have hfy : fY32 y = 3 / (8 * Real.sqrt y) := by
        unfold fY32
        rw [ite_eq_left ⟨hypos, hy1⟩]
      change ENNReal.ofReal (fY32 y) = _
      rw [hfy]
      rw [← ENNReal.ofReal_add (by positivity : 0 ≤ 1 / (4 * Real.sqrt y))
        (by positivity : 0 ≤ 1 / (8 * Real.sqrt y))]
      congr 1
      field_simp [hsqrtpos.ne']
      ring
    · rw [Set.indicator_of_notMem hyT]
      simp [F1, F2, hyT]
  have hF_eq2 : Set.EqOn F F2 (Set.Ico (1 : ℝ) 4) := by
    intro y hy
    have hy1 : 1 ≤ y := hy.1
    have hy4 : y < 4 := hy.2
    unfold F F2
    by_cases hyT : y ∈ T
    · rw [Set.indicator_of_mem hyT]
      simp only [hyT, ite_true]
      have hfy : fY32 y = 1 / (8 * Real.sqrt y) := by
        unfold fY32
        have hnot1 : ¬ (0 < y ∧ y < 1) := by
          rintro ⟨_, h1⟩
          linarith
        rw [ite_eq_right hnot1, ite_eq_left ⟨hy1, hy4⟩]
      change ENNReal.ofReal (fY32 y) = _
      rw [hfy]
    · rw [Set.indicator_of_notMem hyT]
      simp [F2, hyT]
  have hF1meas : Measurable F1 := measurable_F1 T hT
  have hF2meas : Measurable F2 := measurable_F2 T hT
  have hI1 : ∫⁻ y in Set.Ioo (0 : ℝ) 1, F y =
      (∫⁻ y in Set.Ioo (0 : ℝ) 1, F1 y) +
        (∫⁻ y in Set.Ioo (0 : ℝ) 1, F2 y) := by
    calc ∫⁻ y in Set.Ioo (0 : ℝ) 1, F y
        = ∫⁻ y in Set.Ioo (0 : ℝ) 1, (fun y => F1 y + F2 y) y :=
          setLIntegral_congr_fun measurableSet_Ioo hF_eq12
      _ = (∫⁻ y in Set.Ioo (0 : ℝ) 1, F1 y) +
            (∫⁻ y in Set.Ioo (0 : ℝ) 1, F2 y) := by
          convert (lintegral_add_left (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) hF1meas F2) using 1
  have hI2 : ∫⁻ y in Set.Ico (1 : ℝ) 4, F y = ∫⁻ y in Set.Ico (1 : ℝ) 4, F2 y :=
    setLIntegral_congr_fun measurableSet_Ico hF_eq2
  have hstep2 : (∫⁻ x in A1, U x) + (∫⁻ x in A2, U x) =
      (∫⁻ y in Set.Ioo (0 : ℝ) 1, F1 y) +
        (∫⁻ y in Set.Ioo (0 : ℝ) 4, F2 y) := by
    exact congrArg₂ (fun a b => a + b) hbr1 hbr2
  calc (∫⁻ x, U x)
      = (∫⁻ x in A1, U x) + (∫⁻ x in A2, U x) := hUall
    _ = (∫⁻ y in Set.Ioo (0 : ℝ) 1, F1 y) +
          (∫⁻ y in Set.Ioo (0 : ℝ) 4, F2 y) := hstep2
    _ = (∫⁻ y in Set.Ioo (0 : ℝ) 1, F1 y) +
          ((∫⁻ y in Set.Ioo (0 : ℝ) 1, F2 y) +
            (∫⁻ y in Set.Ico (1 : ℝ) 4, F2 y)) := by rw [hF2_split]
    _ = ((∫⁻ y in Set.Ioo (0 : ℝ) 1, F1 y) +
          (∫⁻ y in Set.Ioo (0 : ℝ) 1, F2 y)) +
          (∫⁻ y in Set.Ico (1 : ℝ) 4, F2 y) := by ac_rfl
    _ = ((∫⁻ y in Set.Ioo (0 : ℝ) 1, F1 y) +
          (∫⁻ y in Set.Ioo (0 : ℝ) 1, F2 y)) +
          (∫⁻ y in Set.Ico (1 : ℝ) 4, F y) := by rw [← hI2]
    _ = (∫⁻ y in Set.Ioo (0 : ℝ) 1, F y) +
          (∫⁻ y in Set.Ico (1 : ℝ) 4, F y) := by rw [← hI1]
    _ = ∫⁻ y in Set.Ioo (0 : ℝ) 4, F y := hF04_split.symm
    _ = ∫⁻ y, F y := hFall.symm
private lemma integral_Ioo_neg_one_zero (f : ℝ → ℝ) :
    ∫ x in Set.Ioo (-1 : ℝ) 0, f x = ∫ x in (-1 : ℝ)..0, f x := by
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0)]

private lemma integral_Ico_zero_two (f : ℝ → ℝ) :
    ∫ x in Set.Ico (0 : ℝ) 2, f x = ∫ x in (0 : ℝ)..2, f x := by
  rw [setIntegral_congr_set (MeasureTheory.Ico_ae_eq_Ioc (μ := volume)),
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]

private lemma integral_muX32 (g : ℝ → ℝ) (hg : Continuous g) :
    ∫ x : ℝ, g x ∂μX32 =
      (∫ x in Set.Ioo (-1 : ℝ) 0, (1 / 2 : ℝ) * g x) +
        (∫ x in Set.Ico (0 : ℝ) 2, (1 / 4 : ℝ) * g x) := by
  unfold μX32
  rw [integral_withDensity_eq_integral_toReal_smul
    (fX32_measurable.ennreal_ofReal)
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top) g]
  simp_rw [ENNReal.toReal_ofReal (fX32_nonneg _), smul_eq_mul]
  have hzero : ∀ x : ℝ, x ∉ Set.Ioo (-1 : ℝ) 2 → fX32 x * g x = 0 := by
    intro x hx
    have h1 : ¬ (-1 < x ∧ x < 0) := by
      rintro ⟨h1, h2⟩
      exact hx ⟨h1, by linarith⟩
    have h2 : ¬ (0 ≤ x ∧ x < 2) := by
      rintro ⟨h1, h2⟩
      exact hx ⟨by linarith, h2⟩
    unfold fX32
    rw [ite_eq_right h1, ite_eq_right h2]
    ring
  have hsplit : Set.Ioo (-1 : ℝ) 2 = Set.Ioo (-1 : ℝ) 0 ∪ Set.Ico (0 : ℝ) 2 := by
    ext x
    constructor
    · intro hx
      simp only [Set.mem_Ioo] at hx
      rcases lt_or_ge x 0 with h | h
      · exact Or.inl ⟨hx.1, h⟩
      · exact Or.inr ⟨h, hx.2⟩
    · intro hx
      simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ico] at hx
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1, by linarith⟩
      · exact ⟨by linarith, h2⟩
  have hdisj : Disjoint (Set.Ioo (-1 : ℝ) 0) (Set.Ico (0 : ℝ) 2) := by
    rw [Set.disjoint_left]
    intro x h1 h2
    simp only [Set.mem_Ioo, Set.mem_Ico] at h1 h2
    linarith [h1.2, h2.1]
  have hEq1 : Set.EqOn (fun x : ℝ => (1 / 2 : ℝ) * g x)
      (fun x : ℝ => fX32 x * g x) (Set.Ioo (-1 : ℝ) 0) := by
    intro x hx
    have hf : fX32 x = 1 / 2 := by
      unfold fX32
      rw [ite_eq_left ⟨hx.1, hx.2⟩]
    change (1 / 2 : ℝ) * g x = fX32 x * g x
    rw [hf]
  have hEq2 : Set.EqOn (fun x : ℝ => (1 / 4 : ℝ) * g x)
      (fun x : ℝ => fX32 x * g x) (Set.Ico (0 : ℝ) 2) := by
    intro x hx
    have hnot1 : ¬ (-1 < x ∧ x < 0) := by
      rintro ⟨_, h2⟩
      linarith [hx.1]
    have hf : fX32 x = 1 / 4 := by
      unfold fX32
      rw [ite_eq_right hnot1, ite_eq_left ⟨hx.1, hx.2⟩]
    change (1 / 4 : ℝ) * g x = fX32 x * g x
    rw [hf]
  have hfs : IntegrableOn (fun x : ℝ => fX32 x * g x) (Set.Ioo (-1 : ℝ) 0) volume := by
    have hint : IntegrableOn (fun x : ℝ => (1 / 2 : ℝ) * g x) (Set.Icc (-1 : ℝ) 0) volume :=
      ((hg.const_mul (1 / 2)).continuousOn).integrableOn_Icc
    have hmono := hint.mono_set (s := Set.Ioo (-1 : ℝ) 0) (by
      intro x hx
      exact ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
    exact (integrableOn_congr_fun hEq1 measurableSet_Ioo).mp hmono
  have hft : IntegrableOn (fun x : ℝ => fX32 x * g x) (Set.Ico (0 : ℝ) 2) volume := by
    have hint : IntegrableOn (fun x : ℝ => (1 / 4 : ℝ) * g x) (Set.Icc (0 : ℝ) 2) volume :=
      ((hg.const_mul (1 / 4)).continuousOn).integrableOn_Icc
    have hmono := hint.mono_set (s := Set.Ico (0 : ℝ) 2) (by
      intro x hx
      exact ⟨hx.1, le_of_lt hx.2⟩)
    exact (integrableOn_congr_fun hEq2 measurableSet_Ico).mp hmono
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  rw [hsplit]
  rw [setIntegral_union hdisj measurableSet_Ico hfs hft]
  have hI1 : ∫ x in Set.Ioo (-1 : ℝ) 0, fX32 x * g x =
      ∫ x in Set.Ioo (-1 : ℝ) 0, (1 / 2 : ℝ) * g x :=
    setIntegral_congr_fun measurableSet_Ioo hEq1.symm
  have hI2 : ∫ x in Set.Ico (0 : ℝ) 2, fX32 x * g x =
      ∫ x in Set.Ico (0 : ℝ) 2, (1 / 4 : ℝ) * g x :=
    setIntegral_congr_fun measurableSet_Ico hEq2.symm
  rw [hI1, hI2]

private lemma integral_id_muX32 : ∫ x : ℝ, x ∂μX32 = 1 / 4 := by
  rw [integral_muX32 (fun x : ℝ => x) continuous_id]
  have h1 : ∫ x in Set.Ioo (-1 : ℝ) 0, (1 / 2 : ℝ) * x = -1 / 4 := by
    rw [integral_Ioo_neg_one_zero, intervalIntegral.integral_const_mul, integral_id]
    norm_num
  have h2 : ∫ x in Set.Ico (0 : ℝ) 2, (1 / 4 : ℝ) * x = 1 / 2 := by
    rw [integral_Ico_zero_two, intervalIntegral.integral_const_mul, integral_id]
    norm_num
  rw [h1, h2]
  norm_num

private lemma integral_sq_muX32 : ∫ x : ℝ, x ^ 2 ∂μX32 = 5 / 6 := by
  rw [integral_muX32 (fun x : ℝ => x ^ 2) (by fun_prop)]
  have h1 : ∫ x in Set.Ioo (-1 : ℝ) 0, (1 / 2 : ℝ) * x ^ 2 = 1 / 6 := by
    rw [integral_Ioo_neg_one_zero, intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  have h2 : ∫ x in Set.Ico (0 : ℝ) 2, (1 / 4 : ℝ) * x ^ 2 = 2 / 3 := by
    rw [integral_Ico_zero_two, intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  rw [h1, h2]
  norm_num

private lemma integral_cube_muX32 : ∫ x : ℝ, x ^ 3 ∂μX32 = 7 / 8 := by
  rw [integral_muX32 (fun x : ℝ => x ^ 3) (by fun_prop)]
  have h1 : ∫ x in Set.Ioo (-1 : ℝ) 0, (1 / 2 : ℝ) * x ^ 3 = -1 / 8 := by
    rw [integral_Ioo_neg_one_zero, intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  have h2 : ∫ x in Set.Ico (0 : ℝ) 2, (1 / 4 : ℝ) * x ^ 3 = 1 := by
    rw [integral_Ico_zero_two, intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  rw [h1, h2]
  norm_num

private noncomputable def covPolyPrimitive (x : ℝ) : ℝ :=
  x ^ 4 / 4 - x ^ 3 / 12 - (5 / 12) * x ^ 2 + (5 / 24) * x

private lemma integral_cov_poly (a b : ℝ) :
    ∫ x in a..b, ((x - (1 / 4 : ℝ)) * (x ^ 2 - (5 / 6 : ℝ))) =
      covPolyPrimitive b - covPolyPrimitive a := by
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt covPolyPrimitive
      ((x - (1 / 4 : ℝ)) * (x ^ 2 - (5 / 6 : ℝ))) x := by
    intro x _
    have h4 : HasDerivAt (fun y : ℝ => y ^ 4) (4 * x ^ 3) x := by
      simpa using hasDerivAt_pow 4 x
    have h3 : HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by
      simpa using hasDerivAt_pow 3 x
    have h2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have h1 : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
    have hcomb : HasDerivAt
        (fun y : ℝ => y ^ 4 / 4 - y ^ 3 / 12 - (5 / 12) * y ^ 2 + (5 / 24) * y)
        (x ^ 3 - x ^ 2 / 4 - (5 / 6) * x + 5 / 24) x := by
      convert ((((h4.div_const 4).sub (h3.div_const 12)).sub
        ((h2.const_mul (5 / 12)))).add (h1.const_mul (5 / 24))) using 1
      ring
    unfold covPolyPrimitive
    convert hcomb using 1
    ring
  have hint : IntervalIntegrable
      (fun x : ℝ => (x - (1 / 4 : ℝ)) * (x ^ 2 - (5 / 6 : ℝ))) volume a b :=
    (by fun_prop : Continuous
      fun x : ℝ => (x - (1 / 4 : ℝ)) * (x ^ 2 - (5 / 6 : ℝ))).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]

theorem p3_2_2 : p3_2_2_stmt := by
  change ProbabilityTheory.covariance (fun x : ℝ => x) (fun x : ℝ => x ^ 2) μX32 = 2 / 3
  unfold ProbabilityTheory.covariance
  change (∫ x : ℝ, (x - (∫ y : ℝ, y ∂μX32)) *
      (x ^ 2 - (∫ y : ℝ, y ^ 2 ∂μX32)) ∂μX32) = 2 / 3
  rw [integral_id_muX32, integral_sq_muX32]
  have hgcont : Continuous fun x : ℝ => (x - (1 / 4 : ℝ)) * (x ^ 2 - (5 / 6 : ℝ)) := by
    fun_prop
  rw [integral_muX32 _ hgcont]
  rw [integral_Ioo_neg_one_zero, integral_Ico_zero_two]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [integral_cov_poly (-1) 0, integral_cov_poly 0 2]
  unfold covPolyPrimitive
  norm_num

private lemma muX32_real_eq_integral (s : Set ℝ) (hs : MeasurableSet s) :
    μX32.real s = ∫ x in s, fX32 x := by
  unfold μX32
  rw [withDensity_real_apply_eq_integral
    (f := fun x => ENNReal.ofReal (fX32 x))
    (fX32_measurable.ennreal_ofReal.aemeasurable)
    (ae_of_all _ fun x _ => ENNReal.ofReal_lt_top)
    hs.nullMeasurableSet]
  refine setIntegral_congr_fun hs ?_
  intro x _
  exact ENNReal.toReal_ofReal (fX32_nonneg x)

theorem p3_2_3 : p3_2_3_stmt := by
  classical
  change μX32.real {x : ℝ | x ≤ -(1 / 2) ∧ x ^ 2 ≤ 4} = 1 / 4
  have hS : {x : ℝ | x ≤ -(1 / 2) ∧ x ^ 2 ≤ 4} = Set.Icc (-2 : ℝ) (-(1 / 2)) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_Icc]
    constructor
    · rintro ⟨hx, hsq⟩
      constructor
      · by_contra hnot
        have hxlt : x < -2 := lt_of_not_ge hnot
        nlinarith [hx, hsq, hxlt]
      · exact hx
    · rintro ⟨h1, h2⟩
      constructor
      · linarith
      · nlinarith [h1, h2]
  rw [hS, muX32_real_eq_integral _ measurableSet_Icc]
  let T : Set ℝ := Set.Ioc (-1 : ℝ) (-(1 / 2))
  have hTmeas : MeasurableSet T := measurableSet_Ioc
  have hTsub : T ⊆ Set.Icc (-2 : ℝ) (-(1 / 2)) := by
    intro x hx
    simp only [T, Set.mem_Ioc, Set.mem_Icc] at hx ⊢
    exact ⟨by linarith [hx.1], hx.2⟩
  have hcongr : Set.EqOn (fun x : ℝ => fX32 x)
      (T.indicator (fun _ => (1 / 2 : ℝ))) (Set.Icc (-2 : ℝ) (-(1 / 2))) := by
    intro x hx
    by_cases hxT : x ∈ T
    · have hmem : -1 < x ∧ x < 0 := by
        rcases hxT with ⟨h1, h2⟩
        exact ⟨h1, by linarith⟩
      have hf : fX32 x = 1 / 2 := by
        unfold fX32
        rw [ite_eq_left hmem]
      change fX32 x = (T.indicator (fun _ => (1 / 2 : ℝ))) x
      rw [Set.indicator_of_mem hxT, hf]
    · have hxle : x ≤ -1 := by
        by_contra hnot
        have hxgt : -1 < x := lt_of_not_ge hnot
        exact hxT ⟨hxgt, hx.2⟩
      have hf : fX32 x = 0 := by
        unfold fX32
        have hnot1 : ¬ (-1 < x ∧ x < 0) := by
          rintro ⟨h1, _⟩
          linarith
        have hnot2 : ¬ (0 ≤ x ∧ x < 2) := by
          rintro ⟨h0, _⟩
          linarith
        rw [ite_eq_right hnot1, ite_eq_right hnot2]
      change fX32 x = (T.indicator (fun _ => (1 / 2 : ℝ))) x
      rw [Set.indicator_of_notMem hxT, hf]
  rw [setIntegral_congr_fun measurableSet_Icc hcongr]
  rw [setIntegral_indicator hTmeas]
  have hTS : Set.Icc (-2 : ℝ) (-(1 / 2)) ∩ T = T := Set.inter_eq_right.mpr hTsub
  rw [hTS, setIntegral_const]
  unfold T
  rw [measureReal_def, Real.volume_Ioc]
  norm_num

theorem p3_2 : p3_2_stmt := ⟨p3_2_1, p3_2_2, p3_2_3⟩
end

end awesome_exams.ma212.final.y2019_spring.p3_2
