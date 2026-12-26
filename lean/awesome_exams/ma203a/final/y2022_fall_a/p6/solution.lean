module

public import awesome_exams.ma203a.final.y2022_fall_a.p6.statement

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma203a.final.y2022_fall_a.p6

open MeasureTheory Set Filter
open scoped Topology Interval

@[expose] public section

private noncomputable def Hw (x : ℝ) : ℝ :=
  Real.arctan x / (x + 1)

private noncomputable def Hf (x : ℝ) : ℝ :=
  -3 * Real.cos x / 4 + Real.cos (3 * x) / 12

private noncomputable def Hv (x : ℝ) : ℝ :=
  ((1 / (1 + x ^ 2)) * (x + 1) - Real.arctan x) / (x + 1) ^ 2

private lemma H_abs_le (x : ℝ) : |Hf x| ≤ 1 := by
  have h1 := Real.abs_cos_le_one x
  have h2 := Real.abs_cos_le_one (3 * x)
  rw [abs_le] at h1 h2
  obtain ⟨h1l, h1u⟩ := h1
  obtain ⟨h2l, h2u⟩ := h2
  rw [abs_le]
  unfold Hf
  constructor <;> linarith

private lemma Hw_hasDerivAt {x : ℝ} (hx : 1 ≤ x) : HasDerivAt Hw (Hv x) x := by
  have hne : x + 1 ≠ 0 := by linarith
  have harc : HasDerivAt Real.arctan (1 / (1 + x ^ 2)) x := Real.hasDerivAt_arctan x
  have hlin : HasDerivAt (fun y : ℝ => y + 1) 1 x := (hasDerivAt_id x).add_const 1
  have hdiv := harc.div hlin hne
  apply HasDerivAt.congr_deriv (hdiv : HasDerivAt (fun y : ℝ => Real.arctan y / (y + 1)) _ x)
  unfold Hv
  field_simp

private lemma Hw_abs_le {x : ℝ} (hx : 1 ≤ x) : |Hw x| ≤ 2 / (x + 1) := by
  have hx1 : (0 : ℝ) < x + 1 := by linarith
  have harc1 : |Real.arctan x| ≤ 2 := by
    rw [abs_le]
    constructor
    · linarith [Real.neg_pi_div_two_lt_arctan x, Real.pi_lt_four]
    · linarith [Real.arctan_lt_pi_div_two x, Real.pi_lt_four]
  rw [Hw, abs_div, abs_of_pos hx1]
  exact div_le_div_of_nonneg_right harc1 hx1.le

private lemma Hv_abs_le {x : ℝ} (hx : 1 ≤ x) : |Hv x| ≤ 4 / (x + 1) ^ 2 := by
  have hxp : (0 : ℝ) < x + 1 := by linarith
  have hxfrac : x / (1 + x ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg (x - 1)]
  have hxfrac0 : 0 ≤ x / (1 + x ^ 2) := by positivity
  have hinv_le : 1 / (1 + x ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg x]
  have hinv0 : 0 ≤ 1 / (1 + x ^ 2) := by positivity
  have harc1 : |Real.arctan x| ≤ 2 := by
    rw [abs_le]
    constructor
    · linarith [Real.neg_pi_div_two_lt_arctan x, Real.pi_lt_four]
    · linarith [Real.arctan_lt_pi_div_two x, Real.pi_lt_four]
  unfold Hv
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (x + 1) ^ 2)]
  apply (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < (x + 1) ^ 2)).mpr
  have heq : (1 / (1 + x ^ 2)) * (x + 1) - Real.arctan x =
      (x / (1 + x ^ 2) + 1 / (1 + x ^ 2)) - Real.arctan x := by ring
  rw [heq]
  rw [abs_le] at harc1 ⊢
  constructor <;> linarith

private lemma H_hasDerivAt (x : ℝ) : HasDerivAt Hf ((Real.sin x) ^ 3) x := by
  have h1 : HasDerivAt (fun y : ℝ => -3 * Real.cos y / 4) (3 * Real.sin x / 4) x := by
    convert (((Real.hasDerivAt_cos x).const_mul (-3)).div_const 4) using 1
    ring
  have h2 : HasDerivAt (fun y : ℝ => Real.cos (3 * y) / 12) (-3 * Real.sin (3 * x) / 12) x := by
    have hinner : HasDerivAt (fun y : ℝ => 3 * y) 3 x := by
      simpa using (hasDerivAt_id x).const_mul 3
    convert (((Real.hasDerivAt_cos (3 * x)).comp x hinner).div_const 12) using 1
    · ext y
      simp
    · ring
  apply HasDerivAt.congr_deriv (h1.add h2)
  rw [Real.sin_three_mul]
  ring

private lemma g_eq_Hw_deriv {x : ℝ} (hx : 1 ≤ x) :
    g x = Hw x * (Real.sin x) ^ 3 := by
  have hne : x + 1 ≠ 0 := by linarith
  unfold g Hw
  ring

private lemma g_contOn {a b : ℝ} (ha : (0 : ℝ) ≤ a) (hab : a ≤ b) :
    ContinuousOn g (Set.uIcc a b) := by
  rw [Set.uIcc_of_le hab]
  unfold g
  apply ContinuousOn.div
  · exact Real.continuous_arctan.continuousOn.mul (Real.continuous_sin.continuousOn.pow 3)
  · exact continuous_id.continuousOn.add continuous_const.continuousOn
  · intro x hx
    have hx0 : 0 ≤ x := le_trans ha hx.1
    linarith

private lemma Hv_contOn {a b : ℝ} (ha : (1 : ℝ) ≤ a) (hab : a ≤ b) :
    ContinuousOn Hv (Set.uIcc a b) := by
  rw [Set.uIcc_of_le hab]
  unfold Hv
  apply ContinuousOn.div
  · apply ContinuousOn.sub _ Real.continuous_arctan.continuousOn
    apply ContinuousOn.mul _ (continuous_id.continuousOn.add continuous_const.continuousOn)
    exact continuousOn_const.div
      (continuous_const.continuousOn.add (continuous_id.continuousOn.pow 2))
      (by intro x _; positivity)
  · exact ((continuous_id.continuousOn.add continuous_const.continuousOn).pow 2)
  · intro x hx
    have hx1 : 1 ≤ x := le_trans ha hx.1
    have hpos : (0 : ℝ) < (x + 1) ^ 2 := by positivity
    exact ne_of_gt hpos

private lemma Hf_cont (a b : ℝ) : ContinuousOn Hf (Set.uIcc a b) := by
  have hc : Continuous Hf := by
    unfold Hf
    fun_prop
  exact hc.continuousOn

private lemma Hw_contOn {a b : ℝ} (ha : (1 : ℝ) ≤ a) (hab : a ≤ b) :
    ContinuousOn Hw (Set.uIcc a b) := by
  rw [Set.uIcc_of_le hab]
  exact Real.continuous_arctan.continuousOn.div
    (continuous_id.continuousOn.add continuous_const.continuousOn)
    (by intro x hx; have hx1 : 1 ≤ x := le_trans ha hx.1; linarith)

private lemma sin3_contOn (a b : ℝ) : ContinuousOn (fun x : ℝ => (Real.sin x) ^ 3) (Set.uIcc a b) :=
  (Real.continuous_sin.pow 3).continuousOn

private lemma tail_integrable {A B : ℝ} (hA : (1 : ℝ) ≤ A) (hAB : A ≤ B) :
    IntervalIntegrable (fun x => Hv x * Hf x) volume A B :=
  ((Hv_contOn hA hAB).mul (Hf_cont A B)).intervalIntegrable

private lemma integral_Hv_sub {A B : ℝ} (hA : (1 : ℝ) ≤ A) (hAB : A ≤ B) :
    (∫ x in A..B, 4 / (x + 1) ^ 2) = 4 / (A + 1) - 4 / (B + 1) := by
  have hderiv : ∀ x ∈ Set.uIcc A B, HasDerivAt (fun y : ℝ => -4 / (y + 1)) (4 / (x + 1) ^ 2) x := by
    intro x hx
    rw [Set.uIcc_of_le hAB] at hx
    have hx1 : 1 ≤ x := le_trans hA hx.1
    have hne : x + 1 ≠ 0 := by linarith
    have hlin : HasDerivAt (fun y : ℝ => y + 1) 1 x := (hasDerivAt_id x).add_const 1
    have hdiv := (hasDerivAt_const x (4 : ℝ)).div hlin hne
    have hneg := hdiv.neg
    convert hneg using 1
    · ext y
      simp [neg_div]
    · field_simp
      ring
  have hint : IntervalIntegrable (fun x : ℝ => 4 / (x + 1) ^ 2) volume A B := by
    apply ContinuousOn.intervalIntegrable (μ := volume)
    apply ContinuousOn.div continuousOn_const
    · exact (continuous_id.add continuous_const).continuousOn.pow 2
    · intro x hx
      rw [Set.uIcc_of_le hAB] at hx
      have hx1 : 1 ≤ x := le_trans hA hx.1
      positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private lemma F_tail_bound {A B : ℝ} (hA : (1 : ℝ) ≤ A) (hAB : A ≤ B) :
    |∫ x in A..B, Hv x * Hf x| ≤ 4 / (A + 1) := by
  have hcont1 := Hv_contOn hA hAB
  have hcont2 := Hf_cont A B
  have hint := tail_integrable hA hAB
  have hineq : |∫ x in A..B, Hv x * Hf x| ≤ ∫ x in A..B, 4 / (x + 1) ^ 2 := by
    calc
      |∫ x in A..B, Hv x * Hf x| ≤ ∫ x in A..B, |Hv x * Hf x| :=
        intervalIntegral.abs_integral_le_integral_abs hAB
      _ ≤ ∫ x in A..B, 4 / (x + 1) ^ 2 := by
        apply intervalIntegral.integral_mono_on (μ := volume) hAB
        · exact hint.abs
        · apply ContinuousOn.intervalIntegrable (μ := volume)
          apply ContinuousOn.div continuousOn_const
          · exact (continuous_id.add continuous_const).continuousOn.pow 2
          · intro x hx
            rw [Set.uIcc_of_le hAB] at hx
            have hx1 : 1 ≤ x := le_trans hA hx.1
            have hpos : (0 : ℝ) < (x + 1) ^ 2 := by nlinarith [hx1]
            exact ne_of_gt hpos
        · intro x hx
          have hx1 : 1 ≤ x := le_trans hA hx.1
          rw [abs_mul]
          calc
            |Hv x| * |Hf x| ≤ |Hv x| * 1 :=
              mul_le_mul_of_nonneg_left (H_abs_le x) (abs_nonneg _)
            _ = |Hv x| := mul_one _
            _ ≤ 4 / (x + 1) ^ 2 := Hv_abs_le hx1
  rw [integral_Hv_sub hA hAB] at hineq
  have hB1 : (1 : ℝ) ≤ B := le_trans hA hAB
  have hpos : (0 : ℝ) ≤ 4 / (B + 1) := div_nonneg (by norm_num) (by linarith)
  linarith

private lemma g_integrable {A B : ℝ} (hA : (1 : ℝ) ≤ A) (hAB : A ≤ B) :
    IntervalIntegrable g volume A B := (g_contOn (by linarith) hAB).intervalIntegrable

private lemma G_ibp (R : ℝ) (hR : (1 : ℝ) ≤ R) :
    (∫ x in (1 : ℝ)..R, g x) =
      Hw R * Hf R - Hw 1 * Hf 1 - ∫ x in (1 : ℝ)..R, Hv x * Hf x := by
  have hEq : EqOn (fun x => Hw x * (Real.sin x) ^ 3) g (Set.uIcc (1 : ℝ) R) := by
    rw [Set.uIcc_of_le hR]
    intro x hx
    exact (g_eq_Hw_deriv hx.1).symm
  rw [← intervalIntegral.integral_congr hEq]
  exact intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x hx => Hw_hasDerivAt (by rw [Set.uIcc_of_le hR] at hx; exact hx.1))
    (fun x _ => H_hasDerivAt x)
    ((Hv_contOn le_rfl hR).intervalIntegrable (μ := volume))
    ((sin3_contOn 1 R).intervalIntegrable (μ := volume))

private lemma tail_G_eq {A R : ℝ} (hA : (1 : ℝ) ≤ A) (hAR : A ≤ R) :
    (∫ x in (1 : ℝ)..R, g x) - (∫ x in (1 : ℝ)..A, g x) = ∫ x in A..R, g x := by
  have h := intervalIntegral.integral_add_adjacent_intervals
    (g_integrable le_rfl hA) (g_integrable hA hAR)
  linarith

private lemma tail_g_bound {A R : ℝ} (hA : (1 : ℝ) ≤ A) (hAR : A ≤ R) :
    |(∫ x in (1 : ℝ)..R, g x) - (∫ x in (1 : ℝ)..A, g x)| ≤ 8 / (A + 1) := by
  have hibpR := G_ibp R (le_trans hA hAR)
  have hibpA := G_ibp A hA
  have hintR : (∫ x in (1 : ℝ)..R, Hv x * Hf x) =
      (∫ x in (1 : ℝ)..A, Hv x * Hf x) + ∫ x in A..R, Hv x * Hf x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (tail_integrable le_rfl hA) (tail_integrable hA hAR)]
  have hwR : |Hw R * Hf R| ≤ 2 / (R + 1) := by
    rw [abs_mul]
    calc
      |Hw R| * |Hf R| ≤ |Hw R| * 1 := mul_le_mul_of_nonneg_left (H_abs_le R) (abs_nonneg _)
      _ = |Hw R| := mul_one _
      _ ≤ 2 / (R + 1) := Hw_abs_le (le_trans hA hAR)
  have hwA : |Hw A * Hf A| ≤ 2 / (A + 1) := by
    rw [abs_mul]
    calc
      |Hw A| * |Hf A| ≤ |Hw A| * 1 := mul_le_mul_of_nonneg_left (H_abs_le A) (abs_nonneg _)
      _ = |Hw A| := mul_one _
      _ ≤ 2 / (A + 1) := Hw_abs_le hA
  have htR : |∫ x in A..R, Hv x * Hf x| ≤ 4 / (A + 1) := F_tail_bound hA hAR
  have hrle : 2 / (R + 1) ≤ 2 / (A + 1) := by
    apply div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by linarith)
    linarith
  have heq : (∫ x in (1 : ℝ)..R, g x) - (∫ x in (1 : ℝ)..A, g x) =
      (Hw R * Hf R) - (Hw A * Hf A) - ∫ x in A..R, Hv x * Hf x := by
    rw [hibpR, hibpA, hintR]
    ring
  rw [heq]
  calc
    |Hw R * Hf R - Hw A * Hf A - ∫ x in A..R, Hv x * Hf x|
        ≤ |Hw R * Hf R - Hw A * Hf A| + |∫ x in A..R, Hv x * Hf x| := abs_sub _ _
    _ ≤ (|Hw R * Hf R| + |Hw A * Hf A|) + |∫ x in A..R, Hv x * Hf x| := by
        gcongr
        exact abs_sub _ _
    _ ≤ 8 / (A + 1) := by
        have heq8 : 2 / (A + 1) + 2 / (A + 1) + 4 / (A + 1) = 8 / (A + 1) := by ring
        linarith

private lemma cauchy_map_F :
    Cauchy (Filter.map (fun R : ℝ => ∫ x in (1 : ℝ)..R, g x) Filter.atTop) := by
  rw [Metric.cauchy_iff]
  refine ⟨by infer_instance, ?_⟩
  intro ε hε
  refine ⟨(fun R : ℝ => ∫ x in (1 : ℝ)..R, g x) '' Set.Ici (max 1 (32 / ε)), ?_, ?_⟩
  · rw [Filter.mem_map]
    apply Filter.eventually_atTop.2
    exact ⟨max 1 (32 / ε), fun R hR => ⟨R, hR, rfl⟩⟩
  · intro u hu v hv
    obtain ⟨A, hA, rfl⟩ := hu
    obtain ⟨B, hB, rfl⟩ := hv
    have hA1 : (1 : ℝ) ≤ A := le_trans (le_max_left 1 (32 / ε)) hA
    have hB1 : (1 : ℝ) ≤ B := le_trans (le_max_left 1 (32 / ε)) hB
    have hA16 : (32 : ℝ) / ε ≤ A := le_trans (le_max_right 1 (32 / ε)) hA
    have hB16 : (32 : ℝ) / ε ≤ B := le_trans (le_max_right 1 (32 / ε)) hB
    have hεA : (16 : ℝ) / A < ε := by
      rw [div_lt_iff₀ (by linarith : (0 : ℝ) < A)]
      have hmul : (32 : ℝ) ≤ A * ε := (div_le_iff₀ hε).mp hA16
      nlinarith
    have hεB : (16 : ℝ) / B < ε := by
      rw [div_lt_iff₀ (by linarith : (0 : ℝ) < B)]
      have hmul : (32 : ℝ) ≤ B * ε := (div_le_iff₀ hε).mp hB16
      nlinarith
    have hdivA : 8 / (A + 1) ≤ 16 / A := by
      rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < A + 1) (by linarith : (0 : ℝ) < A)]
      nlinarith
    have hdivB : 8 / (B + 1) ≤ 16 / B := by
      rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < B + 1) (by linarith : (0 : ℝ) < B)]
      nlinarith
    rw [Real.dist_eq]
    rcases le_total A B with hAB | hBA
    · have hbound := tail_g_bound hA1 hAB
      rw [abs_sub_comm]
      linarith
    · have hbound := tail_g_bound hB1 hBA
      linarith

theorem p6 : p6_stmt := by
  obtain ⟨L, hL⟩ := cauchy_map_iff_exists_tendsto.mp cauchy_map_F
  refine ⟨(∫ x in (0 : ℝ)..1, g x) + L, ?_⟩
  apply Filter.Tendsto.congr' _ (hL.const_add (∫ x in (0 : ℝ)..1, g x))
  apply Filter.eventually_atTop.2
  refine ⟨1, fun R hR => ?_⟩
  have h0int : IntervalIntegrable g volume 0 1 :=
    (g_contOn le_rfl (by norm_num : (0 : ℝ) ≤ 1)).intervalIntegrable
  have h1int : IntervalIntegrable g volume 1 R :=
    (g_contOn (by norm_num : (0 : ℝ) ≤ 1) hR).intervalIntegrable
  dsimp only
  rw [← intervalIntegral.integral_add_adjacent_intervals h0int h1int]

end

end awesome_exams.ma203a.final.y2022_fall_a.p6
