module

public import awesome_exams.ma117.final.y2021_fall.p2_5.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

open Filter MeasureTheory
open scoped Topology

namespace awesome_exams.ma117.final.y2021_fall.p2_5

public section

private noncomputable def g25 (x : ℝ) : ℝ := Real.sqrt (1 + Real.cos (Real.pi * x))

private lemma g25_antitone : AntitoneOn g25 (Set.Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have hxpi : Real.pi * x ∈ Set.Icc (0 : ℝ) Real.pi := by
    constructor <;> nlinarith [Real.pi_pos, hx.1, hx.2]
  have hypi : Real.pi * y ∈ Set.Icc (0 : ℝ) Real.pi := by
    constructor <;> nlinarith [Real.pi_pos, hy.1, hy.2]
  have hcos : Real.cos (Real.pi * y) ≤ Real.cos (Real.pi * x) :=
    Real.antitoneOn_cos hxpi hypi (by nlinarith [Real.pi_pos, hxy])
  unfold g25
  exact Real.sqrt_le_sqrt (by linarith)

private lemma g25_eq_cos (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    g25 x = Real.sqrt 2 * Real.cos (Real.pi * x / 2) := by
  have hcosnonneg : 0 ≤ Real.cos (Real.pi * x / 2) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by nlinarith [Real.pi_pos, hx.1])
      (by nlinarith [Real.pi_pos, hx.2])
  have hsq : 1 + Real.cos (Real.pi * x) = 2 * Real.cos (Real.pi * x / 2) ^ 2 := by
    have h := Real.cos_two_mul (Real.pi * x / 2)
    rw [show 2 * (Real.pi * x / 2) = Real.pi * x by ring] at h
    linarith [h]
  unfold g25
  rw [hsq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hcosnonneg]

private lemma integral_g25 : (∫ x in (0 : ℝ)..1, g25 x) = 2 * Real.sqrt 2 / Real.pi := by
  have hEq : Set.EqOn g25 (fun x : ℝ => Real.sqrt 2 * Real.cos (Real.pi * x / 2))
      (Set.uIcc (0 : ℝ) 1) := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    exact g25_eq_cos x hx
  rw [intervalIntegral.integral_congr (f := g25)
    (g := fun x : ℝ => Real.sqrt 2 * Real.cos (Real.pi * x / 2))
    (by intro x hx; exact hEq hx)]
  let F : ℝ → ℝ := fun x => (2 * Real.sqrt 2 / Real.pi) * Real.sin (Real.pi * x / 2)
  have hcontH : Continuous (fun x : ℝ => Real.sqrt 2 * Real.cos (Real.pi * x / 2)) := by fun_prop
  have hint : IntervalIntegrable (fun x : ℝ => Real.sqrt 2 * Real.cos (Real.pi * x / 2))
      volume (0 : ℝ) 1 := hcontH.intervalIntegrable 0 1
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (Real.sqrt 2 * Real.cos (Real.pi * x / 2)) x := by
    intro x _
    have hinner : HasDerivAt (fun z : ℝ => Real.pi * z / 2) (Real.pi / 2) x := by
      have h1 : HasDerivAt (fun z : ℝ => (Real.pi / 2) * z) (Real.pi / 2) x :=
        hasDerivAt_const_mul (Real.pi / 2)
      convert h1 using 1
      funext z
      ring
    have hsin : HasDerivAt (fun z : ℝ => Real.sin (Real.pi * z / 2))
        (Real.cos (Real.pi * x / 2) * (Real.pi / 2)) x := hinner.sin
    have hconst := hsin.const_mul (2 * Real.sqrt 2 / Real.pi)
    convert hconst using 1
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F, Real.sin_pi_div_two, Real.sin_zero]

private lemma sum_shift_g25 (n : ℕ) :
    (∑ i ∈ Finset.range n, g25 (((i : ℝ) + 1) / (n : ℝ))) =
      (∑ k ∈ Finset.Icc 1 n, g25 ((k : ℝ) / (n : ℝ))) := by
  have h := Finset.sum_Ico_eq_sum_range (fun k : ℕ => g25 ((k : ℝ) / (n : ℝ))) 1 (n + 1)
  rw [Finset.Ico_add_one_right_eq_Icc] at h
  have hsub : n + 1 - 1 = n := by omega
  rw [hsub] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  push_cast
  ring

private lemma sum2_5_eq_sum (n : ℕ) :
    sum2_5 n = (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, g25 ((k : ℝ) / (n : ℝ)) := by
  unfold sum2_5
  apply congrArg (fun t : ℝ => (1 / (n : ℝ)) * t)
  apply Finset.sum_congr rfl
  intro k _
  unfold g25
  have harg : (k : ℝ) * Real.pi / (n : ℝ) = Real.pi * ((k : ℝ) / (n : ℝ)) := by ring
  rw [harg]

theorem p2_5 : p2_5_stmt := by
  unfold p2_5_stmt
  have hI : (∫ x in (0 : ℝ)..1, g25 x) = 2 * Real.sqrt 2 / Real.pi := integral_g25
  have hmain : Tendsto sum2_5 atTop (𝓝 (∫ x in (0 : ℝ)..1, g25 x)) := by
    have hIconst : Tendsto (fun _ : ℕ => (∫ x in (0 : ℝ)..1, g25 x)) atTop
        (𝓝 (∫ x in (0 : ℝ)..1, g25 x)) := tendsto_const_nhds
    have hClim : Tendsto (fun n : ℕ => (g25 0 - g25 1) / (n : ℝ)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_const_div_atTop_nhds_zero_nat (g25 0 - g25 1)
    have hlower_lim : Tendsto (fun n : ℕ => (∫ x in (0 : ℝ)..1, g25 x) -
        (g25 0 - g25 1) / (n : ℝ)) atTop (𝓝 (∫ x in (0 : ℝ)..1, g25 x)) := by
      have h := (tendsto_const_nhds (x := (∫ x in (0 : ℝ)..1, g25 x))).sub hClim
      simpa using h
    have hle_low : ∀ᶠ n : ℕ in atTop, (∫ x in (0 : ℝ)..1, g25 x) -
        (g25 0 - g25 1) / (n : ℝ) ≤ sum2_5 n := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hnpos_nat : 0 < n := lt_of_lt_of_le Nat.zero_lt_one hn
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos_nat
      have hnne : (n : ℝ) ≠ 0 := hnpos.ne'
      let F : ℝ → ℝ := fun x => g25 (x / (n : ℝ))
      have hantiF : AntitoneOn F (Set.Icc (0 : ℝ) (n : ℝ)) := by
        intro x hx y hy hxy
        unfold F
        apply g25_antitone
        · exact ⟨div_nonneg hx.1 hnpos.le, (div_le_one hnpos).mpr hx.2⟩
        · exact ⟨div_nonneg hy.1 hnpos.le, (div_le_one hnpos).mpr hy.2⟩
        · exact div_le_div_of_nonneg_right hxy hnpos.le
      have hantiF' : AntitoneOn F (Set.Icc (0 : ℝ) (0 + (n : ℝ))) := by
        simpa using hantiF
      have hscale : (∫ x in (0 : ℝ)..(n : ℝ), F x) = (n : ℝ) * (∫ x in (0 : ℝ)..1, g25 x) := by
        unfold F
        rw [intervalIntegral.integral_comp_div (f := g25) (a := (0 : ℝ)) (b := (n : ℝ))
          (c := (n : ℝ)) hnne]
        simp [hnne, smul_eq_mul]
      have hlowint := AntitoneOn.integral_le_sum (f := F) (x₀ := (0 : ℝ)) (a := n) hantiF'
      have hlower' : (n : ℝ) * (∫ x in (0 : ℝ)..1, g25 x) ≤
          ∑ i ∈ Finset.range n, g25 ((i : ℝ) / (n : ℝ)) := by
        simpa [hscale, F] using hlowint
      let hseq : ℕ → ℝ := fun k => g25 ((k : ℝ) / (n : ℝ))
      have hA := Finset.sum_range_succ hseq n
      have hB := Finset.sum_range_succ' hseq n
      have hrel : (∑ i ∈ Finset.range n, g25 ((i : ℝ) / (n : ℝ))) =
          (∑ i ∈ Finset.range n, g25 (((i : ℝ) + 1) / (n : ℝ))) + g25 0 - g25 1 := by
        have hn1 : hseq n = g25 1 := by
          unfold hseq
          have hnn : (n : ℝ) / (n : ℝ) = 1 := div_self hnne
          rw [hnn]
        have hAn : (∑ k ∈ Finset.range (n + 1), hseq k) =
            (∑ k ∈ Finset.range n, hseq k) + g25 1 := by
          rw [hA, hn1]
        have hshift : (∑ k ∈ Finset.range n, hseq (k + 1)) =
            ∑ k ∈ Finset.range n, g25 (((k : ℝ) + 1) / (n : ℝ)) := by
          apply Finset.sum_congr rfl
          intro k _
          unfold hseq
          congr 1
          push_cast
          ring
        have h0 : hseq 0 = g25 0 := by
          unfold hseq
          simp
        have hBn : (∑ k ∈ Finset.range (n + 1), hseq k) =
            (∑ k ∈ Finset.range n, g25 (((k : ℝ) + 1) / (n : ℝ))) + g25 0 := by
          rw [hB, hshift, h0]
        have heq := hAn.symm.trans hBn
        linarith
      have hsum_eq : sum2_5 n =
          (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, g25 (((i : ℝ) + 1) / (n : ℝ)) := by
        rw [sum2_5_eq_sum n, sum_shift_g25 n]
      have hR_lower : (n : ℝ) * (∫ x in (0 : ℝ)..1, g25 x) - (g25 0 - g25 1) ≤
          ∑ i ∈ Finset.range n, g25 (((i : ℝ) + 1) / (n : ℝ)) := by
        linarith
      rw [hsum_eq]
      have h1 : (∫ x in (0 : ℝ)..1, g25 x) - (g25 0 - g25 1) / (n : ℝ) =
          ((n : ℝ) * (∫ x in (0 : ℝ)..1, g25 x) - (g25 0 - g25 1)) / (n : ℝ) := by
        field_simp [hnne]
      rw [h1]
      have hmul : (1 / (n : ℝ)) * (∑ i ∈ Finset.range n, g25 (((i : ℝ) + 1) / (n : ℝ))) =
          (∑ i ∈ Finset.range n, g25 (((i : ℝ) + 1) / (n : ℝ))) / (n : ℝ) := by ring
      rw [hmul]
      exact div_le_div_of_nonneg_right hR_lower hnpos.le
    have hle_up : ∀ᶠ n : ℕ in atTop, sum2_5 n ≤ ∫ x in (0 : ℝ)..1, g25 x := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hnpos_nat : 0 < n := lt_of_lt_of_le Nat.zero_lt_one hn
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos_nat
      have hnne : (n : ℝ) ≠ 0 := hnpos.ne'
      let F : ℝ → ℝ := fun x => g25 (x / (n : ℝ))
      have hantiF : AntitoneOn F (Set.Icc (0 : ℝ) (n : ℝ)) := by
        intro x hx y hy hxy
        unfold F
        apply g25_antitone
        · exact ⟨div_nonneg hx.1 hnpos.le, (div_le_one hnpos).mpr hx.2⟩
        · exact ⟨div_nonneg hy.1 hnpos.le, (div_le_one hnpos).mpr hy.2⟩
        · exact div_le_div_of_nonneg_right hxy hnpos.le
      have hantiF' : AntitoneOn F (Set.Icc (0 : ℝ) (0 + (n : ℝ))) := by
        simpa using hantiF
      have hscale : (∫ x in (0 : ℝ)..(n : ℝ), F x) = (n : ℝ) * (∫ x in (0 : ℝ)..1, g25 x) := by
        unfold F
        rw [intervalIntegral.integral_comp_div (f := g25) (a := (0 : ℝ)) (b := (n : ℝ))
          (c := (n : ℝ)) hnne]
        simp [hnne, smul_eq_mul]
      have hupint := AntitoneOn.sum_le_integral (f := F) (x₀ := (0 : ℝ)) (a := n) hantiF'
      have hupper' : (∑ i ∈ Finset.range n, g25 (((i : ℝ) + 1) / (n : ℝ))) ≤
          (n : ℝ) * (∫ x in (0 : ℝ)..1, g25 x) := by
        have hsum_s : (∑ i ∈ Finset.range n, g25 (((i : ℝ) + 1) / (n : ℝ))) =
            ∑ i ∈ Finset.range n, F (0 + ((i + 1 : ℕ) : ℝ)) := by
          apply Finset.sum_congr rfl
          intro i _
          unfold F
          congr 1
          push_cast
          ring
        have hint_eq : (∫ x in (0 : ℝ)..(0 + (n : ℝ)), F x) =
            ∫ x in (0 : ℝ)..(n : ℝ), F x := by simp
        rw [hint_eq] at hupint
        rw [← hsum_s] at hupint
        rw [hscale] at hupint
        exact hupint
      have hsum_eq : sum2_5 n =
          (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, g25 (((i : ℝ) + 1) / (n : ℝ)) := by
        rw [sum2_5_eq_sum n, sum_shift_g25 n]
      rw [hsum_eq]
      have hmul := mul_le_mul_of_nonneg_left hupper' (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
      have hright : (1 / (n : ℝ)) * ((n : ℝ) * (∫ x in (0 : ℝ)..1, g25 x)) =
          ∫ x in (0 : ℝ)..1, g25 x := by
        field_simp [hnne]
      linarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim hIconst hle_low hle_up
  rw [hI] at hmain
  exact hmain


end

end awesome_exams.ma117.final.y2021_fall.p2_5
