module

public import awesome_exams.ma117.final.y2022_fall.p6.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2022_fall.p6

open Filter MeasureTheory
open scoped Topology Interval

public section


private noncomputable def g62 (x : ℝ) : ℝ := x * (Real.sin (1 + x)) ^ 2

private lemma hasDerivAt_sin_one_plus (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.sin (1 + t)) (Real.cos (1 + x)) x := by
  have hlin : HasDerivAt (fun t : ℝ => 1 + t) 1 x := by
    have h := (hasDerivAt_id x).const_add 1
    simpa using h
  have h := (Real.hasDerivAt_sin (1 + x)).comp x hlin
  simpa [Function.comp_def] using h

private lemma hasDerivAt_g62 (x : ℝ) :
    HasDerivAt g62 (Real.sin (1 + x) ^ 2 +
      2 * x * Real.sin (1 + x) * Real.cos (1 + x)) x := by
  unfold g62
  have hS := hasDerivAt_sin_one_plus x
  have hS2 : HasDerivAt (fun t : ℝ => (Real.sin (1 + t)) ^ 2)
      (2 * Real.sin (1 + x) * Real.cos (1 + x)) x := by
    have hpow : HasDerivAt (fun u : ℝ => u ^ 2)
        (2 * Real.sin (1 + x)) (Real.sin (1 + x)) := by
      simpa using hasDerivAt_pow 2 (Real.sin (1 + x))
    have hcomp := hpow.comp x hS
    convert hcomp using 1
    ext t; rfl
  have h := (hasDerivAt_id x).mul hS2
  convert h using 1
  · ext t; simp
  · simp only [id]
    ring

private lemma deriv_g62_bound {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖deriv g62 x‖ ≤ 3 := by
  have hD : deriv g62 x = Real.sin (1 + x) ^ 2 +
      2 * x * Real.sin (1 + x) * Real.cos (1 + x) := (hasDerivAt_g62 x).deriv
  rw [Real.norm_eq_abs, hD]
  have hs : |Real.sin (1 + x)| ≤ 1 := Real.abs_sin_le_one _
  have hc : |Real.cos (1 + x)| ≤ 1 := Real.abs_cos_le_one _
  have hs2 : Real.sin (1 + x) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (Real.sin (1 + x)), hs]
  have hprod : |Real.sin (1 + x) * Real.cos (1 + x)| ≤ 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg (Real.sin (1 + x)), abs_nonneg (Real.cos (1 + x)), hs, hc]
  have hprod_abs : |2 * x * Real.sin (1 + x) * Real.cos (1 + x)| ≤ 2 := by
    rw [show 2 * x * Real.sin (1 + x) * Real.cos (1 + x) =
      (2 * x) * (Real.sin (1 + x) * Real.cos (1 + x)) by ring, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ 2 * x)]
    have h2x : 2 * x ≤ 2 := by linarith
    nlinarith [abs_nonneg (Real.sin (1 + x) * Real.cos (1 + x)), hprod, h2x,
      mul_nonneg (by linarith : 0 ≤ 2 * x) (abs_nonneg (Real.sin (1 + x) * Real.cos (1 + x)))]
  calc |Real.sin (1 + x) ^ 2 + 2 * x * Real.sin (1 + x) * Real.cos (1 + x)|
      ≤ |Real.sin (1 + x) ^ 2| + |2 * x * Real.sin (1 + x) * Real.cos (1 + x)| :=
        abs_add_le _ _
    _ ≤ 1 + 2 := by
        rw [abs_of_nonneg (by positivity : 0 ≤ Real.sin (1 + x) ^ 2)]
        linarith
    _ = 3 := by norm_num

private lemma g62_lipschitz {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ‖g62 y - g62 x‖ ≤ 3 * ‖y - x‖ := by
  have hdiff : ∀ z ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ g62 z :=
    fun z _ => (hasDerivAt_g62 z).differentiableAt
  have hbound : ∀ z ∈ Set.Icc (0 : ℝ) 1, ‖deriv g62 z‖ ≤ 3 :=
    fun z hz => deriv_g62_bound hz.1 hz.2
  exact (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le hdiff hbound hx hy

private noncomputable def G62 (x : ℝ) : ℝ :=
  x ^ 2 / 4 - x / 4 * Real.sin (2 + 2 * x) - (1 / 8 : ℝ) * Real.cos (2 + 2 * x)

private lemma hasDerivAt_G62 (x : ℝ) :
    HasDerivAt G62 (g62 x) x := by
  have hlin : HasDerivAt (fun t : ℝ => 2 + 2 * t) 2 x := by
    have h := ((hasDerivAt_id x).const_mul 2).const_add 2
    simpa using h
  have hS : HasDerivAt (fun t : ℝ => Real.sin (2 + 2 * t))
      (Real.cos (2 + 2 * x) * 2) x := by
    have h := (Real.hasDerivAt_sin (2 + 2 * x)).comp x hlin
    simpa [Function.comp_def] using h
  have hC : HasDerivAt (fun t : ℝ => Real.cos (2 + 2 * t))
      (-Real.sin (2 + 2 * x) * 2) x := by
    have h := (Real.hasDerivAt_cos (2 + 2 * x)).comp x hlin
    simpa [Function.comp_def] using h
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 4) (x / 2) x := by
    have h := (hasDerivAt_pow 2 x).div_const 4
    convert h using 1
    norm_num
    ring
  have h2 : HasDerivAt (fun t : ℝ => t / 4 * Real.sin (2 + 2 * t))
      (1 / 4 * Real.sin (2 + 2 * x) + x / 4 * (Real.cos (2 + 2 * x) * 2)) x := by
    have hx : HasDerivAt (fun t : ℝ => t / 4) (1 / 4) x := by
      have h := (hasDerivAt_id x).div_const 4
      simpa using h
    have h := hx.mul hS
    convert h using 1
  have h3 : HasDerivAt (fun t : ℝ => (1 / 8 : ℝ) * Real.cos (2 + 2 * t))
      ((1 / 8 : ℝ) * (-Real.sin (2 + 2 * x) * 2)) x :=
    HasDerivAt.const_mul (1 / 8 : ℝ) hC
  have hsum := (h1.sub h2).sub h3
  have hfun : G62 = fun t : ℝ => t ^ 2 / 4 - t / 4 * Real.sin (2 + 2 * t) -
      (1 / 8 : ℝ) * Real.cos (2 + 2 * t) := by
    unfold G62; rfl
  rw [hfun]
  convert hsum using 1
  unfold g62
  rw [Real.sin_sq_eq_half_sub (1 + x)]
  ring_nf

private lemma integral_g62 :
    (∫ x in (0 : ℝ)..1, g62 x) =
      1 / 4 - Real.sin 4 / 4 - Real.cos 4 / 8 + Real.cos 2 / 8 := by
  have hcont : Continuous g62 := by
    unfold g62
    fun_prop
  have hint : IntervalIntegrable (fun x : ℝ => g62 x) volume (0 : ℝ) 1 :=
    hcont.intervalIntegrable 0 1
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := G62) (f' := fun x => g62 x) (a := (0 : ℝ)) (b := 1)
    (fun x _ => hasDerivAt_G62 x) hint
  rw [hFTC]
  unfold G62
  norm_num
  ring

private lemma tan_cx_pos_eventually (c : ℝ) (hc : 0 < c) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < Real.tan (c * x) := by
  have hsmall : Set.Iio (Real.pi / (2 * c)) ∈ 𝓝[>] (0 : ℝ) := by
    have hpos : 0 < Real.pi / (2 * c) :=
      div_pos Real.pi_pos (mul_pos (by norm_num) hc)
    exact (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))) (Iio_mem_nhds hpos)
  filter_upwards [self_mem_nhdsWithin, hsmall] with x hxpos hxsmall
  have hcxp : 0 < c * x := mul_pos hc hxpos
  have hcxlt : c * x < Real.pi / 2 := by
    have hmul : c * x < c * (Real.pi / (2 * c)) :=
      mul_lt_mul_of_pos_left hxsmall hc
    have heq : c * (Real.pi / (2 * c)) = Real.pi / 2 := by
      field_simp [hc.ne']
    linarith
  exact Real.tan_pos_of_pos_of_lt_pi_div_two hcxp hcxlt

private lemma tendsto_log_tan_mul_div (c : ℝ) (hc : 0 < c) :
    Tendsto (fun x : ℝ => Real.log (Real.tan (c * x) / x)) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.log c)) := by
  have htan : Tendsto (fun t : ℝ => Real.tan t / t) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    Real.tendsto_tan_div_nhdsNE_zero.mono_left
      (nhdsWithin_mono 0 (by intro x hx; exact ne_of_gt hx))
  have hψ : Tendsto (fun x : ℝ => c * x) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc' : Continuous (fun x : ℝ => c * x) := by fun_prop
      have ht := hc'.continuousAt (x := (0 : ℝ)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      have hval : c * (0 : ℝ) = 0 := by ring
      simpa [hval] using ht
    · filter_upwards [self_mem_nhdsWithin] with x hx
      change 0 < c * x
      exact mul_pos hc hx
  have hcomp : Tendsto (fun x : ℝ => Real.tan (c * x) / (c * x)) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    htan.comp hψ
  have hmul : Tendsto (fun x : ℝ => c * (Real.tan (c * x) / (c * x)))
      (𝓝[>] (0 : ℝ)) (𝓝 (c * 1)) := hcomp.const_mul c
  have hev : (fun x : ℝ => c * (Real.tan (c * x) / (c * x))) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun x : ℝ => Real.tan (c * x) / x) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : x ≠ 0 := ne_of_gt hx
    have hcx : c * x ≠ 0 := mul_ne_zero hc.ne' hx0
    field_simp [hx0, hcx]
  have htan_div_x : Tendsto (fun x : ℝ => Real.tan (c * x) / x)
      (𝓝[>] (0 : ℝ)) (𝓝 c) := by
    have h := hmul.congr' hev
    simpa using h
  have hlog_cont : ContinuousAt Real.log c := (Real.hasDerivAt_log hc.ne').continuousAt
  have hlog := hlog_cont.tendsto.comp htan_div_x
  simpa [Function.comp_def] using hlog

theorem p6_1 : p6_1_stmt := by
  unfold p6_1_stmt
  have hA := tendsto_log_tan_mul_div 7 (by norm_num)
  have hB := tendsto_log_tan_mul_div 2 (by norm_num)
  have hpos7 : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < Real.tan (7 * x) :=
    tan_cx_pos_eventually 7 (by norm_num)
  have hpos2 : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < Real.tan (2 * x) :=
    tan_cx_pos_eventually 2 (by norm_num)
  have hxpos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  have hxlt1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < 1 := by
    have hmem : Set.Iio (1 : ℝ) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (by norm_num)
    exact (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))) hmem
  have hlogx_ne : ∀ᶠ x in 𝓝[>] (0 : ℝ), Real.log x ≠ 0 := by
    filter_upwards [hxpos, hxlt1] with x hx0 hx1
    have hlt : Real.log x < 0 := Real.log_neg hx0 hx1
    linarith
  have hev7 : (fun x : ℝ => Real.log (Real.tan (7 * x))) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun x : ℝ => Real.log x + Real.log (Real.tan (7 * x) / x)) := by
    filter_upwards [hpos7, hxpos] with x htp hxp
    have hx0 : x ≠ 0 := ne_of_gt hxp
    have hquot : Real.tan (7 * x) / x ≠ 0 := div_ne_zero (ne_of_gt htp) hx0
    have hprod : Real.tan (7 * x) = x * (Real.tan (7 * x) / x) := by
      field_simp [hx0]
    calc Real.log (Real.tan (7 * x))
        = Real.log (x * (Real.tan (7 * x) / x)) := congrArg Real.log hprod
      _ = Real.log x + Real.log (Real.tan (7 * x) / x) := Real.log_mul hx0 hquot
  have hev2 : (fun x : ℝ => Real.log (Real.tan (2 * x))) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun x : ℝ => Real.log x + Real.log (Real.tan (2 * x) / x)) := by
    filter_upwards [hpos2, hxpos] with x htp hxp
    have hx0 : x ≠ 0 := ne_of_gt hxp
    have hquot : Real.tan (2 * x) / x ≠ 0 := div_ne_zero (ne_of_gt htp) hx0
    have hprod : Real.tan (2 * x) = x * (Real.tan (2 * x) / x) := by
      field_simp [hx0]
    calc Real.log (Real.tan (2 * x))
        = Real.log (x * (Real.tan (2 * x) / x)) := congrArg Real.log hprod
      _ = Real.log x + Real.log (Real.tan (2 * x) / x) := Real.log_mul hx0 hquot
  have hlogx_atBot : Tendsto (fun x : ℝ => Real.log x) (𝓝[>] (0 : ℝ)) atBot :=
    Real.tendsto_log_nhdsGT_zero
  have hinvlog : Tendsto (fun x : ℝ => (Real.log x)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    hlogx_atBot.inv_tendsto_atBot
  have huA : Tendsto
      (fun x : ℝ => Real.log (Real.tan (7 * x) / x) * (Real.log x)⁻¹)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := hA.mul hinvlog
    simpa using h
  have huB : Tendsto
      (fun x : ℝ => Real.log (Real.tan (2 * x) / x) * (Real.log x)⁻¹)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := hB.mul hinvlog
    simpa using h
  have hnum : Tendsto
      (fun x : ℝ => 1 + Real.log (Real.tan (7 * x) / x) * (Real.log x)⁻¹)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add huA
    simpa using h
  have hden : Tendsto
      (fun x : ℝ => 1 + Real.log (Real.tan (2 * x) / x) * (Real.log x)⁻¹)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add huB
    simpa using h
  have hquot : Tendsto
      (fun x : ℝ => (1 + Real.log (Real.tan (7 * x) / x) * (Real.log x)⁻¹) /
        (1 + Real.log (Real.tan (2 * x) / x) * (Real.log x)⁻¹))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h := hnum.div hden one_ne_zero
    convert h using 1
    norm_num
  have hev_ratio : ratio6_1 =ᶠ[𝓝[>] (0 : ℝ)]
      (fun x : ℝ => (1 + Real.log (Real.tan (7 * x) / x) * (Real.log x)⁻¹) /
        (1 + Real.log (Real.tan (2 * x) / x) * (Real.log x)⁻¹)) := by
    filter_upwards [hev7, hev2, hlogx_ne] with x h7 h2 hlogne
    unfold ratio6_1
    rw [h7, h2]
    field_simp [hlogne]
  exact hquot.congr' hev_ratio.symm

private lemma sum_Icc_one_eq_sum_range_succ (n : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ Finset.Icc 1 n, f k) = ∑ j ∈ Finset.range n, f (j + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with h | hm
    · subst h
      simp
    · have hm1 : 1 ≤ m + 1 := Nat.le_succ_of_le hm
      rw [Finset.sum_Icc_succ_top hm1, ih]
      exact (Finset.sum_range_succ (fun j => f (j + 1)) m).symm

private lemma sum6_2_eq_range_succ (n : ℕ) (hn : 0 < n) :
    sum6_2 n = ∑ j ∈ Finset.range n, (1 / (n : ℝ)) * g62 (((j : ℝ) + 1) / (n : ℝ)) := by
  unfold sum6_2
  rw [sum_Icc_one_eq_sum_range_succ n (fun k : ℕ =>
    (k : ℝ) / (n : ℝ) ^ 2 * (Real.sin (1 + (k : ℝ) / (n : ℝ))) ^ 2)]
  apply Finset.sum_congr rfl
  intro j hj
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  unfold g62
  push_cast
  field_simp [hnR]

private lemma term_bound_g62 (n k : ℕ) (hn : 0 < n) (hk : k < n) :
    ‖(1 / (n : ℝ)) * g62 (((k : ℝ) + 1) / (n : ℝ)) -
      ∫ x in ((k : ℝ) / (n : ℝ))..(((k : ℝ) + 1) / (n : ℝ)), g62 x‖
      ≤ 3 / (n : ℝ) ^ 2 := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnne : (n : ℝ) ≠ 0 := hnR.ne'
  let a : ℝ := (k : ℝ) / (n : ℝ)
  let b : ℝ := ((k : ℝ) + 1) / (n : ℝ)
  have hba : b - a = 1 / (n : ℝ) := by
    dsimp [a, b]
    field_simp [hnne]
    ring
  have hab : a ≤ b := by
    have hpos : 0 < 1 / (n : ℝ) := one_div_pos.mpr hnR
    linarith
  have hcont : Continuous g62 := by
    unfold g62
    fun_prop
  have hint : IntervalIntegrable (fun x : ℝ => g62 x) MeasureTheory.volume a b :=
    hcont.intervalIntegrable a b
  have hterm : (1 / (n : ℝ)) * g62 b - ∫ x in a..b, g62 x =
      ∫ x in a..b, (g62 b - g62 x) := by
    have hconst_int : (∫ x in a..b, g62 b) = (1 / (n : ℝ)) * g62 b := by
      rw [intervalIntegral.integral_const, hba, smul_eq_mul]
    have hcint : IntervalIntegrable (fun _ : ℝ => g62 b) MeasureTheory.volume a b :=
      continuous_const.intervalIntegrable a b
    have hsub := intervalIntegral.integral_sub hcint hint
    rw [hconst_int] at hsub
    exact hsub.symm
  rw [show (((k : ℝ) + 1) / (n : ℝ)) = b from rfl, show ((k : ℝ) / (n : ℝ)) = a from rfl]
  rw [hterm]
  have hpoint : ∀ x ∈ Set.uIoc a b, ‖g62 b - g62 x‖ ≤ 3 / (n : ℝ) := by
    intro x hx
    rw [Set.uIoc_of_le hab] at hx
    have hx0 : a < x := hx.1
    have hxb : x ≤ b := hx.2
    have ha0 : 0 ≤ a := by
      dsimp [a]
      positivity
    have hb1 : b ≤ 1 := by
      dsimp [b]
      rw [div_le_one hnR]
      have hk1 : (k + 1 : ℕ) ≤ n := Nat.succ_le_of_lt hk
      have hk1R : (k : ℝ) + 1 ≤ (n : ℝ) := by
        have := (Nat.cast_le (α := ℝ)).mpr hk1
        push_cast at this
        exact this
      exact hk1R
    have hb0 : 0 ≤ b := by linarith
    have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hbIcc : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb0, hb1⟩
    have hlip := g62_lipschitz hbIcc hxIcc
    rw [norm_sub_rev]
    have hxb_le : b - x ≤ 1 / (n : ℝ) := by linarith
    have hnorm : ‖x - b‖ = b - x := by
      rw [Real.norm_eq_abs, show x - b = -(b - x) by ring, abs_neg,
        abs_of_nonneg (by linarith)]
    rw [hnorm] at hlip
    calc ‖g62 x - g62 b‖ ≤ 3 * (b - x) := hlip
      _ ≤ 3 / (n : ℝ) := by
        have : 3 * (b - x) ≤ 3 * (1 / (n : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hxb_le (by norm_num)
        have h3eq : 3 * (1 / (n : ℝ)) = 3 / (n : ℝ) := by ring
        linarith
  have hbound_int := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun x : ℝ => g62 b - g62 x) (a := a) (b := b) (C := 3 / (n : ℝ)) hpoint
  have hba_abs : |b - a| = 1 / (n : ℝ) := by
    rw [hba, abs_of_pos (one_div_pos.mpr hnR)]
  rw [hba_abs] at hbound_int
  refine hbound_int.trans ?_
  field_simp [hnne]
  norm_num

theorem p6_2 : p6_2_stmt := by
  unfold p6_2_stmt
  let I : ℝ := ∫ x in (0 : ℝ)..1, g62 x
  have hsum_bound : ∀ᶠ n : ℕ in atTop, ‖sum6_2 n - I‖ ≤ 3 / (n : ℝ) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hnne : (n : ℝ) ≠ 0 := hnR.ne'
    have hcont : Continuous g62 := by
      unfold g62
      fun_prop
    let a : ℕ → ℝ := fun k => (k : ℝ) / (n : ℝ)
    have hsum_int : (∑ k ∈ Finset.range n, ∫ x in a k..a (k + 1), g62 x) =
        ∫ x in (0 : ℝ)..1, g62 x := by
      have h := intervalIntegral.sum_integral_adjacent_intervals
        (f := fun x : ℝ => g62 x) (μ := MeasureTheory.volume) (a := a) (n := n)
        (fun k _ => hcont.intervalIntegrable (a k) (a (k + 1)))
      have ha0 : a 0 = 0 := by dsimp [a]; norm_num
      have han : a n = 1 := by
        dsimp [a]
        field_simp [hnne]
      rw [ha0, han] at h
      simpa using h
    have hdiff : sum6_2 n - I =
        ∑ k ∈ Finset.range n,
          ((1 / (n : ℝ)) * g62 (((k : ℝ) + 1) / (n : ℝ)) -
            ∫ x in a k..a (k + 1), g62 x) := by
      dsimp only [I]
      rw [sum6_2_eq_range_succ n hn, ← hsum_int]
      exact (Finset.sum_sub_distrib (s := Finset.range n)
        (f := fun k => (1 / (n : ℝ)) * g62 (((k : ℝ) + 1) / (n : ℝ)))
        (g := fun k => ∫ x in a k..a (k + 1), g62 x)).symm
    rw [hdiff]
    calc ‖∑ k ∈ Finset.range n,
          ((1 / (n : ℝ)) * g62 (((k : ℝ) + 1) / (n : ℝ)) -
            ∫ x in a k..a (k + 1), g62 x)‖
        ≤ ∑ k ∈ Finset.range n,
          ‖(1 / (n : ℝ)) * g62 (((k : ℝ) + 1) / (n : ℝ)) -
            ∫ x in a k..a (k + 1), g62 x‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range n, 3 / (n : ℝ) ^ 2 := by
          apply Finset.sum_le_sum
          intro k hk
          have hklt : k < n := Finset.mem_range.mp hk
          have hak : a k = (k : ℝ) / (n : ℝ) := rfl
          have hak1 : a (k + 1) = ((k : ℝ) + 1) / (n : ℝ) := by
            dsimp [a]
            push_cast
            ring
          rw [hak, hak1]
          exact term_bound_g62 n k hn hklt
      _ = (n : ℝ) * (3 / (n : ℝ) ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = 3 / (n : ℝ) := by
          field_simp [hnne]
  have hnorm0 : Tendsto (fun n : ℕ => ‖sum6_2 n - I‖) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) hsum_bound ?_
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) 3)
  have hdiff0 : Tendsto (fun n : ℕ => sum6_2 n - I) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0
  have hsumI : Tendsto sum6_2 atTop (𝓝 I) := by
    have h := hdiff0.add (tendsto_const_nhds (x := I))
    simpa using h
  have hIval : I = 1 / 4 - Real.sin 4 / 4 - Real.cos 4 / 8 + Real.cos 2 / 8 := by
    dsimp only [I]
    exact integral_g62
  simpa [hIval] using hsumI


theorem p6 : p6_stmt := ⟨p6_1, p6_2⟩

end

end awesome_exams.ma117.final.y2022_fall.p6
