module

public import awesome_exams.ma101a.final.y2025_fall.p1.statement

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.final.y2025_fall.p1

open Filter
open scoped Topology

public section

/-- 对 $0\le t\le1$ 的四次余弦上界：
$\cos t\le1-\frac{t^2}{2}+\frac{t^4}{24}$。 -/
private lemma cos_le_quartic (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  let h : ℝ → ℝ := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt h (Real.sin x - (x - x ^ 3 / 6)) x := by
    intro x hx
    have hpoly : HasDerivAt (fun y : ℝ => 1 - y ^ 2 / 2 + y ^ 4 / 24)
        (-x + x ^ 3 / 6) x := by
      have h2 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
        have h := (hasDerivAt_pow 2 x).div_const 2
        convert h using 1
        norm_num
      have h4 : HasDerivAt (fun y : ℝ => y ^ 4 / 24) (x ^ 3 / 6) x := by
        have h := (hasDerivAt_pow 4 x).div_const 24
        convert h using 1
        norm_num
        ring
      have h0 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 x := hasDerivAt_const x 1
      have h := (h0.sub h2).add h4
      convert h using 1
      ring
    have hcos := Real.hasDerivAt_cos x
    have h := hpoly.sub hcos
    convert h using 1
    ring
  have hcont : ContinuousOn h (Set.Icc 0 1) := by
    unfold h
    fun_prop
  have hdiff : DifferentiableOn ℝ h (interior (Set.Icc 0 1)) := by
    rw [interior_Icc]
    intro x hx
    exact (hderiv x hx).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn h (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont hdiff
    intro x hx
    rw [interior_Icc] at hx
    rw [show deriv h x = Real.sin x - (x - x ^ 3 / 6) from (hderiv x hx).deriv]
    have hs := Real.sin_ge_sub_cube (le_of_lt hx.1)
    linarith
  have h0 : h 0 = 0 := by norm_num [h]
  have hmono_t : h 0 ≤ h t :=
    hmono (by constructor <;> norm_num) ⟨ht0, ht1⟩ ht0
  have hht : 0 ≤ h t := by simpa [h0] using hmono_t
  simp only [h] at hht
  linarith

/-- 1-1 的换元后极限：$t\to0^+$ 时
$\frac{e^{\cos t}-e\cos t}{t^4}\to\frac e8$。 -/
private lemma tendsto_cos_limit :
    Tendsto
      (fun t : ℝ => (Real.exp (Real.cos t) - Real.exp 1 * Real.cos t) / t ^ 4)
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp 1 / 8)) := by
  let C : ℝ := Real.exp 1 * (1 / 36 + 1 / 48)
  have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 ≤ |(Real.exp (Real.cos t) - Real.exp 1 * Real.cos t) / t ^ 4 - Real.exp 1 / 8| ∧
      |(Real.exp (Real.cos t) - Real.exp 1 * Real.cos t) / t ^ 4 - Real.exp 1 / 8| ≤ C * t ^ 2 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    have ht2le : t ^ 2 ≤ 1 := by nlinarith [ht0.le, ht1.le]
    have htpos2 : 0 < t ^ 2 := by positivity
    have ht4pos : 0 < t ^ 4 := by positivity
    let u : ℝ := Real.cos t - 1
    have hcos_low : 1 - t ^ 2 / 2 ≤ Real.cos t := Real.one_sub_sq_div_two_le_cos
    have hcos_hi : Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 :=
      cos_le_quartic t ht0.le ht1.le
    have hu_low : -t ^ 2 / 2 ≤ u := by simp only [u]; linarith
    have hu_hi : u ≤ -t ^ 2 / 2 + t ^ 4 / 24 := by simp only [u]; linarith
    have hu_le_zero : u ≤ 0 := by
      have hcos1 : Real.cos t ≤ 1 := Real.cos_le_one t
      simp only [u]
      linarith
    have habs_u : |u| ≤ t ^ 2 / 2 := by
      rw [abs_le]
      constructor
      · linarith
      · have : 0 ≤ t ^ 2 / 2 := by positivity
        linarith
    have habs_u_one : |u| ≤ 1 := by
      have : t ^ 2 / 2 ≤ 1 := by linarith
      linarith
    -- 指数函数三阶 Taylor 余项估计
    have hexp_rem :
        |Real.exp u - (1 + u + u ^ 2 / 2)| ≤ (2 / 9) * |u| ^ 3 := by
      have h := Real.exp_bound (x := u) habs_u_one (n := 3) (by norm_num)
      have hsum : (∑ m ∈ Finset.range 3, u ^ m / (m.factorial : ℝ)) =
          1 + u + u ^ 2 / 2 := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_zero]
        norm_num
      rw [hsum] at h
      have hcoef : ((Nat.succ 3 : ℕ) : ℝ) /
          (((Nat.factorial 3 : ℕ) : ℝ) * ((3 : ℕ) : ℝ)) = 2 / 9 := by
        norm_num [Nat.factorial]
      rw [hcoef] at h
      simpa [mul_comm] using h
    -- 拆分目标表达式
    let rem : ℝ := Real.exp u - (1 + u + u ^ 2 / 2)
    let B : ℝ := u ^ 2 / (2 * t ^ 4) - 1 / 8
    have hE_formula :
        (Real.exp (Real.cos t) - Real.exp 1 * Real.cos t) / t ^ 4 - Real.exp 1 / 8 =
          Real.exp 1 * (rem / t ^ 4 + B) := by
      have hcos_eq : Real.cos t = u + 1 := by simp only [u]; ring
      simp only [rem, B]
      rw [hcos_eq, Real.exp_add]
      field_simp [ht0.ne']
      ring
    have hA : |rem / t ^ 4| ≤ t ^ 2 / 36 := by
      rw [abs_div, abs_of_pos ht4pos]
      have hu3 : |u| ^ 3 ≤ (t ^ 2 / 2) ^ 3 :=
        pow_le_pow_left₀ (abs_nonneg u) habs_u 3
      calc
        |rem| / t ^ 4 ≤ ((2 / 9) * |u| ^ 3) / t ^ 4 := by
          apply div_le_div_of_nonneg_right _ (le_of_lt ht4pos)
          simpa only [rem] using hexp_rem
        _ ≤ ((2 / 9) * (t ^ 2 / 2) ^ 3) / t ^ 4 := by
          apply div_le_div_of_nonneg_right _ (le_of_lt ht4pos)
          exact mul_le_mul_of_nonneg_left hu3 (by norm_num)
        _ = t ^ 2 / 36 := by
          field_simp [ht0.ne']
          ring
    have hB : |B| ≤ t ^ 2 / 48 := by
      let a : ℝ := u / t ^ 2 + 1 / 2
      have hat2 : a * t ^ 2 = u + t ^ 2 / 2 := by
        simp only [a]
        field_simp [ht0.ne']
      have ha0 : 0 ≤ a := by
        have h : 0 ≤ a * t ^ 2 := by rw [hat2]; linarith
        exact (mul_nonneg_iff_of_pos_right htpos2).mp h
      have hat_upper : a * t ^ 2 ≤ (t ^ 2 / 24) * t ^ 2 := by
        rw [hat2]
        calc
          u + t ^ 2 / 2 ≤ t ^ 4 / 24 := by linarith
          _ = (t ^ 2 / 24) * t ^ 2 := by ring
      have ha_upper : a ≤ t ^ 2 / 24 := by
        have h' : t ^ 2 * a ≤ t ^ 2 * (t ^ 2 / 24) := by
          rw [mul_comm (t ^ 2) a, mul_comm (t ^ 2) (t ^ 2 / 24)]
          exact hat_upper
        exact (mul_le_mul_iff_right₀ htpos2).mp h'
      have ha1 : a ≤ 1 := by
        have : t ^ 2 / 24 ≤ 1 := by nlinarith
        linarith
      have hB_eq : B = a * (a - 1) / 2 := by
        simp only [B, a]
        field_simp [ht0.ne']
        ring
      rw [hB_eq]
      have hprod_nonpos : a * (a - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ha0 (by linarith)
      have hB_nonpos : a * (a - 1) / 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hprod_nonpos (by norm_num)
      rw [abs_of_nonpos hB_nonpos]
      have hrew : -(a * (a - 1) / 2) = a * (1 - a) / 2 := by ring
      rw [hrew]
      have hle1 : a * (1 - a) / 2 ≤ a / 2 := by
        have h1a : 1 - a ≤ 1 := by linarith
        have hmul : a * (1 - a) ≤ a * 1 := mul_le_mul_of_nonneg_left h1a ha0
        linarith
      have hle2 : a / 2 ≤ t ^ 2 / 48 := by
        have := div_le_div_of_nonneg_right ha_upper (by norm_num : (0 : ℝ) ≤ 2)
        calc
          a / 2 ≤ (t ^ 2 / 24) / 2 := this
          _ = t ^ 2 / 48 := by ring
      exact le_trans hle1 hle2
    have hsum_abs :
        |rem / t ^ 4 + B| ≤ t ^ 2 / 36 + t ^ 2 / 48 := by
      calc
        |rem / t ^ 4 + B| ≤ |rem / t ^ 4| + |B| := abs_add_le _ _
        _ ≤ t ^ 2 / 36 + t ^ 2 / 48 := add_le_add hA hB
    constructor
    · exact abs_nonneg _
    · rw [hE_formula, abs_mul, abs_of_pos (Real.exp_pos 1)]
      have h := mul_le_mul_of_nonneg_left hsum_abs (Real.exp_pos 1).le
      calc
        Real.exp 1 * |rem / t ^ 4 + B| ≤ Real.exp 1 * (t ^ 2 / 36 + t ^ 2 / 48) := h
        _ = C * t ^ 2 := by simp only [C]; ring
  have hlim_bound : Tendsto (fun t : ℝ => C * t ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have ht2 : Tendsto (fun t : ℝ => t ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hcont : Continuous (fun t : ℝ => t ^ 2) := by fun_prop
      have h := (hcont.tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using h
    have h := (tendsto_const_nhds (x := C)).mul ht2
    simpa using h
  have habs_lim :
      Tendsto
        (fun t : ℝ => |(Real.exp (Real.cos t) - Real.exp 1 * Real.cos t) / t ^ 4 -
          Real.exp 1 / 8|)
        (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
      (hbound.mono fun _ hx => hx.2) hlim_bound
  have hdiff_lim :
      Tendsto
        (fun t : ℝ => (Real.exp (Real.cos t) - Real.exp 1 * Real.cos t) / t ^ 4 -
          Real.exp 1 / 8)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [Real.norm_eq_abs] using habs_lim
  have h := hdiff_lim.add (tendsto_const_nhds (x := Real.exp 1 / 8))
  simpa [sub_eq_add_neg, add_assoc] using h

/-- 1-1：$\lim_{x\to1^-}\frac{e^x - ex}{(\arccos x)^4}=\frac e8$。 -/
theorem p1_1 : p1_1_stmt := by
  have harccos : Tendsto Real.arccos (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h := (Real.continuous_arccos.continuousAt (x := (1 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
      simpa [Real.arccos_one] using h
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact Real.arccos_pos.mpr (by simpa using hx)
  have hcomp := tendsto_cos_limit.comp harccos
  have heq :
      (fun t : ℝ => (Real.exp (Real.cos t) - Real.exp 1 * Real.cos t) / t ^ 4) ∘
          Real.arccos =ᶠ[𝓝[<] (1 : ℝ)]
        (fun x : ℝ => (Real.exp x - Real.exp 1 * x) / (Real.arccos x) ^ 4) := by
    filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 1 by norm_num)] with x hx
    simp only [Function.comp_apply]
    rw [Real.cos_arccos (le_of_lt hx.1) (le_of_lt hx.2)]
  exact hcomp.congr' heq

/-- 1-2：用原函数 $-\cos^3 x/3+\cos^5 x/5$ 与微积分基本定理。 -/
theorem p1_2 : p1_2_stmt := by
  let F : ℝ → ℝ := fun t => -(Real.cos t ^ 3 / 3) + Real.cos t ^ 5 / 5
  have hF : ∀ x : ℝ, HasDerivAt F (Real.sin x ^ 3 * Real.cos x ^ 2) x := by
    intro x
    have hcos : HasDerivAt Real.cos (-Real.sin x) x := Real.hasDerivAt_cos x
    have h3 := hcos.pow 3
    have h5 := hcos.pow 5
    have hder3 : HasDerivAt (fun t : ℝ => Real.cos t ^ 3 / 3)
        ((3 : ℝ) * Real.cos x ^ (3 - 1) * (-Real.sin x) / 3) x := h3.div_const 3
    have hder5 : HasDerivAt (fun t : ℝ => Real.cos t ^ 5 / 5)
        ((5 : ℝ) * Real.cos x ^ (5 - 1) * (-Real.sin x) / 5) x := h5.div_const 5
    have h := (hder3.neg).add hder5
    have htrig : 1 - Real.cos x ^ 2 = Real.sin x ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq x]
    have hder_eq :
        -((3 : ℝ) * Real.cos x ^ (3 - 1) * (-Real.sin x) / 3) +
            (5 : ℝ) * Real.cos x ^ (5 - 1) * (-Real.sin x) / 5 =
          Real.sin x ^ 3 * Real.cos x ^ 2 := by
      rw [show (3 : ℕ) - 1 = 2 by norm_num, show (5 : ℕ) - 1 = 4 by norm_num]
      calc
        -(3 * Real.cos x ^ 2 * (-Real.sin x) / 3) +
            5 * Real.cos x ^ 4 * (-Real.sin x) / 5
            = (1 - Real.cos x ^ 2) * (Real.cos x ^ 2 * Real.sin x) := by ring
        _ = Real.sin x ^ 2 * (Real.cos x ^ 2 * Real.sin x) := by rw [htrig]
        _ = Real.sin x ^ 3 * Real.cos x ^ 2 := by ring
    have hh := h.congr_deriv hder_eq
    have hfun : (-(fun t : ℝ => Real.cos t ^ 3 / 3) +
        fun t : ℝ => Real.cos t ^ 5 / 5) = F := by
      ext t
      simp only [F, Pi.add_apply, Pi.neg_apply]
    rw [hfun] at hh
    exact hh
  have hderiv : deriv F = fun x : ℝ => Real.sin x ^ 3 * Real.cos x ^ 2 := by
    funext x
    exact (hF x).deriv
  have hdiff : ∀ x ∈ Set.uIcc (0 : ℝ) (Real.pi / 2), DifferentiableAt ℝ F x := by
    intro x _
    exact (hF x).differentiableAt
  have hcont : ContinuousOn (fun x : ℝ => Real.sin x ^ 3 * Real.cos x ^ 2)
      (Set.uIcc (0 : ℝ) (Real.pi / 2)) := by
    fun_prop
  have hint := intervalIntegral.integral_deriv_eq_sub' (a := (0 : ℝ))
    (b := Real.pi / 2) F hderiv hdiff hcont
  change (∫ x in (0 : ℝ)..(Real.pi / 2), Real.sin x ^ 3 * Real.cos x ^ 2) = 2 / 15
  rw [hint]
  simp [F]
  norm_num

/-- 1-3：$x>0$ 时 $x^3\ln x/3-x^3/9$ 的导数为 $x^2\ln x$。 -/
theorem p1_3 : p1_3_stmt := by
  intro x hx
  have hxne : x ≠ 0 := hx.ne'
  have h1 : HasDerivAt (fun t : ℝ => t ^ 3 / 3) (x ^ 2) x := by
    have h := (hasDerivAt_pow 3 x).div_const 3
    convert h using 1
    norm_num
  have h3 : HasDerivAt (fun t : ℝ => t ^ 3 / 9) (x ^ 2 / 3) x := by
    have h := (hasDerivAt_pow 3 x).div_const 9
    convert h using 1
    norm_num
    ring
  have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hxne
  have hmul : HasDerivAt (fun t : ℝ => (t ^ 3 / 3) * Real.log t)
      (x ^ 2 * Real.log x + x ^ 3 / 3 * x⁻¹) x := h1.mul hlog
  have h := hmul.sub h3
  convert h using 1
  field_simp [hxne]
  ring

/-- 1-4：$e^{2x}(2\sin3x-3\cos3x)/13$ 的导数为 $e^{2x}\sin3x$。 -/
theorem p1_4 : p1_4_stmt := by
  intro x
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (2 * t)) (2 * Real.exp (2 * x)) x := by
    have h : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
      simpa using (hasDerivAt_id x).const_mul 2
    have hcomp := (Real.hasDerivAt_exp (2 * x)).comp x h
    have hcomp' : HasDerivAt (fun t : ℝ => Real.exp (2 * t))
        (Real.exp (2 * x) * 2) x := by
      simpa only [Function.comp_def] using hcomp
    exact hcomp'.congr_deriv (by ring)
  have hsin : HasDerivAt (fun t : ℝ => Real.sin (3 * t)) (3 * Real.cos (3 * x)) x := by
    have h : HasDerivAt (fun t : ℝ => 3 * t) 3 x := by
      simpa using (hasDerivAt_id x).const_mul 3
    have hcomp := (Real.hasDerivAt_sin (3 * x)).comp x h
    have hcomp' : HasDerivAt (fun t : ℝ => Real.sin (3 * t))
        (Real.cos (3 * x) * 3) x := by
      simpa only [Function.comp_def] using hcomp
    exact hcomp'.congr_deriv (by ring)
  have hcos : HasDerivAt (fun t : ℝ => Real.cos (3 * t)) (-3 * Real.sin (3 * x)) x := by
    have h : HasDerivAt (fun t : ℝ => 3 * t) 3 x := by
      simpa using (hasDerivAt_id x).const_mul 3
    have hcomp := (Real.hasDerivAt_cos (3 * x)).comp x h
    have hcomp' : HasDerivAt (fun t : ℝ => Real.cos (3 * t))
        ((-Real.sin (3 * x)) * 3) x := by
      simpa only [Function.comp_def] using hcomp
    exact hcomp'.congr_deriv (by ring)
  have hbr : HasDerivAt (fun t : ℝ => 2 * Real.sin (3 * t) - 3 * Real.cos (3 * t))
      (2 * (3 * Real.cos (3 * x)) - 3 * (-3 * Real.sin (3 * x))) x :=
    (hsin.const_mul 2).sub (hcos.const_mul 3)
  have hprod := hexp.mul hbr
  have h := hprod.div_const 13
  convert h using 1
  ring

/-- 1-5：$x>1$ 时 $2\sqrt{x-1}-2\arctan\sqrt{x-1}$ 的导数为
$\sqrt{x-1}/x$。 -/
theorem p1_5 : p1_5_stmt := by
  intro x hx
  have hx1 : 0 < x - 1 := sub_pos.mpr hx
  have hne : x - 1 ≠ 0 := hx1.ne'
  have hsqrt_pos : 0 < Real.sqrt (x - 1) := Real.sqrt_pos.mpr hx1
  have hxpos : 0 < x := by linarith
  have hsqrt_ne : Real.sqrt (x - 1) ≠ 0 := hsqrt_pos.ne'
  have hsub : HasDerivAt (fun t : ℝ => t - 1) 1 x :=
    (hasDerivAt_id x).sub_const 1
  have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt (t - 1))
      (1 / (2 * Real.sqrt (x - 1))) x := by
    simpa using hsub.sqrt hne
  have harctan : HasDerivAt (fun t : ℝ => Real.arctan (Real.sqrt (t - 1)))
      ((1 + Real.sqrt (x - 1) ^ 2)⁻¹ * (1 / (2 * Real.sqrt (x - 1)))) x := by
    have h := (Real.hasDerivAt_arctan' (Real.sqrt (x - 1))).comp x hsqrt
    simpa only [Function.comp_def] using h
  have h := (hsqrt.const_mul 2).sub (harctan.const_mul 2)
  have hfun :
      (fun y : ℝ => 2 * Real.sqrt (y - 1)) -
          (fun y : ℝ => 2 * Real.arctan (Real.sqrt (y - 1))) =
        fun t : ℝ => 2 * Real.sqrt (t - 1) - 2 * Real.arctan (Real.sqrt (t - 1)) := by
    ext t
    simp only [Pi.sub_apply]
  rw [hfun] at h
  refine h.congr_deriv ?_
  have hsq : Real.sqrt (x - 1) ^ 2 = x - 1 := Real.sq_sqrt (le_of_lt hx1)
  rw [hsq]
  field_simp [hsqrt_ne, hxpos.ne']
  rw [hsq]
  ring

/-- 1-6：$x\ne1$ 时给定原函数的导数为 $\arctan x/(1-x)^2$。 -/
theorem p1_6 : p1_6_stmt := by
  intro x hx
  have hne : 1 - x ≠ 0 := by
    intro h
    have h' : x = 1 := by linarith [sub_eq_zero.mp h]
    exact hx h'
  have hx2 : 1 + x ^ 2 ≠ 0 := by positivity
  have harctan : HasDerivAt Real.arctan (1 + x ^ 2)⁻¹ x := Real.hasDerivAt_arctan' x
  have hlin1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x :=
    (hasDerivAt_id x).const_sub 1
  have hterm1 := harctan.div hlin1 hne
  have hloglin : HasDerivAt (fun t : ℝ => Real.log (1 - t))
      ((1 - x)⁻¹ * (-1)) x :=
    (Real.hasDerivAt_log hne).comp x hlin1
  have hlogabs : HasDerivAt (fun t : ℝ => Real.log |1 - t|)
      ((1 - x)⁻¹ * (-1)) x := by
    have hfun : (fun t : ℝ => Real.log |1 - t|) =
        fun t : ℝ => Real.log (1 - t) := by
      ext t
      exact Real.log_abs (1 - t)
    rw [hfun]
    exact hloglin
  have hterm2 := hlogabs.const_mul (1 / 2 : ℝ)
  have hquad : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * x) x := by
    have hpow := hasDerivAt_pow 2 x
    convert hpow.const_add 1 using 1
    norm_num
  have hlogq : HasDerivAt (fun t : ℝ => Real.log (1 + t ^ 2))
      ((1 + x ^ 2)⁻¹ * (2 * x)) x := by
    have h := (Real.hasDerivAt_log (x := 1 + x ^ 2) hx2).comp x hquad
    simpa only [Function.comp_def] using h
  have hterm3 := hlogq.const_mul (1 / 4 : ℝ)
  have hterm4 := harctan.const_mul (1 / 2 : ℝ)
  have h := ((hterm1.add hterm2).sub hterm3).sub hterm4
  have hfun :
      ((((Real.arctan / fun t : ℝ => 1 - t) +
          fun y : ℝ => 1 / 2 * Real.log |1 - y|) -
          fun y : ℝ => 1 / 4 * Real.log (1 + y ^ 2)) -
          fun y : ℝ => 1 / 2 * Real.arctan y) =
        fun t : ℝ => Real.arctan t / (1 - t) + 1 / 2 * Real.log |1 - t| -
          1 / 4 * Real.log (1 + t ^ 2) - 1 / 2 * Real.arctan t := by
    ext t
    simp only [Pi.sub_apply, Pi.add_apply, Pi.div_apply]
  rw [hfun] at h
  refine h.congr_deriv ?_
  field_simp [hne, hx2]
  ring

/-- 第 1 题：六个小题的结论同时成立。 -/
theorem p1 : p1_stmt := ⟨p1_1, p1_2, p1_3, p1_4, p1_5, p1_6⟩

end

end awesome_exams.ma101a.final.y2025_fall.p1
