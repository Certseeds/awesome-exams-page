module

public import awesome_exams.ma101a.final.y2023_fall.p1.statement
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.final.y2023_fall.p1

open MeasureTheory Filter Set
open scoped Topology Interval

public section

/- 1-1 -/
private noncomputable def F1 (x : ℝ) : ℝ :=
  (1 / 4) * (Real.sin x) ^ 4 - (1 / 3) * (Real.sin x) ^ 6 + (1 / 8) * (Real.sin x) ^ 8

private lemma hasDerivAt_F1 (x : ℝ) :
    HasDerivAt F1 ((Real.sin x) ^ 3 * (Real.cos x) ^ 5) x := by
  have hsin : HasDerivAt (fun y : ℝ => Real.sin y) (Real.cos x) x := Real.hasDerivAt_sin x
  have h4 := (hsin.pow 4).const_mul (1 / 4)
  have h6 := (hsin.pow 6).const_mul (1 / 3)
  have h8 := (hsin.pow 8).const_mul (1 / 8)
  have h := (h4.sub h6).add h8
  have hfun : F1 = ((fun y : ℝ => (1 / 4) * (Real.sin y) ^ 4) -
      (fun y : ℝ => (1 / 3) * (Real.sin y) ^ 6)) +
      (fun y : ℝ => (1 / 8) * (Real.sin y) ^ 8) := by
    ext y
    simp [F1]
  have hs2 : (Real.sin x) ^ 2 = 1 - (Real.cos x) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq x]
  have hfactor : 1 - 2 * (Real.sin x) ^ 2 + (Real.sin x) ^ 4 = (Real.cos x) ^ 4 := by
    rw [show (Real.sin x) ^ 4 = ((Real.sin x) ^ 2) ^ 2 by ring, hs2]
    ring
  have hval : (1 / 4) * (4 * Real.sin x ^ (4 - 1) * Real.cos x) -
      1 / 3 * (6 * Real.sin x ^ (6 - 1) * Real.cos x) +
      1 / 8 * (8 * Real.sin x ^ (8 - 1) * Real.cos x)
      = (Real.sin x) ^ 3 * (Real.cos x) ^ 5 := by
    calc
      1 / 4 * (4 * Real.sin x ^ (4 - 1) * Real.cos x) -
          1 / 3 * (6 * Real.sin x ^ (6 - 1) * Real.cos x) +
          1 / 8 * (8 * Real.sin x ^ (8 - 1) * Real.cos x)
          = Real.sin x ^ 3 * Real.cos x - 2 * (Real.sin x ^ 5 * Real.cos x) +
              Real.sin x ^ 7 * Real.cos x := by ring
      _ = (Real.sin x) ^ 3 * Real.cos x * (1 - 2 * (Real.sin x) ^ 2 + (Real.sin x) ^ 4) := by ring
      _ = (Real.sin x) ^ 3 * Real.cos x * (Real.cos x) ^ 4 := by rw [hfactor]
      _ = (Real.sin x) ^ 3 * (Real.cos x) ^ 5 := by ring
  simp only [Pi.pow_apply] at h
  rw [← hfun] at h
  norm_num at h
  rw [hval] at h
  exact h

private lemma integral_F1 :
    ∫ x in (0 : ℝ)..(Real.pi / 2), (Real.sin x) ^ 3 * (Real.cos x) ^ 5 = 1 / 24 := by
  have hcont : ContinuousOn
      (fun x : ℝ => (Real.sin x) ^ 3 * (Real.cos x) ^ 5)
      (Set.uIcc 0 (Real.pi / 2)) := by
    apply Continuous.continuousOn
    fun_prop
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt F1 ((Real.sin x) ^ 3 * (Real.cos x) ^ 5) x := fun x _ => hasDerivAt_F1 x
  calc
    ∫ x in (0 : ℝ)..(Real.pi / 2), (Real.sin x) ^ 3 * (Real.cos x) ^ 5
        = F1 (Real.pi / 2) - F1 0 :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    _ = 1 / 24 := by
      simp [F1, Real.sin_pi_div_two]
      norm_num

/- 1-2 -/
private noncomputable def F2 (x : ℝ) : ℝ :=
  -(x ^ 2) * Real.cos x + 2 * x * Real.sin x + 2 * Real.cos x

private lemma hasDerivAt_F2 (x : ℝ) :
    HasDerivAt F2 (x ^ 2 * Real.sin x) x := by
  have hx2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x)
  have hcos : HasDerivAt (fun y : ℝ => Real.cos y) (-Real.sin x) x := Real.hasDerivAt_cos x
  have hsin : HasDerivAt (fun y : ℝ => Real.sin y) (Real.cos x) x := Real.hasDerivAt_sin x
  have hneg1 : HasDerivAt (fun y : ℝ => -(y ^ 2)) (-(2 * x)) x := by
    convert hx2.neg using 1
  have hterm1 : HasDerivAt (fun y : ℝ => -(y ^ 2) * Real.cos y)
      ((-(2 * x)) * Real.cos x + -(x ^ 2) * (-Real.sin x)) x := by
    exact hneg1.mul hcos
  have hterm2 : HasDerivAt (fun y : ℝ => 2 * y * Real.sin y)
      ((2 * Real.sin x) + (2 * x) * Real.cos x) x := by
    have h1 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul 2
    have hm := h1.mul hsin
    convert hm using 1
  have hterm3 : HasDerivAt (fun y : ℝ => 2 * Real.cos y) (-(2 * Real.sin x)) x := by
    have hm := hcos.const_mul 2
    convert hm using 1; ring
  have hsum := (hterm1.add hterm2).add hterm3
  have hfun : F2 = (fun y : ℝ => -(y ^ 2) * Real.cos y) +
      (fun y : ℝ => 2 * y * Real.sin y) + (fun y : ℝ => 2 * Real.cos y) := by
    ext y
    simp [F2]
  have hval : (-(2 * x)) * Real.cos x + -(x ^ 2) * (-Real.sin x) +
      ((2 * Real.sin x) + (2 * x) * Real.cos x) + -(2 * Real.sin x) = x ^ 2 * Real.sin x := by
    ring
  rw [← hfun] at hsum
  rw [hval] at hsum
  exact hsum

private lemma integral_F2 :
    ∫ x in (0 : ℝ)..Real.pi, x ^ 2 * Real.sin x = Real.pi ^ 2 - 4 := by
  have hcont : ContinuousOn (fun x : ℝ => x ^ 2 * Real.sin x) (Set.uIcc 0 Real.pi) := by
    apply Continuous.continuousOn
    fun_prop
  calc
    ∫ x in (0 : ℝ)..Real.pi, x ^ 2 * Real.sin x
        = F2 Real.pi - F2 0 :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun x _ => hasDerivAt_F2 x) hcont.intervalIntegrable
    _ = Real.pi ^ 2 - 4 := by
      simp [F2, Real.sin_pi, Real.cos_pi, Real.sin_zero, Real.cos_zero]
      ring

/- 1-4 -/
private noncomputable def F4 (x : ℝ) : ℝ :=
  (4 / 3) * x ^ (3 / 4 : ℝ) - (4 / 3) * Real.log (x ^ (3 / 4 : ℝ) + 1)

private lemma hasDerivAt_F4 {x : ℝ} (hx : 0 < x) :
    HasDerivAt F4 (Real.sqrt x / (x ^ (3 / 4 : ℝ) + 1)) x := by
  have hpow : HasDerivAt (fun y : ℝ => y ^ (3 / 4 : ℝ))
      ((3 / 4 : ℝ) * x ^ ((3 / 4 : ℝ) - 1)) x := by
    exact Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have h1 : HasDerivAt (fun y : ℝ => (4 / 3) * y ^ (3 / 4 : ℝ))
      ((4 / 3) * ((3 / 4 : ℝ) * x ^ ((3 / 4 : ℝ) - 1))) x := hpow.const_mul (4 / 3)
  have hden_pos : 0 < x ^ (3 / 4 : ℝ) + 1 := by
    have := Real.rpow_pos_of_pos hx (3 / 4 : ℝ)
    linarith
  have hlog : HasDerivAt (fun y : ℝ => Real.log (y ^ (3 / 4 : ℝ) + 1))
      (((3 / 4 : ℝ) * x ^ ((3 / 4 : ℝ) - 1)) / (x ^ (3 / 4 : ℝ) + 1)) x := by
    have hadd : HasDerivAt (fun y : ℝ => y ^ (3 / 4 : ℝ) + 1)
        ((3 / 4 : ℝ) * x ^ ((3 / 4 : ℝ) - 1)) x := hpow.add_const 1
    exact hadd.log hden_pos.ne'
  have h2 : HasDerivAt (fun y : ℝ => (4 / 3) * Real.log (y ^ (3 / 4 : ℝ) + 1))
      ((4 / 3) * (((3 / 4 : ℝ) * x ^ ((3 / 4 : ℝ) - 1)) /
        (x ^ (3 / 4 : ℝ) + 1))) x := hlog.const_mul (4 / 3)
  have h := h1.sub h2
  have hfun : F4 = (fun y : ℝ => (4 / 3) * y ^ (3 / 4 : ℝ)) -
      (fun y : ℝ => (4 / 3) * Real.log (y ^ (3 / 4 : ℝ) + 1)) := by
    ext y; simp [F4]
  have hval : (4 / 3) * ((3 / 4 : ℝ) * x ^ ((3 / 4 : ℝ) - 1)) -
      (4 / 3) * (((3 / 4 : ℝ) * x ^ ((3 / 4 : ℝ) - 1)) / (x ^ (3 / 4 : ℝ) + 1))
      = Real.sqrt x / (x ^ (3 / 4 : ℝ) + 1) := by
    have hxne : x ≠ 0 := hx.ne'
    have hdenne : x ^ (3 / 4 : ℝ) + 1 ≠ 0 := hden_pos.ne'
    have hmul : x ^ (-1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) = x ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hx]
      congr 1
      norm_num
    have hsqrt : Real.sqrt x = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
    rw [hsqrt]
    field_simp [hdenne]
    -- goal maybe x^(...) etc
    ring_nf
    rw [hmul]
  rw [← hfun] at h
  rw [hval] at h
  exact h


private lemma integral_F4 :
    ∫ x in (0 : ℝ)..1, Real.sqrt x / (x ^ (3 / 4 : ℝ) + 1) = (4 / 3) * (1 - Real.log 2) := by
  have hA_cont : ContinuousOn (fun x : ℝ => x ^ (3 / 4 : ℝ)) (Set.Icc 0 1) :=
    (Real.continuous_rpow_const (q := (3 / 4 : ℝ)) (by norm_num)).continuousOn
  have hden_ne : ∀ x ∈ Set.Icc (0 : ℝ) 1, x ^ (3 / 4 : ℝ) + 1 ≠ 0 := by
    intro x hx
    have hnn : 0 ≤ x ^ (3 / 4 : ℝ) := Real.rpow_nonneg hx.1 _
    linarith
  have hlog_cont : ContinuousOn (fun x : ℝ => Real.log (x ^ (3 / 4 : ℝ) + 1)) (Set.Icc 0 1) :=
    (hA_cont.add continuousOn_const).log hden_ne
  have hF_cont : ContinuousOn F4 (Set.Icc 0 1) := by
    unfold F4
    exact (continuousOn_const.mul hA_cont).sub (continuousOn_const.mul hlog_cont)
  have hsqrt_cont : ContinuousOn (fun x : ℝ => Real.sqrt x) (Set.Icc 0 1) := by
    rw [show (fun x : ℝ => Real.sqrt x) = fun x : ℝ => x ^ (1 / 2 : ℝ) by
      ext x; exact Real.sqrt_eq_rpow x]
    exact (Real.continuous_rpow_const (q := (1 / 2 : ℝ)) (by norm_num)).continuousOn
  have hf_cont : ContinuousOn (fun x : ℝ => Real.sqrt x / (x ^ (3 / 4 : ℝ) + 1))
      (Set.Icc 0 1) :=
    hsqrt_cont.div (hA_cont.add continuousOn_const) hden_ne
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F4
      (Real.sqrt x / (x ^ (3 / 4 : ℝ) + 1)) x := fun x hx => hasDerivAt_F4 hx.1
  have hint := hf_cont.intervalIntegrable_of_Icc (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
  calc
    ∫ x in (0 : ℝ)..1, Real.sqrt x / (x ^ (3 / 4 : ℝ) + 1)
        = F4 1 - F4 0 :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
            hF_cont hderiv (hint)
    _ = (4 / 3) * (1 - Real.log 2) := by
      simp [F4, Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0)]
      norm_num
      ring

/- 1-5 -/
private lemma phi_tendsto :
    Tendsto (fun t : ℝ => (Real.log (1 + t) - t) / t ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 (-(1 / 2))) := by
  have hsmall : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), |t| < 1 / 2 := by
    have hbase : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), |t| < 1 / 2 := by
      have hc : Tendsto (fun t : ℝ => |t|) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        simpa [abs_zero] using continuous_abs.tendsto (0 : ℝ)
      exact hc.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    exact hbase.filter_mono nhdsWithin_le_nhds
  have hbound : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ),
      |((Real.log (1 + t) - t) / t ^ 2) + 1 / 2| ≤ 2 * |t| := by
    filter_upwards [hsmall, self_mem_nhdsWithin] with t ht ht0
    have htne : t ≠ 0 := by simpa using ht0
    have habs_neg : |-t| = |t| := abs_neg t
    have ht1 : |-t| < 1 := by rw [habs_neg]; linarith
    have hTaylor := Real.abs_log_sub_add_sum_range_le (x := -t) ht1 2
    have hTaylor' : |(Real.log (1 + t) - t) + t ^ 2 / 2| ≤ |t| ^ 3 / (1 - |t|) := by
      have hsum : (∑ i ∈ Finset.range 2, (-t) ^ (i + 1) / ((i : ℝ) + 1))
          = -t + t ^ 2 / 2 := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        norm_num
      have h1 : (1 : ℝ) - -t = 1 + t := by ring
      have h2 : |-t| ^ 3 / (1 - |-t|) = |t| ^ 3 / (1 - |t|) := by rw [habs_neg]
      rw [hsum, h1] at hTaylor
      rw [← h2]
      convert hTaylor using 2
      ring
    have hnum : ((Real.log (1 + t) - t) / t ^ 2) + 1 / 2
        = ((Real.log (1 + t) - t) + t ^ 2 / 2) / t ^ 2 := by
      field_simp [htne]
    rw [hnum]
    have ht2pos : 0 < t ^ 2 := sq_pos_of_ne_zero htne
    rw [abs_div, abs_of_nonneg (le_of_lt ht2pos)]
    calc
      |(Real.log (1 + t) - t) + t ^ 2 / 2| / t ^ 2
          ≤ (|t| ^ 3 / (1 - |t|)) / t ^ 2 := by
            gcongr
      _ = |t| / (1 - |t|) := by
            have h1t : 1 - |t| ≠ 0 := by linarith [abs_nonneg t]
            have ht2 : t ^ 2 = |t| ^ 2 := by rw [sq_abs]
            rw [ht2]
            field_simp [h1t, htne]
      _ ≤ 2 * |t| := by
            have hpos : 0 < 1 - |t| := by linarith
            rw [div_le_iff₀ hpos]
            nlinarith [abs_nonneg t, ht]
  have habs0 : Tendsto
      (fun t : ℝ => |((Real.log (1 + t) - t) / t ^ 2) + 1 / 2|)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    apply squeeze_zero'
    · exact Eventually.of_forall fun t => abs_nonneg _
    · exact hbound
    · have h : Tendsto (fun t : ℝ => 2 * |t|) (𝓝[≠] (0 : ℝ)) (𝓝 (2 * 0)) := by
        have hc : Tendsto (fun t : ℝ => |t|) (𝓝 (0 : ℝ)) (𝓝 0) := by
          simpa [abs_zero] using continuous_abs.tendsto (0 : ℝ)
        exact (hc.mono_left nhdsWithin_le_nhds).const_mul 2
      simpa using h
  have hzero : Tendsto (fun t : ℝ => ((Real.log (1 + t) - t) / t ^ 2) + 1 / 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    exact (tendsto_zero_iff_abs_tendsto_zero _).mpr habs0
  have hzero' := hzero.sub_const (1 / 2)
  have hfun : (fun t : ℝ => (((Real.log (1 + t) - t) / t ^ 2) + 1 / 2) - 1 / 2)
      = fun t : ℝ => (Real.log (1 + t) - t) / t ^ 2 := by
    ext t; ring
  rw [hfun] at hzero'
  simpa using hzero'

private lemma main_p1_5 :
    Tendsto (fun n : ℕ => (1 / 2 * (1 + Real.log 2 / (n : ℝ)) ^ n) ^ n)
      atTop (𝓝 (Real.exp (-(Real.log 2) ^ 2 / 2))) := by
  set a : ℝ := Real.log 2 with ha_def
  have ha_pos : 0 < a := by rw [ha_def]; exact Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have ha_ne : a ≠ 0 := ha_pos.ne'
  have ht0 : Tendsto (fun n : ℕ => a / (n : ℝ)) atTop (𝓝 (0 : ℝ)) := by
    have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul a
    simpa [div_eq_mul_inv] using h
  have htne : ∀ᶠ n : ℕ in atTop, a / (n : ℝ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_ne_zero ha_ne (by exact_mod_cast (show n ≠ 0 by omega))
  have ht : Tendsto (fun n : ℕ => a / (n : ℝ)) atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht0, htne⟩
  have hphi_comp : Tendsto
      (fun n : ℕ => (Real.log (1 + a / (n : ℝ)) - a / (n : ℝ)) / (a / (n : ℝ)) ^ 2)
      atTop (𝓝 (-(1 / 2))) :=
    phi_tendsto.comp ht
  have hexp1 : Tendsto
      (fun n : ℕ => a ^ 2 *
        ((Real.log (1 + a / (n : ℝ)) - a / (n : ℝ)) / (a / (n : ℝ)) ^ 2))
      atTop (𝓝 (a ^ 2 * (-(1 / 2)))) :=
    hphi_comp.const_mul (a ^ 2)
  have htarget : a ^ 2 * (-(1 / 2)) = -(a ^ 2) / 2 := by ring
  rw [htarget] at hexp1
  have heq_exp : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * Real.log (1 / 2 * (1 + a / (n : ℝ)) ^ n)
        = a ^ 2 * ((Real.log (1 + a / (n : ℝ)) - a / (n : ℝ)) / (a / (n : ℝ)) ^ 2) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hbase1 : 0 < 1 + a / (n : ℝ) := by
      have : 0 < a / (n : ℝ) := div_pos ha_pos hnpos
      linarith
    have hbase1ne : 1 + a / (n : ℝ) ≠ 0 := hbase1.ne'
    have hhalf : (1 / 2 : ℝ) ≠ 0 := by norm_num
    have hlog : Real.log (1 / 2 * (1 + a / (n : ℝ)) ^ n)
        = Real.log (1 / 2) + Real.log ((1 + a / (n : ℝ)) ^ n) := by
      rw [Real.log_mul hhalf (pow_ne_zero n hbase1ne)]
    have hloghalf : Real.log (1 / 2) = -a := by
      rw [ha_def, one_div, Real.log_inv]
    have hlogpow : Real.log ((1 + a / (n : ℝ)) ^ n)
        = (n : ℝ) * Real.log (1 + a / (n : ℝ)) := by
      rw [Real.log_pow]
    rw [hlog, hloghalf, hlogpow]
    have htne' : a / (n : ℝ) ≠ 0 := div_ne_zero ha_ne hn0
    field_simp [hn0, htne']
    ring
  have heq_exp' :
      (fun n : ℕ => a ^ 2 *
        ((Real.log (1 + a / (n : ℝ)) - a / (n : ℝ)) / (a / (n : ℝ)) ^ 2))
        =ᶠ[atTop]
      (fun n : ℕ => (n : ℝ) * Real.log (1 / 2 * (1 + a / (n : ℝ)) ^ n)) := by
    filter_upwards [heq_exp] with n hn
    exact hn.symm
  have hexp_lim : Tendsto
      (fun n : ℕ => (n : ℝ) * Real.log (1 / 2 * (1 + a / (n : ℝ)) ^ n))
      atTop (𝓝 (-(a ^ 2) / 2)) :=
    hexp1.congr' heq_exp'
  have hexp_final : Tendsto
      (fun n : ℕ => Real.exp ((n : ℝ) * Real.log (1 / 2 * (1 + a / (n : ℝ)) ^ n)))
      atTop (𝓝 (Real.exp (-(a ^ 2) / 2))) := by
    have hcont : Tendsto Real.exp (𝓝 (-(a ^ 2) / 2)) (𝓝 (Real.exp (-(a ^ 2) / 2))) :=
      (Real.continuous_exp.continuousAt).tendsto
    exact hcont.comp hexp_lim
  have hbase_pos : ∀ᶠ n : ℕ in atTop,
      0 < 1 / 2 * (1 + a / (n : ℝ)) ^ n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hbase1 : 0 < 1 + a / (n : ℝ) := by
      have : 0 < a / (n : ℝ) := div_pos ha_pos hnpos
      linarith
    positivity
  have hpow_eq : ∀ᶠ n : ℕ in atTop,
      (1 / 2 * (1 + a / (n : ℝ)) ^ n) ^ n
        = Real.exp ((n : ℝ) * Real.log (1 / 2 * (1 + a / (n : ℝ)) ^ n)) := by
    filter_upwards [hbase_pos] with n hn
    rw [Real.exp_nat_mul, Real.exp_log hn]
  have hpow_eq' :
      (fun n : ℕ => Real.exp ((n : ℝ) * Real.log (1 / 2 * (1 + a / (n : ℝ)) ^ n)))
        =ᶠ[atTop]
      (fun n : ℕ => (1 / 2 * (1 + a / (n : ℝ)) ^ n) ^ n) := by
    filter_upwards [hpow_eq] with n hn
    exact hn.symm
  have hmain_a : Tendsto
      (fun n : ℕ => (1 / 2 * (1 + a / (n : ℝ)) ^ n) ^ n)
      atTop (𝓝 (Real.exp (-(a ^ 2) / 2))) :=
    hexp_final.congr' hpow_eq'
  have htarget2 : Real.exp (-(a ^ 2) / 2) = Real.exp (-(Real.log 2) ^ 2 / 2) := by
    rw [ha_def]
  rw [htarget2] at hmain_a
  -- rewrite a back in function
  simpa [ha_def] using hmain_a

/- 1-3 -/
private noncomputable def pt (n j : ℕ) : ℝ :=
  ((n + j : ℕ) : ℝ) * Real.pi / (6 * (n : ℝ))

private lemma pt_zero {n : ℕ} (hn : 0 < n) : pt n 0 = Real.pi / 6 := by
  unfold pt
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  field_simp [hn0]
  simp

private lemma pt_self {n : ℕ} (hn : 0 < n) : pt n n = Real.pi / 3 := by
  unfold pt
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  push_cast
  field_simp [hn0]
  norm_num

private lemma pt_succ_sub (n j : ℕ) (hn : 0 < n) :
    pt n (j + 1) - pt n j = Real.pi / (6 * (n : ℝ)) := by
  unfold pt
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  push_cast
  field_simp [hn0]
  ring

private lemma pt_eq (n j : ℕ) (hn : 0 < n) :
    pt n j = Real.pi / 6 + (j : ℝ) * (Real.pi / (6 * (n : ℝ))) := by
  unfold pt
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  push_cast
  field_simp [hn0]

private lemma pt_bounds {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) :
    Real.pi / 6 ≤ pt n j ∧ pt n j ≤ Real.pi / 3 := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hjle : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj
  have h_nonneg : 0 ≤ Real.pi / (6 * (n : ℝ)) := by positivity
  have h_term_nonneg : 0 ≤ (j : ℝ) * (Real.pi / (6 * (n : ℝ))) :=
    mul_nonneg (Nat.cast_nonneg j) h_nonneg
  have hjh : (j : ℝ) * (Real.pi / (6 * (n : ℝ))) ≤
      (n : ℝ) * (Real.pi / (6 * (n : ℝ))) :=
    mul_le_mul_of_nonneg_right hjle h_nonneg
  have hnstep : (n : ℝ) * (Real.pi / (6 * (n : ℝ))) = Real.pi / 6 := by
    field_simp [hn0.ne']
  rw [pt_eq n j hn]
  have hjh' : (j : ℝ) * (Real.pi / (6 * (n : ℝ))) ≤ Real.pi / 6 := by
    rw [← hnstep]
    exact hjh
  constructor <;> linarith

private lemma tan_monotone_on_Icc :
    MonotoneOn Real.tan (Set.Icc (Real.pi / 6) (Real.pi / 3)) := by
  have hsub : Set.Icc (Real.pi / 6) (Real.pi / 3) ⊆
      Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    intro x hx
    constructor <;> linarith [Real.pi_pos, hx.1, hx.2]
  exact Real.strictMonoOn_tan.monotoneOn.mono hsub

private lemma tan_continuousOn_interval {q q' : ℝ}
    (hsub : Set.Icc q q' ⊆ Set.Icc (Real.pi / 6) (Real.pi / 3)) :
    ContinuousOn Real.tan (Set.Icc q q') := by
  have hsub2 : Set.Icc q q' ⊆ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    hsub.trans (by
      intro x hx
      constructor <;> linarith [Real.pi_pos, hx.1, hx.2])
  exact Real.continuousOn_tan.mono (fun x hx => (Real.cos_pos_of_mem_Ioo (hsub2 hx)).ne')

private lemma integral_tan_bounds {n j : ℕ} (hn : 0 < n) (hj : j < n) :
    (Real.pi / (6 * (n : ℝ))) * Real.tan (pt n j) ≤
        ∫ x in pt n j..pt n (j + 1), Real.tan x
      ∧ ∫ x in pt n j..pt n (j + 1), Real.tan x ≤
        (Real.pi / (6 * (n : ℝ))) * Real.tan (pt n (j + 1)) := by
  have hj1 : j + 1 ≤ n := by omega
  have hbj := pt_bounds (n := n) (j := j) hn hj.le
  have hbj1 := pt_bounds (n := n) (j := j + 1) hn hj1
  have hsub : Set.Icc (pt n j) (pt n (j + 1)) ⊆
      Set.Icc (Real.pi / 6) (Real.pi / 3) := by
    intro x hx
    constructor <;> linarith [hbj.1, hbj.2, hbj1.1, hbj1.2, hx.1, hx.2]
  have hdiff := pt_succ_sub n j hn
  have hh_nonneg : 0 ≤ Real.pi / (6 * (n : ℝ)) := by positivity
  have hle : pt n j ≤ pt n (j + 1) := by linarith
  have hcont : ContinuousOn Real.tan (Set.Icc (pt n j) (pt n (j + 1))) :=
    tan_continuousOn_interval hsub
  have hint : IntervalIntegrable Real.tan volume (pt n j) (pt n (j + 1)) :=
    hcont.intervalIntegrable_of_Icc hle
  have hconst_int : IntervalIntegrable (fun _ : ℝ => Real.tan (pt n j)) volume
      (pt n j) (pt n (j + 1)) := intervalIntegrable_const
  have hconst_int' : IntervalIntegrable (fun _ : ℝ => Real.tan (pt n (j + 1))) volume
      (pt n j) (pt n (j + 1)) := intervalIntegrable_const
  have hmem_j : pt n j ∈ Set.Icc (Real.pi / 6) (Real.pi / 3) := hbj
  have hmem_j1 : pt n (j + 1) ∈ Set.Icc (Real.pi / 6) (Real.pi / 3) := hbj1
  have hlower : ∫ x in pt n j..pt n (j + 1), Real.tan (pt n j) ≤
      ∫ x in pt n j..pt n (j + 1), Real.tan x := by
    apply intervalIntegral.integral_mono_on hle hconst_int hint
    intro x hx
    have hxmem : x ∈ Set.Icc (Real.pi / 6) (Real.pi / 3) := hsub hx
    exact tan_monotone_on_Icc hmem_j hxmem hx.1
  have hupper : ∫ x in pt n j..pt n (j + 1), Real.tan x ≤
      ∫ x in pt n j..pt n (j + 1), Real.tan (pt n (j + 1)) := by
    apply intervalIntegral.integral_mono_on hle hint hconst_int'
    intro x hx
    have hxmem : x ∈ Set.Icc (Real.pi / 6) (Real.pi / 3) := hsub hx
    exact tan_monotone_on_Icc hxmem hmem_j1 hx.2
  have hconst_val : ∫ x in pt n j..pt n (j + 1), Real.tan (pt n j) =
      (Real.pi / (6 * (n : ℝ))) * Real.tan (pt n j) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, hdiff]
  have hconst_val' : ∫ x in pt n j..pt n (j + 1), Real.tan (pt n (j + 1)) =
      (Real.pi / (6 * (n : ℝ))) * Real.tan (pt n (j + 1)) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, hdiff]
  constructor
  · rwa [hconst_val] at hlower
  · rwa [hconst_val'] at hupper


private lemma sum_Icc_shift (n : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc (n + 1) (2 * n), f k = ∑ j ∈ Finset.range n, f (n + 1 + j) := by
  have h : Order.succ (2 * n) - (n + 1) = n := by
    simp only [Order.succ_eq_add_one]
    omega
  rw [← Finset.Ico_succ_right_eq_Icc]
  rw [Finset.sum_Ico_eq_sum_range]
  rw [h]

private lemma intervalIntegrable_tan_pt {n k : ℕ} (hn : 0 < n) (hk : k < n) :
    IntervalIntegrable Real.tan volume (pt n k) (pt n (k + 1)) := by
  have hk1 : k + 1 ≤ n := by omega
  have hb0 := pt_bounds (n := n) (j := k) hn hk.le
  have hb1 := pt_bounds (n := n) (j := k + 1) hn hk1
  have hdiff := pt_succ_sub n k hn
  have hh_nonneg : 0 ≤ Real.pi / (6 * (n : ℝ)) := by positivity
  have hle : pt n k ≤ pt n (k + 1) := by linarith
  have hsub : Set.Icc (pt n k) (pt n (k + 1)) ⊆
      Set.Icc (Real.pi / 6) (Real.pi / 3) := by
    intro x hx
    constructor <;> linarith [hb0.1, hb0.2, hb1.1, hb1.2, hx.1, hx.2]
  exact (tan_continuousOn_interval hsub).intervalIntegrable_of_Icc hle

private lemma sum_integrals_pt {n : ℕ} (hn : 0 < n) :
    ∑ j ∈ Finset.range n,
      ∫ x in pt n j..pt n (j + 1), Real.tan x
      = ∫ x in (Real.pi / 6)..(Real.pi / 3), Real.tan x := by
  have h := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k : ℕ => pt n k) (f := Real.tan) (n := n)
      (fun k hk => intervalIntegrable_tan_pt hn hk)
  rw [h, pt_zero hn, pt_self hn]

private lemma lower_sum_le_integral (n : ℕ) (hn : 0 < n) :
    (Real.pi / (6 * (n : ℝ))) * ∑ j ∈ Finset.range n, Real.tan (pt n j)
      ≤ ∫ x in (Real.pi / 6)..(Real.pi / 3), Real.tan x := by
  have hsum : ∑ j ∈ Finset.range n,
      (Real.pi / (6 * (n : ℝ))) * Real.tan (pt n j)
        ≤ ∑ j ∈ Finset.range n,
          ∫ x in pt n j..pt n (j + 1), Real.tan x := by
    apply Finset.sum_le_sum
    intro j hj
    exact (integral_tan_bounds hn (Finset.mem_range.mp hj)).1
  have hmul : ∑ j ∈ Finset.range n,
      (Real.pi / (6 * (n : ℝ))) * Real.tan (pt n j)
        = (Real.pi / (6 * (n : ℝ))) * ∑ j ∈ Finset.range n, Real.tan (pt n j) :=
    (Finset.mul_sum _ _ _).symm
  rw [hmul] at hsum
  rw [sum_integrals_pt hn] at hsum
  exact hsum

private lemma integral_le_upper_sum (n : ℕ) (hn : 0 < n) :
    ∫ x in (Real.pi / 6)..(Real.pi / 3), Real.tan x
      ≤ (Real.pi / (6 * (n : ℝ))) * ∑ j ∈ Finset.range n, Real.tan (pt n (j + 1)) := by
  have hsum : ∑ j ∈ Finset.range n,
      ∫ x in pt n j..pt n (j + 1), Real.tan x
        ≤ ∑ j ∈ Finset.range n,
          (Real.pi / (6 * (n : ℝ))) * Real.tan (pt n (j + 1)) := by
    apply Finset.sum_le_sum
    intro j hj
    exact (integral_tan_bounds hn (Finset.mem_range.mp hj)).2
  have hmul : ∑ j ∈ Finset.range n,
      (Real.pi / (6 * (n : ℝ))) * Real.tan (pt n (j + 1))
        = (Real.pi / (6 * (n : ℝ))) *
            ∑ j ∈ Finset.range n, Real.tan (pt n (j + 1)) :=
    (Finset.mul_sum _ _ _).symm
  rw [hmul] at hsum
  rw [sum_integrals_pt hn] at hsum
  exact hsum

private noncomputable def seq (n : ℕ) : ℝ :=
  (Real.pi / (6 * (n : ℝ))) *
    ∑ k ∈ Finset.Icc (n + 1) (2 * n),
      Real.tan ((k : ℝ) * Real.pi / (6 * (n : ℝ)))

private lemma seq_eq_range {n : ℕ} :
    seq n = (Real.pi / (6 * (n : ℝ))) *
      ∑ j ∈ Finset.range n, Real.tan (pt n (j + 1)) := by
  unfold seq
  have hsum : (∑ k ∈ Finset.Icc (n + 1) (2 * n),
        Real.tan ((k : ℝ) * Real.pi / (6 * (n : ℝ))))
      = ∑ j ∈ Finset.range n, Real.tan (pt n (j + 1)) := by
    rw [sum_Icc_shift]
    apply Finset.sum_congr rfl
    intro j hj
    have hn_cast : ((n + 1 + j : ℕ) : ℝ) = ((n + (j + 1) : ℕ) : ℝ) := by
      congr 1
      omega
    unfold pt
    rw [hn_cast]
  rw [hsum]

private lemma upper_minus_lower (n : ℕ) (hn : 0 < n) :
    (Real.pi / (6 * (n : ℝ))) * ∑ j ∈ Finset.range n, Real.tan (pt n (j + 1)) -
        (Real.pi / (6 * (n : ℝ))) * ∑ j ∈ Finset.range n, Real.tan (pt n j)
      = (Real.pi / (6 * (n : ℝ))) *
        (Real.tan (Real.pi / 3) - Real.tan (Real.pi / 6)) := by
  have hsub : ∑ j ∈ Finset.range n, Real.tan (pt n (j + 1)) -
      ∑ j ∈ Finset.range n, Real.tan (pt n j)
      = Real.tan (pt n n) - Real.tan (pt n 0) := by
    rw [← Finset.sum_sub_distrib]
    have h := Finset.sum_range_sub (fun j => Real.tan (pt n j)) n
    simpa [sub_eq_add_neg] using h
  have hfactor :
      (Real.pi / (6 * (n : ℝ))) * ∑ j ∈ Finset.range n, Real.tan (pt n (j + 1)) -
        (Real.pi / (6 * (n : ℝ))) * ∑ j ∈ Finset.range n, Real.tan (pt n j)
        = (Real.pi / (6 * (n : ℝ))) *
          (∑ j ∈ Finset.range n, Real.tan (pt n (j + 1)) -
            ∑ j ∈ Finset.range n, Real.tan (pt n j)) := by ring
  rw [hfactor, hsub, pt_self hn, pt_zero hn]

private lemma squeeze_bounds (n : ℕ) (hn : 0 < n) :
    0 ≤ seq n - ∫ x in (Real.pi / 6)..(Real.pi / 3), Real.tan x ∧
    seq n - ∫ x in (Real.pi / 6)..(Real.pi / 3), Real.tan x ≤
      (Real.pi / (6 * (n : ℝ))) *
        (Real.tan (Real.pi / 3) - Real.tan (Real.pi / 6)) := by
  set I : ℝ := ∫ x in (Real.pi / 6)..(Real.pi / 3), Real.tan x
  have hL : (Real.pi / (6 * (n : ℝ))) * ∑ j ∈ Finset.range n, Real.tan (pt n j) ≤ I :=
    lower_sum_le_integral n hn
  have hR : I ≤ (Real.pi / (6 * (n : ℝ))) *
      ∑ j ∈ Finset.range n, Real.tan (pt n (j + 1)) :=
    integral_le_upper_sum n hn
  have hS := seq_eq_range (n := n)
  constructor
  · rw [hS]
    linarith
  · rw [hS]
    have hdiff := upper_minus_lower n hn
    linarith


private lemma bound_tendsto :
    Tendsto (fun n : ℕ => (Real.pi / (6 * (n : ℝ))) *
      (Real.tan (Real.pi / 3) - Real.tan (Real.pi / 6))) atTop (𝓝 0) := by
  have hbase : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hC : Tendsto (fun n : ℕ =>
      (Real.pi / 6 * (Real.tan (Real.pi / 3) - Real.tan (Real.pi / 6))) *
        ((1 : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
    have := hbase.const_mul (Real.pi / 6 *
      (Real.tan (Real.pi / 3) - Real.tan (Real.pi / 6)))
    simpa using this
  have heq : (fun n : ℕ => (Real.pi / (6 * (n : ℝ))) *
        (Real.tan (Real.pi / 3) - Real.tan (Real.pi / 6)))
        =ᶠ[atTop]
      (fun n : ℕ =>
        (Real.pi / 6 * (Real.tan (Real.pi / 3) - Real.tan (Real.pi / 6))) *
          ((1 : ℝ) / (n : ℝ))) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp [hn0]
  exact hC.congr' heq.symm


private lemma seq_tendsto :
    Tendsto seq atTop (𝓝 ((1 / 2) * Real.log 3)) := by
  have hI : (∫ x in (Real.pi / 6)..(Real.pi / 3), Real.tan x)
      = (1 / 2) * Real.log 3 := by
    have hsub : Set.Icc (Real.pi / 6) (Real.pi / 3) ⊆
        Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      intro x hx
      constructor <;> linarith [Real.pi_pos, hx.1, hx.2]
    have hcos_cont : ContinuousOn Real.tan (Set.uIcc (Real.pi / 6) (Real.pi / 3)) := by
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : (Real.pi / 6 : ℝ) ≤ Real.pi / 3)]
      exact Real.continuousOn_tan.mono
        (fun x hx => (Real.cos_pos_of_mem_Ioo (hsub hx)).ne')
    have hderiv : ∀ x ∈ Set.uIcc (Real.pi / 6) (Real.pi / 3),
        HasDerivAt (fun y : ℝ => -Real.log (Real.cos y)) (Real.tan x) x := by
      intro x hx
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : (Real.pi / 6 : ℝ) ≤ Real.pi / 3)] at hx
      have hxioo := hsub hx
      have hcos_pos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo hxioo
      have hcos_ne : Real.cos x ≠ 0 := hcos_pos.ne'
      have hc : HasDerivAt (fun y : ℝ => Real.log (Real.cos y))
          ((Real.cos x)⁻¹ * (-Real.sin x)) x :=
        (Real.hasDerivAt_log hcos_ne).comp x (Real.hasDerivAt_cos x)
      have hneg : HasDerivAt (fun y : ℝ => -(Real.log (Real.cos y)))
          (-((Real.cos x)⁻¹ * (-Real.sin x))) x := by
        have hfun : (fun y : ℝ => -(Real.log (Real.cos y))) =
            - (fun y : ℝ => Real.log (Real.cos y)) := by
          ext y
          simp
        rw [hfun]
        exact hc.neg
      have hval : -((Real.cos x)⁻¹ * (-Real.sin x)) = Real.tan x := by
        rw [Real.tan_eq_sin_div_cos]
        field_simp [hcos_ne]
      rw [hval] at hneg
      exact hneg
    calc
      ∫ x in (Real.pi / 6)..(Real.pi / 3), Real.tan x
          = (-Real.log (Real.cos (Real.pi / 3))) -
              (-Real.log (Real.cos (Real.pi / 6))) :=
            intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
              hcos_cont.intervalIntegrable
      _ = (1 / 2) * Real.log 3 := by
        rw [Real.cos_pi_div_three, Real.cos_pi_div_six]
        have hsqrt_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
        have hloghalf : Real.log (1 / 2) = -Real.log 2 := by
          rw [one_div, Real.log_inv]
        have hlogdiv : Real.log (Real.sqrt 3 / 2) = Real.log (Real.sqrt 3) - Real.log 2 := by
          rw [Real.log_div hsqrt_pos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
        rw [hloghalf, hlogdiv, Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        ring
  have hzero : Tendsto
      (fun n : ℕ => seq n - ∫ x in (Real.pi / 6)..(Real.pi / 3), Real.tan x)
      atTop (𝓝 0) := by
    apply squeeze_zero'
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact (squeeze_bounds n hn).1
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact (squeeze_bounds n hn).2
    · exact bound_tendsto
  have hseqI : Tendsto seq atTop
      (𝓝 (∫ x in (Real.pi / 6)..(Real.pi / 3), Real.tan x)) := by
    have h := hzero.add (tendsto_const_nhds
      (x := ∫ x in (Real.pi / 6)..(Real.pi / 3), Real.tan x))
    simpa [sub_add_cancel] using h
  rw [hI] at hseqI
  exact hseqI

theorem p1_1 : p1_1_stmt := integral_F1

theorem p1_2 : p1_2_stmt := integral_F2

theorem p1_3 : p1_3_stmt := by
  unfold p1_3_stmt
  exact seq_tendsto

theorem p1_4 : p1_4_stmt := integral_F4

theorem p1_5 : p1_5_stmt := main_p1_5

theorem p1 : p1_stmt := ⟨p1_1, p1_2, p1_3, p1_4, p1_5⟩

end

end awesome_exams.ma101a.final.y2023_fall.p1
