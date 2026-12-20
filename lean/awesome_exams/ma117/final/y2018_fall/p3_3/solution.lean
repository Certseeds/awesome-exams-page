module

public import awesome_exams.ma117.final.y2018_fall.p3_3.statement
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2018_fall.p3_3

open Filter MeasureTheory
open scoped Topology Interval

public section

private lemma diverge_A : ¬ ImproperConvergesAtTop integrandA 0 := by
  rintro ⟨L, hL⟩
  have hlt : ∀ᶠ r : ℝ in atTop, (∫ x in (0 : ℝ)..r, integrandA x) < L + 1 :=
    hL.eventually (Iio_mem_nhds (lt_add_one L))
  let M : ℝ := max 0 (((max L 0 + 3) / 2) ^ 2)
  have hge : ∀ᶠ r : ℝ in atTop, M < r := eventually_gt_atTop M
  obtain ⟨r, hr_lt, hr_gt⟩ := (hlt.and hge).exists
  have hr0 : 0 ≤ r := le_trans (le_max_left _ _) hr_gt.le
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) r,
      HasDerivAt (fun t : ℝ => 2 * Real.sqrt (1 + t)) (integrandA x) x := by
    intro x hx
    rw [Set.uIcc_of_le hr0] at hx
    have h1x : 0 < 1 + x := by linarith [hx.1]
    have hin : HasDerivAt (fun t : ℝ => 1 + t) 1 x := by
      simpa using (hasDerivAt_id x).const_add (1 : ℝ)
    have hsq := hin.sqrt h1x.ne'
    have hmul := hsq.const_mul (2 : ℝ)
    convert hmul using 1
    unfold integrandA
    have hs : 0 < Real.sqrt (1 + x) := Real.sqrt_pos.mpr h1x
    field_simp [hs.ne']
  have hcont : ContinuousOn integrandA (Set.uIcc (0 : ℝ) r) := by
    rw [Set.uIcc_of_le hr0]
    intro x hx
    have h1x : 0 < 1 + x := by linarith [hx.1]
    have hs : 0 < Real.sqrt (1 + x) := Real.sqrt_pos.mpr h1x
    have hden : ContinuousAt (fun t : ℝ => Real.sqrt (1 + t)) x := by fun_prop
    exact (continuousAt_const.div hden hs.ne').continuousWithinAt
  have hint : IntervalIntegrable integrandA volume (0 : ℝ) r :=
    hcont.intervalIntegrable
  have heval : ∫ x in (0 : ℝ)..r, integrandA x = 2 * Real.sqrt (1 + r) - 2 := by
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    simpa [Real.sqrt_one] using hFTC
  have hKpos : 0 ≤ (max L 0 + 3) / 2 := by
    have : 0 ≤ max L 0 := le_max_right _ _
    linarith
  have hsq_lt : ((max L 0 + 3) / 2) ^ 2 < 1 + r := by
    have : ((max L 0 + 3) / 2) ^ 2 ≤ M := le_max_right _ _
    linarith
  have hsqrt_gt : (max L 0 + 3) / 2 < Real.sqrt (1 + r) := by
    rw [Real.lt_sqrt hKpos]
    exact hsq_lt
  have hLle : L ≤ max L 0 := le_max_left _ _
  linarith

private lemma converge_B : ImproperConvergesAtTop integrandB 1 := by
  change ∃ L : ℝ, Tendsto (fun r : ℝ => ∫ x in (1 : ℝ)..r, integrandB x) atTop (𝓝 L)
  have hloglittle : (fun x : ℝ => Real.log x) =o[atTop] (fun x : ℝ => x ^ (1 / 2 : ℝ)) :=
    isLittleO_log_rpow_atTop (by norm_num)
  have hlogbound : ∀ᶠ x in atTop, ‖Real.log x‖ ≤ 1 * ‖x ^ (1 / 2 : ℝ)‖ :=
    (Asymptotics.isLittleO_iff.mp hloglittle) (by norm_num)
  have hcontB : ContinuousOn integrandB (Set.Ici (1 : ℝ)) := by
    unfold integrandB
    refine ContinuousOn.div ?_ ?_ ?_
    · exact Real.continuousOn_log.mono (fun x hx => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        have hx1 : (1 : ℝ) ≤ x := hx
        linarith)
    · fun_prop
    · intro x hx
      have hx1 : 1 ≤ x := hx
      positivity
  have hLoc : LocallyIntegrableOn integrandB (Set.Ici (1 : ℝ)) volume :=
    hcontB.locallyIntegrableOn measurableSet_Ici
  have hBigO : integrandB =O[atTop] (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ), hlogbound] with x hx hlog
    have hx0 : 0 < x := by linarith
    have hlogpos : 0 ≤ Real.log x := Real.log_nonneg hx.le
    have hdenpos : 0 < x + x ^ 2 := by positivity
    have hx2pos : 0 < x ^ 2 := pow_pos hx0 2
    have h1 : ‖integrandB x‖ ≤ Real.log x / x ^ 2 := by
      unfold integrandB
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hlogpos hdenpos.le)]
      have hle : x ^ 2 ≤ x + x ^ 2 := by linarith
      exact div_le_div_of_nonneg_left hlogpos hx2pos hle
    have hlog' : Real.log x ≤ x ^ (1 / 2 : ℝ) := by
      have hL : ‖Real.log x‖ = Real.log x := by
        rw [Real.norm_eq_abs, abs_of_nonneg hlogpos]
      have hR : ‖x ^ (1 / 2 : ℝ)‖ = x ^ (1 / 2 : ℝ) := by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
      rw [hL, hR] at hlog
      simpa using hlog
    have hpow : x ^ (1 / 2 : ℝ) = x ^ (-(3 / 2 : ℝ)) * x ^ 2 := by
      have h := Real.rpow_add_natCast hx0.ne' (-(3 / 2 : ℝ)) 2
      have hexp : -(3 / 2 : ℝ) + (2 : ℕ) = 1 / 2 := by norm_num
      rw [hexp] at h
      exact h
    have h2 : Real.log x / x ^ 2 ≤ x ^ (-(3 / 2 : ℝ)) := by
      rw [div_le_iff₀ hx2pos]
      rw [← hpow]
      exact hlog'
    calc ‖integrandB x‖ ≤ Real.log x / x ^ 2 := h1
      _ ≤ x ^ (-(3 / 2 : ℝ)) := h2
      _ = 1 * ‖x ^ (-(3 / 2 : ℝ))‖ := by
        rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
        ring
  have hIntAt : IntegrableAtFilter (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) atTop volume := by
    have h := (integrableAtFilter_rpow_atTop_iff (s := -(3 / 2 : ℝ)))
    rw [h]
    norm_num
  have hIntIci : IntegrableOn integrandB (Set.Ici (1 : ℝ)) volume :=
    hLoc.integrableOn_of_isBigO_atTop hBigO hIntAt
  have hIntIoi : IntegrableOn integrandB (Set.Ioi (1 : ℝ)) volume :=
    hIntIci.mono_set Set.Ioi_subset_Ici_self
  refine ⟨∫ x in Set.Ioi (1 : ℝ), integrandB x, ?_⟩
  simpa [Function.comp_def, id_eq] using
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi (μ := volume) (f := integrandB)
      (1 : ℝ) hIntIoi tendsto_id

private lemma diverge_C : ¬ ImproperConvergesAtRight integrandC 0 1 := by
  rintro ⟨L, hL⟩
  have hlt : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), (∫ x in ε..(1 : ℝ), integrandC x) < L + 1 :=
    hL.eventually (Iio_mem_nhds (lt_add_one L))
  let K : ℝ := max L 0 + 3
  have hKpos : 0 < K := by
    have : 0 ≤ max L 0 := le_max_right _ _
    dsimp [K]
    linarith
  let δ : ℝ := min (1 / 2 : ℝ) ((2 / K) ^ 2)
  have hδpos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hmem : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo (0 : ℝ) δ := Ioo_mem_nhdsGT hδpos
  obtain ⟨ε, hε_lt, hε_mem⟩ := (hlt.and hmem).exists
  have hεpos : 0 < ε := hε_mem.1
  have hε1 : ε < 1 := by
    have hδle : δ ≤ 1 / 2 := min_le_left _ _
    linarith [hε_mem.2]
  have hεsq : ε < (2 / K) ^ 2 := by
    have hδle : δ ≤ (2 / K) ^ 2 := min_le_right _ _
    linarith [hε_mem.2]
  let g : ℝ → ℝ := fun x => 1 / (x * Real.sqrt x)
  have hderiv : ∀ x ∈ Set.uIcc ε (1 : ℝ),
      HasDerivAt (fun t : ℝ => -2 / Real.sqrt t) (g x) x := by
    intro x hx
    rw [Set.uIcc_of_le hε1.le] at hx
    have hxpos : 0 < x := lt_of_lt_of_le hεpos hx.1
    have hsqpos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
    have hsq := (hasDerivAt_id x).sqrt hxpos.ne'
    have hinv := (hasDerivAt_const x (-2 : ℝ)).div hsq hsqpos.ne'
    convert hinv using 1
    · ext t
      simp [Pi.div_apply]
    · dsimp [g]
      have hsq2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hxpos.le
      field_simp [hxpos.ne', hsqpos.ne']
      rw [hsq2]
      ring
  have hcont_g : ContinuousOn g (Set.uIcc ε (1 : ℝ)) := by
    rw [Set.uIcc_of_le hε1.le]
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le hεpos hx.1
    have hsqpos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
    have hden : ContinuousAt (fun t : ℝ => t * Real.sqrt t) x := by fun_prop
    exact (continuousAt_const.div hden (mul_ne_zero hxpos.ne' hsqpos.ne')).continuousWithinAt
  have hcont_C : ContinuousOn integrandC (Set.uIcc ε (1 : ℝ)) := by
    rw [Set.uIcc_of_le hε1.le]
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le hεpos hx.1
    have hxpi : x < Real.pi := lt_of_le_of_lt hx.2 (by linarith [Real.two_le_pi])
    have hsqpos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
    have hsinpos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hxpos hxpi
    have hden : ContinuousAt (fun t : ℝ => Real.sqrt t * Real.sin t) x := by fun_prop
    exact (continuousAt_const.div hden (mul_ne_zero hsqpos.ne' hsinpos.ne')).continuousWithinAt
  have hmono : (∫ x in ε..(1 : ℝ), g x) ≤ ∫ x in ε..(1 : ℝ), integrandC x := by
    apply intervalIntegral.integral_mono_on hε1.le
      hcont_g.intervalIntegrable hcont_C.intervalIntegrable
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le hεpos hx.1
    have hxpi : x < Real.pi := lt_of_le_of_lt hx.2 (by linarith [Real.two_le_pi])
    have hsqpos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
    have hsinpos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hxpos hxpi
    have hsinle : Real.sin x ≤ x := Real.sin_le hxpos.le
    dsimp [g, integrandC]
    apply one_div_le_one_div_of_le (mul_pos hsqpos hsinpos)
    nlinarith
  have heval : ∫ x in ε..(1 : ℝ), g x = 2 / Real.sqrt ε - 2 := by
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_g.intervalIntegrable
    rw [hFTC, Real.sqrt_one]
    ring
  have hsqεpos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hεpos
  have hsqεlt : Real.sqrt ε < 2 / K := by
    rw [Real.sqrt_lt' (by positivity)]
    exact hεsq
  have hdivgt : K < 2 / Real.sqrt ε := by
    rw [lt_div_iff₀ hsqεpos]
    have := (lt_div_iff₀ hKpos).mp hsqεlt
    linarith
  have hLle : L ≤ max L 0 := le_max_left _ _
  dsimp [K] at hdivgt
  linarith

private lemma diverge_D : ¬ ImproperConvergesAtRight integrandD 1 2 := by
  rintro ⟨L, hL⟩
  have hlt : ∀ᶠ ε : ℝ in 𝓝[>] (1 : ℝ), (∫ x in ε..(2 : ℝ), integrandD x) < L + 1 :=
    hL.eventually (Iio_mem_nhds (lt_add_one L))
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K : ℝ := max L 0 + 1 / Real.log 2 + 2
  have hKpos : 0 < K := by
    have h1 : 0 ≤ max L 0 := le_max_right _ _
    have h2 : 0 < 1 / Real.log 2 := by positivity
    dsimp [K]
    linarith
  let δ : ℝ := min (3 / 2 : ℝ) (Real.exp (1 / K))
  have h1δ : 1 < δ := lt_min (by norm_num) (Real.one_lt_exp_iff.mpr (by positivity))
  have hmem : ∀ᶠ ε : ℝ in 𝓝[>] (1 : ℝ), ε ∈ Set.Ioo (1 : ℝ) δ := Ioo_mem_nhdsGT h1δ
  obtain ⟨ε, hε_lt, hε_mem⟩ := (hlt.and hmem).exists
  have h1ε : 1 < ε := hε_mem.1
  have hε2 : ε < 2 := by
    have hδle : δ ≤ 3 / 2 := min_le_left _ _
    linarith [hε_mem.2]
  have hεexp : ε < Real.exp (1 / K) := by
    have hδle : δ ≤ Real.exp (1 / K) := min_le_right _ _
    linarith [hε_mem.2]
  have hderiv : ∀ x ∈ Set.uIcc ε (2 : ℝ),
      HasDerivAt (fun t : ℝ => -(1 / Real.log t)) (integrandD x) x := by
    intro x hx
    rw [Set.uIcc_of_le hε2.le] at hx
    have h1x : 1 < x := lt_of_lt_of_le h1ε hx.1
    have hxpos : 0 < x := by linarith
    have hlogpos : 0 < Real.log x := Real.log_pos h1x
    have hlogd := Real.hasDerivAt_log hxpos.ne'
    have hinv := hlogd.inv hlogpos.ne'
    have hneg := hinv.neg
    convert hneg using 1
    · ext t
      simp [one_div]
    · unfold integrandD
      field_simp [hxpos.ne', hlogpos.ne']
  have hcont_D : ContinuousOn integrandD (Set.uIcc ε (2 : ℝ)) := by
    rw [Set.uIcc_of_le hε2.le]
    intro x hx
    have h1x : 1 < x := lt_of_lt_of_le h1ε hx.1
    have hxpos : 0 < x := by linarith
    have hlogpos : 0 < Real.log x := Real.log_pos h1x
    have hlogc : ContinuousAt Real.log x := Real.continuousAt_log hxpos.ne'
    have hden : ContinuousAt (fun t : ℝ => t * (Real.log t) ^ 2) x :=
      continuousAt_id.mul (hlogc.pow 2)
    have hdenne : x * (Real.log x) ^ 2 ≠ 0 := mul_ne_zero hxpos.ne' (pow_ne_zero 2 hlogpos.ne')
    exact (continuousAt_const.div hden hdenne).continuousWithinAt
  have heval : ∫ x in ε..(2 : ℝ), integrandD x = 1 / Real.log ε - 1 / Real.log 2 := by
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_D.intervalIntegrable
    rw [hFTC]
    ring
  have hlogεpos : 0 < Real.log ε := Real.log_pos h1ε
  have hlogεlt : Real.log ε < 1 / K := by
    rw [← Real.log_exp (1 / K)]
    exact Real.log_lt_log (by linarith) hεexp
  have hdivgt : K < 1 / Real.log ε := by
    rw [lt_div_iff₀ hlogεpos]
    have := (lt_div_iff₀ hKpos).mp hlogεlt
    linarith
  have hLle : L ≤ max L 0 := le_max_left _ _
  dsimp [K] at hdivgt
  linarith

theorem p3_3 : p3_3_stmt :=
  ⟨diverge_A, converge_B, diverge_C, diverge_D⟩

end

end awesome_exams.ma117.final.y2018_fall.p3_3
