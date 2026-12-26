module

public import awesome_exams.ma203a.final.y2022_fall_a.p8.statement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Aesop.Main -- shake: keep
import Mathlib.Tactic.Lemma

set_option linter.style.header false

namespace awesome_exams.ma203a.final.y2022_fall_a.p8

public section

private lemma sin_param_integral {x : ℝ} (hx : x ≠ 0) :
    (∫ t in (0:ℝ)..1, Real.sin (t * x)) = (1 - Real.cos x) / x := by
  have h : ∀ t : ℝ, HasDerivAt (fun t : ℝ => -Real.cos (t * x) / x) (Real.sin (t * x)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => t * x) x t := by
      simpa using (hasDerivAt_id t).mul_const x
    have h3 := ((Real.hasDerivAt_cos (t * x)).comp t h1).neg.div_const x
    convert h3 using 1
    · ext y
      simp
    · simp only [neg_mul, neg_div]
      field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    ((Real.continuous_sin.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 1)]
  rw [one_mul, zero_mul, Real.cos_zero]
  field_simp
  ring

private lemma exp_sin_integral {R t : ℝ} (ht : t ≠ 0) :
    (∫ x in (0:ℝ)..R, Real.exp (-x) * Real.sin (t * x)) =
      t / (1 + t ^ 2) -
        Real.exp (-R) * (t * Real.cos (t * R) + Real.sin (t * R)) / (1 + t ^ 2) := by
  let F : ℝ → ℝ := fun x => -(t * Real.cos (t * x) + Real.sin (t * x)) * Real.exp (-x) / (1 + t ^ 2)
  have hderiv : ∀ x : ℝ, HasDerivAt F (Real.exp (-x) * Real.sin (t * x)) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => t * x) t x := by
      simpa using (hasDerivAt_id x).const_mul t
    have hc := (Real.hasDerivAt_cos (t * x)).comp x h1
    have hs := (Real.hasDerivAt_sin (t * x)).comp x h1
    have h2 : HasDerivAt (fun x : ℝ => t * Real.cos (t * x) + Real.sin (t * x))
        (t * (-Real.sin (t * x) * t) + Real.cos (t * x) * t) x := by
      convert (hc.const_mul t).add hs using 1
      ext y
      simp
    have h3 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-x)) x := by
      convert (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg' x) using 1
      · rfl
      · ring
    have hF := (h2.neg.mul h3).div_const (1 + t ^ 2)
    convert hF using 1
    simp only [Pi.neg_apply]
    field_simp
    ring
  have hint : IntervalIntegrable (fun x : ℝ => Real.exp (-x) * Real.sin (t * x))
      MeasureTheory.volume 0 R :=
    (Real.continuous_exp.comp continuous_neg).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)) |>.intervalIntegrable 0 R
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x) hint]
  simp only [F, mul_zero, Real.cos_zero, Real.sin_zero, add_zero, neg_zero,
    Real.exp_zero, mul_one]
  field_simp
  ring

private lemma inner_integral (R t : ℝ) :
    (∫ x in (0:ℝ)..R, Real.exp (-x) * Real.sin (t * x)) =
      t / (1 + t ^ 2) -
        Real.exp (-R) * (t * Real.cos (t * R) + Real.sin (t * R)) / (1 + t ^ 2) := by
  by_cases ht : t = 0
  · subst ht
    simp
  · exact exp_sin_integral ht

private lemma g_eq_double_integral {R : ℝ} (hR : 0 ≤ R) :
    (∫ x in (0:ℝ)..R, g x) =
      ∫ t in (0:ℝ)..1, (t / (1 + t ^ 2) -
        Real.exp (-R) * (t * Real.cos (t * R) + Real.sin (t * R)) / (1 + t ^ 2)) := by
  have hg_eq : (∫ x in (0:ℝ)..R, g x) =
      ∫ x in (0:ℝ)..R, ∫ t in (0:ℝ)..1, Real.exp (-x) * Real.sin (t * x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hR] at hx
    by_cases hx0 : x = 0
    · subst hx0
      simp [g]
    · dsimp only
      rw [intervalIntegral.integral_const_mul, sin_param_integral hx0]
      unfold g
      ring_nf
  rw [hg_eq]
  have hcont : Continuous (fun p : ℝ × ℝ => Real.exp (-p.1) * Real.sin (p.2 * p.1)) := by
    continuity
  have hint : MeasureTheory.IntegrableOn
      (Function.uncurry (fun x t : ℝ => Real.exp (-x) * Real.sin (t * x)))
      (Set.uIoc (0:ℝ) R ×ˢ Set.uIoc (0:ℝ) 1) := by
    have hsub : Set.uIoc (0:ℝ) R ×ˢ Set.uIoc (0:ℝ) 1 ⊆
        Set.Icc (0:ℝ) R ×ˢ Set.Icc (0:ℝ) (1:ℝ) :=
      Set.prod_mono (by rw [Set.uIoc_of_le hR]; exact Set.Ioc_subset_Icc_self)
        (by rw [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)]; exact Set.Ioc_subset_Icc_self)
    have hbase : MeasureTheory.IntegrableOn
        (Function.uncurry (fun x t : ℝ => Real.exp (-x) * Real.sin (t * x)))
        (Set.Icc (0:ℝ) R ×ˢ Set.Icc (0:ℝ) (1:ℝ)) := by
      apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      exact hcont.continuousOn
    exact hbase.mono_set hsub
  have hswap := MeasureTheory.intervalIntegral_intervalIntegral_swap
    (a := (0:ℝ)) (b := R) (c := (0:ℝ)) (d := (1:ℝ)) hint
  calc
    (∫ x in (0:ℝ)..R, ∫ t in (0:ℝ)..1, Real.exp (-x) * Real.sin (t * x)) =
        ∫ t in (0:ℝ)..1, ∫ x in (0:ℝ)..R, Real.exp (-x) * Real.sin (t * x) := hswap
    _ = _ := by
        apply intervalIntegral.integral_congr
        intro t _
        exact inner_integral R t

private lemma const_part : (∫ t in (0:ℝ)..1, t / (1 + t ^ 2)) = Real.log 2 / 2 := by
  have hderiv : ∀ t : ℝ,
      HasDerivAt (fun t : ℝ => Real.log (1 + t ^ 2) / 2) (t / (1 + t ^ 2)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * t) t := by
      convert ((hasDerivAt_pow 2 t).const_add 1) using 1; ring
    have h2 := (h1.log (by positivity : (1:ℝ) + t ^ 2 ≠ 0)).div_const 2
    convert h2 using 1
    ring
  have hint : IntervalIntegrable (fun t : ℝ => t / (1 + t ^ 2))
      MeasureTheory.volume 0 1 :=
    (Continuous.div continuous_id (continuous_const.add (continuous_id.pow 2))
      (fun t => by dsimp; nlinarith [sq_nonneg t])).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) hint]
  norm_num

private lemma err_tendsto :
    Filter.Tendsto (fun R : ℝ => ∫ t in (0:ℝ)..1,
      Real.exp (-R) * (t * Real.cos (t * R) + Real.sin (t * R)) / (1 + t ^ 2))
      Filter.atTop (nhds 0) := by
  have hexp : Filter.Tendsto (fun R : ℝ => Real.exp (-R)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot
  have hbound_tendsto : Filter.Tendsto (fun R : ℝ => 2 * Real.exp (-R)) Filter.atTop (nhds 0) := by
    simpa using hexp.const_mul 2
  apply squeeze_zero_norm' _ hbound_tendsto
  apply Filter.Eventually.of_forall
  intro R
  have hle : ∀ t ∈ Set.uIoc (0:ℝ) (1:ℝ),
      ‖Real.exp (-R) * (t * Real.cos (t * R) + Real.sin (t * R)) / (1 + t ^ 2)‖
        ≤ 2 * Real.exp (-R) := by
    intro t ht
    have ht01 : t ∈ Set.Icc (0:ℝ) (1:ℝ) := by
      apply Set.uIoc_subset_uIcc at ht
      rwa [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
    have ht0 : 0 ≤ t := ht01.1
    have ht1 : t ≤ 1 := ht01.2
    have hexp_pos : 0 ≤ Real.exp (-R) := (Real.exp_pos _).le
    have hcos : |Real.cos (t * R)| ≤ 1 := Real.abs_cos_le_one _
    have hsin : |Real.sin (t * R)| ≤ 1 := Real.abs_sin_le_one _
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.exp_pos _)]
    have htcos : |t * Real.cos (t * R)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg ht0]
      nlinarith [mul_le_mul_of_nonneg_left hcos ht0]
    have hnum : |t * Real.cos (t * R) + Real.sin (t * R)| ≤ 2 := by
      have hadd := abs_add_le (t * Real.cos (t * R)) (Real.sin (t * R))
      linarith
    have hden_pos : (0:ℝ) < 1 + t ^ 2 := by positivity
    have hden : (1:ℝ) ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg t]
    rw [abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    nlinarith [mul_le_mul_of_nonneg_left hnum hexp_pos]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := (1:ℝ)) hle

set_option linter.dupNamespace false in
theorem p8 : p8_stmt := by
  have h_eq : Filter.Tendsto (fun R : ℝ => ∫ x in (0:ℝ)..R, g x)
      Filter.atTop (nhds (Real.log 2 / 2 - 0)) := by
    have hconst : Filter.Tendsto (fun _ : ℝ => ∫ t in (0:ℝ)..1, t / (1 + t ^ 2))
        Filter.atTop (nhds (Real.log 2 / 2)) := by
      rw [const_part]
      exact tendsto_const_nhds
    have hsub := hconst.sub err_tendsto
    apply Filter.Tendsto.congr' _ hsub
    filter_upwards [Filter.eventually_ge_atTop (0:ℝ)] with R hR
    have h1 : IntervalIntegrable (fun t : ℝ => t / (1 + t ^ 2)) MeasureTheory.volume 0 1 :=
      (Continuous.div continuous_id (continuous_const.add (continuous_id.pow 2))
        (fun t => by dsimp; nlinarith [sq_nonneg t])).intervalIntegrable 0 1
    have h2 : IntervalIntegrable (fun t : ℝ =>
        Real.exp (-R) * (t * Real.cos (t * R) + Real.sin (t * R)) / (1 + t ^ 2))
        MeasureTheory.volume 0 1 := by
      have hnum : Continuous (fun t : ℝ =>
          t * Real.cos (t * R) + Real.sin (t * R)) :=
        (continuous_id.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))).add
          (Real.continuous_sin.comp (continuous_id.mul continuous_const))
      exact (Continuous.div (continuous_const.mul hnum)
        (continuous_const.add (continuous_id.pow 2))
        (fun t => by dsimp; nlinarith [sq_nonneg t])).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_sub h1 h2, ← g_eq_double_integral hR]
  simpa using h_eq

end

end awesome_exams.ma203a.final.y2022_fall_a.p8
