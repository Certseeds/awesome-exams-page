module

public import awesome_exams.ma117.midterm.y2025_fall.p3.statement
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

open Filter Topology

namespace awesome_exams.ma117.midterm.y2025_fall.p3

public section

theorem p3_1 : p3_1_stmt := by
  intro x hx
  have hxpos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : HasDerivAt (fun y : ℝ => Real.sqrt y) (1 / (2 * Real.sqrt x)) x :=
    Real.hasDerivAt_sqrt (ne_of_gt hx)
  have h2 : HasDerivAt (fun y : ℝ => 1 + Real.sqrt y) (1 / (2 * Real.sqrt x)) x := by
    simpa using h1.const_add 1
  have hpos : 0 < 1 + Real.sqrt x := by linarith
  have h3 : HasDerivAt (fun y : ℝ => Real.sqrt (1 + Real.sqrt y))
      ((1 / (2 * Real.sqrt (1 + Real.sqrt x))) * (1 / (2 * Real.sqrt x))) x := by
    have hcomp := (Real.hasDerivAt_sqrt (ne_of_gt hpos)).comp x h2
    simpa [Function.comp_def] using hcomp
  have h4 : HasDerivAt (fun y : ℝ => Real.sin (Real.sqrt (1 + Real.sqrt y)))
      (Real.cos (Real.sqrt (1 + Real.sqrt x)) *
        ((1 / (2 * Real.sqrt (1 + Real.sqrt x))) * (1 / (2 * Real.sqrt x)))) x := by
    have hcomp := (Real.hasDerivAt_sin (Real.sqrt (1 + Real.sqrt x))).comp x h3
    simpa [Function.comp_def] using hcomp
  convert h4 using 1
  have hxne : Real.sqrt x ≠ 0 := ne_of_gt hxpos
  have h1xpos : 0 < Real.sqrt (1 + Real.sqrt x) := Real.sqrt_pos.mpr hpos
  have h1xne : Real.sqrt (1 + Real.sqrt x) ≠ 0 := ne_of_gt h1xpos
  field_simp [hxne, h1xne]
  ring

theorem p3_2 : p3_2_stmt := by
  constructor
  · intro x hx1 hxneg1
    have hnum : HasDerivAt (fun y : ℝ => y ^ 3 + 1) (3 * x ^ 2) x := by
      have h := (hasDerivAt_pow 3 x).add_const 1
      simpa using h
    have hden : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-2 * x) x := by
      have h1 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have hsub := (hasDerivAt_const (x := x) (c := (1 : ℝ))).sub h1
      have hfun : ((fun _ : ℝ => (1 : ℝ)) - fun y : ℝ => y ^ 2) =
          fun y : ℝ => 1 - y ^ 2 := by
        funext y
        simp [Pi.sub_apply]
      rw [hfun] at hsub
      simpa using hsub
    have h1x : 1 + x ≠ 0 := by
      intro h
      apply hxneg1
      linarith
    have hden_ne : (1 : ℝ) - x ^ 2 ≠ 0 := by
      have hfac : (1 : ℝ) - x ^ 2 = (1 - x) * (1 + x) := by ring
      rw [hfac]
      exact mul_ne_zero (by intro h; apply hx1; linarith) h1x
    have hx1' : x - 1 ≠ 0 := by
      intro h
      apply hx1
      linarith
    have hdiv := hnum.div hden hden_ne
    have hfun : ((fun y : ℝ => y ^ 3 + 1) / fun y : ℝ => 1 - y ^ 2) = f32 := by
      funext y
      simp [Pi.div_apply, f32]
    rw [hfun] at hdiv
    convert hdiv using 1
    · field_simp [hden_ne, hx1']
      ring
  constructor
  · intro hdiff
    have hcont : ContinuousAt f32 1 := hdiff.continuousAt
    have hf1 : f32 1 = 0 := by norm_num [f32]
    have hu : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa using tendsto_const_nhds.add h
    have hcontT : Tendsto f32 (𝓝 1) (𝓝 (f32 1)) := hcont
    have hseq : Tendsto (fun n : ℕ => f32 ((1 : ℝ) + 1 / ((n : ℝ) + 1))) atTop
        (𝓝 (f32 1)) := by
      simpa [Function.comp_def] using hcontT.comp hu
    have hseq0 : Tendsto (fun n : ℕ => f32 ((1 : ℝ) + 1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa [hf1] using hseq
    have hsmall : ∀ᶠ n : ℕ in atTop,
        |f32 ((1 : ℝ) + 1 / ((n : ℝ) + 1))| < 1 := by
      have h := (Metric.tendsto_nhds.mp hseq0) 1 (by norm_num : (0 : ℝ) < 1)
      simpa [Real.dist_eq, sub_zero] using h
    have hbig : ∀ n : ℕ, (1 : ℝ) < |f32 ((1 : ℝ) + 1 / ((n : ℝ) + 1))| := by
      intro n
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      let t : ℝ := 1 / ((n : ℝ) + 1)
      have htpos : 0 < t := by
        dsimp [t]
        positivity
      have ht : t ≠ 0 := ne_of_gt htpos
      have h2t : 2 + t ≠ 0 := by positivity
      have hval : f32 ((1 : ℝ) + 1 / ((n : ℝ) + 1)) =
          -((n : ℝ) + 2 + 1 / ((n : ℝ) + 1)) := by
        have hx : (1 : ℝ) + 1 / ((n : ℝ) + 1) = 1 + t := rfl
        rw [hx]
        unfold f32
        rw [show 1 - (1 + t) ^ 2 = -t * (2 + t) by ring,
          show (1 + t) ^ 3 + 1 = (2 + t) * (1 + t + t ^ 2) by ring]
        have hcancel : (2 + t) * (1 + t + t ^ 2) / (-t * (2 + t)) =
            -(1 + t + t ^ 2) / t := by
          field_simp [ht, h2t]
        rw [hcancel]
        have ht_eq : t = 1 / ((n : ℝ) + 1) := rfl
        rw [ht_eq]
        field_simp [ne_of_gt hn1]
        ring
      have hneg : f32 ((1 : ℝ) + 1 / ((n : ℝ) + 1)) < 0 := by
        rw [hval]
        have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      rw [hval] at hneg
      rw [hval, abs_of_neg hneg]
      have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨N, hN⟩ := eventually_atTop.mp hsmall
    have h1 := hN N le_rfl
    have h2 := hbig N
    linarith
  · intro hdiff
    have hcont : ContinuousAt f32 (-1) := hdiff.continuousAt
    have hf1 : f32 (-1) = 0 := by norm_num [f32]
    have hEq : f32 =ᶠ[𝓝[≠] (-1 : ℝ)] fun x : ℝ => (x ^ 2 - x + 1) / (1 - x) := by
      filter_upwards [self_mem_nhdsWithin (s := {(-1 : ℝ)}ᶜ)] with x hx
      have hxne : x ≠ -1 := by simpa using hx
      have h1x : (1 : ℝ) + x ≠ 0 := by
        intro h
        apply hxne
        linarith
      unfold f32
      by_cases hx1 : x = 1
      · subst x
        norm_num
      · have h1x1 : (1 : ℝ) - x ≠ 0 := by
          intro h
          apply hx1
          linarith
        have h1x2 : (1 : ℝ) - x ^ 2 ≠ 0 := by
          have hfac : (1 : ℝ) - x ^ 2 = (1 - x) * (1 + x) := by ring
          rw [hfac]
          exact mul_ne_zero h1x1 h1x
        field_simp [h1x, h1x1, h1x2]
        ring
    have hrat_cont : ContinuousAt (fun x : ℝ => (x ^ 2 - x + 1) / (1 - x)) (-1) := by
      have hnum : ContinuousAt (fun x : ℝ => x ^ 2 - x + 1) (-1) := by fun_prop
      have hden : ContinuousAt (fun x : ℝ => 1 - x) (-1) := by fun_prop
      exact hnum.div hden (by norm_num)
    have hmono : 𝓝[≠] (-1 : ℝ) ≤ 𝓝 (-1 : ℝ) := nhdsWithin_le_nhds
    have hrat : Tendsto (fun x : ℝ => (x ^ 2 - x + 1) / (1 - x)) (𝓝[≠] (-1 : ℝ))
        (𝓝 (3 / 2)) := by
      have h := hrat_cont.tendsto.mono_left hmono
      convert h using 1
      norm_num
    have hlim32 : Tendsto f32 (𝓝[≠] (-1 : ℝ)) (𝓝 (3 / 2)) :=
      hrat.congr' hEq.symm
    have hcontNE : Tendsto f32 (𝓝[≠] (-1 : ℝ)) (𝓝 (f32 (-1))) :=
      hcont.mono_left hmono
    rw [hf1] at hcontNE
    have huniq := tendsto_nhds_unique hcontNE hlim32
    norm_num at huniq

end

end awesome_exams.ma117.midterm.y2025_fall.p3
