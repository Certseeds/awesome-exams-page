module

public import awesome_exams.ma117.final.y2022_fall.p1_5.statement
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2022_fall.p1_5

open MeasureTheory Filter
open scoped Topology

public section

private lemma uIcc_zero_subset_Ioo {a b x : ℝ}
    (h0 : (0 : ℝ) ∈ Set.Ioo a b) (hx : x ∈ Set.Ioo a b) :
    Set.uIcc (0 : ℝ) x ⊆ Set.Ioo a b := by
  intro t ht
  rw [Set.uIcc] at ht
  exact ⟨lt_of_lt_of_le (lt_min h0.1 hx.1) ht.1,
    lt_of_le_of_lt ht.2 (max_lt h0.2 hx.2)⟩

/-- 记 $G(x)=\int_0^x t f(t)\,dt$，则在 $(a,b)$ 上任意点 $x$ 处 $G$ 可导且 $G'(x)=x f(x)$。 -/
private lemma hasDerivAt_G {a b x : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ioo a b)) (h0 : (0 : ℝ) ∈ Set.Ioo a b)
    (hx : x ∈ Set.Ioo a b) :
    HasDerivAt (fun u => ∫ t in (0 : ℝ)..u, t * f t) (x * f x) x := by
  have hseg := uIcc_zero_subset_Ioo h0 hx
  have hcontOn : ContinuousOn (fun t : ℝ => t * f t) (Set.uIcc (0 : ℝ) x) :=
    (continuousOn_id.mul hf).mono hseg
  have hint : IntervalIntegrable (fun t : ℝ => t * f t) volume (0 : ℝ) x :=
    hcontOn.intervalIntegrable
  have hcontAt : ContinuousAt (fun t : ℝ => t * f t) x :=
    continuousAt_id.mul (hf.continuousAt (Ioo_mem_nhds hx.1 hx.2))
  have hmeas : StronglyMeasurableAtFilter (fun t : ℝ => t * f t) (𝓝 x) volume :=
    (continuousOn_id.mul hf).stronglyMeasurableAtFilter isOpen_Ioo x hx
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt

/-- 当 $x\ne0$ 且 $x\in(a,b)$ 时，$F$ 在 $x$ 处可导且
$F'(x)=f(x)-\frac{1}{x^2}\int_0^x tf(t)\,dt$。 -/
private lemma hasDerivAt_F1_5_ne {a b x : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ioo a b)) (h0 : (0 : ℝ) ∈ Set.Ioo a b)
    (hx : x ∈ Set.Ioo a b) (hxne : x ≠ 0) :
    HasDerivAt (F1_5 f)
      (f x - (∫ t in (0 : ℝ)..x, t * f t) / x ^ 2) x := by
  have hG := hasDerivAt_G hf h0 hx
  have hdiv := hG.div (hasDerivAt_id' x) hxne
  have hval : (x * f x * x - (∫ t in (0 : ℝ)..x, t * f t) * 1) / x ^ 2 =
      f x - (∫ t in (0 : ℝ)..x, t * f t) / x ^ 2 := by
    field_simp [hxne]
  rw [hval] at hdiv
  apply hdiv.congr_of_eventuallyEq
  filter_upwards [(isOpen_ne : IsOpen {y : ℝ | y ≠ 0}).mem_nhds hxne] with y hy
  simp [F1_5, hy]

/-- 洛必达求极限：$\frac{1}{x^2}\int_0^x tf(t)\,dt \to \frac{f(0)}{2}$（$x\to0$）。 -/
private lemma tendsto_G_div_sq {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ioo a b)) (h0 : (0 : ℝ) ∈ Set.Ioo a b) :
    Tendsto (fun x : ℝ => (∫ t in (0 : ℝ)..x, t * f t) / x ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (f 0 / 2)) := by
  have hcontf0 : ContinuousAt f 0 := hf.continuousAt (Ioo_mem_nhds h0.1 h0.2)
  have hnum : Tendsto (fun x : ℝ => ∫ t in (0 : ℝ)..x, t * f t) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hd := hasDerivAt_G hf h0 h0
    have hc := hd.continuousAt.tendsto
    simpa using hc.mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun x : ℝ => x ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have h := (hasDerivAt_pow 2 (0 : ℝ)).continuousAt.tendsto
    simpa using h.mono_left nhdsWithin_le_nhds
  have hdiv : Tendsto (fun x : ℝ => (x * f x) / (2 * x)) (𝓝[≠] (0 : ℝ)) (𝓝 (f 0 / 2)) := by
    have hev : (fun x : ℝ => (x * f x) / (2 * x)) =ᶠ[𝓝[≠] (0 : ℝ)]
        (fun x : ℝ => f x / 2) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hxne : x ≠ 0 := by simpa using hx
      field_simp [hxne]
    rw [Filter.tendsto_congr' hev]
    exact (hcontf0.div_const 2).tendsto.mono_left nhdsWithin_le_nhds
  exact HasDerivAt.lhopital_zero_nhdsNE
    (f := fun x : ℝ => ∫ t in (0 : ℝ)..x, t * f t)
    (g := fun x : ℝ => x ^ 2)
    (f' := fun x : ℝ => x * f x)
    (g' := fun x : ℝ => 2 * x)
    (by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Ioo_mem_nhds h0.1 h0.2)] with x hx hxmem
      exact hasDerivAt_G hf h0 hxmem)
    (by
      filter_upwards with x
      simpa using hasDerivAt_pow 2 x)
    (by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact mul_ne_zero two_ne_zero (by simpa using hx))
    hnum hden hdiv

/-- 在 $0$ 处 $F$ 可导且 $F'(0)=\frac{f(0)}{2}$。 -/
private lemma hasDerivAt_F1_5_zero {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ioo a b)) (h0 : (0 : ℝ) ∈ Set.Ioo a b) :
    HasDerivAt (F1_5 f) (f 0 / 2) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have heq : (slope (F1_5 f) 0) =ᶠ[𝓝[≠] (0 : ℝ)]
      (fun x : ℝ => (∫ t in (0 : ℝ)..x, t * f t) / x ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hxne : x ≠ 0 := by simpa using hx
    rw [slope_def_field]
    simp only [F1_5, hxne, ↓reduceIte, sub_zero]
    rw [div_div]
    ring
  rw [Filter.tendsto_congr' heq]
  exact tendsto_G_div_sq hf h0

/-- $F$ 在 $(a,b)$ 上处处可导。 -/
private lemma differentiableAt_F1_5 {a b x : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ioo a b)) (h0 : (0 : ℝ) ∈ Set.Ioo a b)
    (hx : x ∈ Set.Ioo a b) : DifferentiableAt ℝ (F1_5 f) x := by
  by_cases hx0 : x = 0
  · subst hx0
    exact (hasDerivAt_F1_5_zero hf h0).differentiableAt
  · exact (hasDerivAt_F1_5_ne hf h0 hx hx0).differentiableAt

/-- $F'$ 在 $0$ 连续。 -/
private lemma continuousAt_deriv_F1_5 {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ioo a b)) (h0 : (0 : ℝ) ∈ Set.Ioo a b) :
    ContinuousAt (deriv (F1_5 f)) 0 := by
  rw [continuousAt_iff_punctured_nhds, (hasDerivAt_F1_5_zero hf h0).deriv]
  have hlim : Tendsto
      (fun x : ℝ => f x - (∫ t in (0 : ℝ)..x, t * f t) / x ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (f 0 - f 0 / 2)) :=
    ((hf.continuousAt (Ioo_mem_nhds h0.1 h0.2)).tendsto.mono_left nhdsWithin_le_nhds).sub
      (tendsto_G_div_sq hf h0)
  have hval : f 0 - f 0 / 2 = f 0 / 2 := by ring
  rw [hval] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioo_mem_nhds h0.1 h0.2)] with x hx hxmem
  have hxne : x ≠ 0 := by simpa using hx
  have hxmem' : x ∈ Set.Ioo a b := hxmem
  exact ((hasDerivAt_F1_5_ne hf h0 hxmem' hxne).deriv).symm

theorem p1_5 : p1_5_stmt := by
  intro a b ha hb f hf
  have h0 : (0 : ℝ) ∈ Set.Ioo a b := ⟨ha, hb⟩
  have hdiff : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ (F1_5 f) x :=
    fun x hx => differentiableAt_F1_5 hf h0 hx
  have hcont' : ContinuousAt (deriv (F1_5 f)) 0 := continuousAt_deriv_F1_5 hf h0
  have hB : OptionB1_5 a b f := ⟨hdiff, hcont'⟩
  have hnotA : ¬ OptionA1_5 a b f := fun hA => hA.2 hcont'
  have hnotC : ¬ OptionC1_5 a b f := fun hC => hC.1 hdiff
  exact ⟨hB, hnotA, hnotC⟩

end

end awesome_exams.ma117.final.y2022_fall.p1_5
