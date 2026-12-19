module

public import awesome_exams.ma102a.final.y2024_spring.p2.statement
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.final.y2024_spring.p2

open MeasureTheory Set Filter
open scoped Topology Interval

public section

private def C2 : Set (ℝ × ℝ) :=
  {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1}

private lemma D_closed : IsClosed D := by
  have h1 : IsClosed {p : (ℝ × ℝ) × ℝ | 0 ≤ p.1.1} := by
    simpa using (isClosed_le (f := fun _ : (ℝ × ℝ) × ℝ => (0:ℝ))
      (g := fun p : (ℝ × ℝ) × ℝ => p.1.1) continuous_const (by fun_prop))
  have h2 : IsClosed {p : (ℝ × ℝ) × ℝ | 0 ≤ p.1.2} := by
    simpa using (isClosed_le (f := fun _ : (ℝ × ℝ) × ℝ => (0:ℝ))
      (g := fun p : (ℝ × ℝ) × ℝ => p.1.2) continuous_const (by fun_prop))
  have h3 : IsClosed {p : (ℝ × ℝ) × ℝ | 0 ≤ p.2} := by
    simpa using (isClosed_le (f := fun _ : (ℝ × ℝ) × ℝ => (0:ℝ))
      (g := fun p : (ℝ × ℝ) × ℝ => p.2) continuous_const (by fun_prop))
  have h4 : IsClosed {p : (ℝ × ℝ) × ℝ | p.1.1 + p.1.2 + p.2 ≤ 1} := by
    simpa using (isClosed_le (f := fun p : (ℝ × ℝ) × ℝ => p.1.1 + p.1.2 + p.2)
      (g := fun _ : (ℝ × ℝ) × ℝ => (1:ℝ)) (by fun_prop) continuous_const)
  have hD : D = {p : (ℝ × ℝ) × ℝ | 0 ≤ p.1.1} ∩ {p | 0 ≤ p.1.2} ∩
      {p | 0 ≤ p.2} ∩ {p | p.1.1 + p.1.2 + p.2 ≤ 1} := by
    ext p; simp [D, and_assoc]
  rw [hD]
  exact ((h1.inter h2).inter h3).inter h4

private lemma D_compact : IsCompact D := by
  let K : Set ((ℝ × ℝ) × ℝ) := (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) ×ˢ Icc (0:ℝ) 1
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  refine IsCompact.of_isClosed_subset hK D_closed ?_
  intro p hp
  obtain ⟨hx, hy, hz, hsum⟩ := hp
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact ⟨hx, by linarith⟩
  · exact ⟨hy, by linarith⟩
  · exact ⟨hz, by linarith⟩

private lemma C2_closed : IsClosed C2 := by
  have h1 : IsClosed {q : ℝ × ℝ | 0 ≤ q.1} := by
    simpa using (isClosed_le (f := fun _ : ℝ × ℝ => (0:ℝ))
      (g := fun q : ℝ × ℝ => q.1) continuous_const (by fun_prop))
  have h2 : IsClosed {q : ℝ × ℝ | 0 ≤ q.2} := by
    simpa using (isClosed_le (f := fun _ : ℝ × ℝ => (0:ℝ))
      (g := fun q : ℝ × ℝ => q.2) continuous_const (by fun_prop))
  have h3 : IsClosed {q : ℝ × ℝ | q.1 + q.2 ≤ 1} := by
    simpa using (isClosed_le (f := fun q : ℝ × ℝ => q.1 + q.2)
      (g := fun _ : ℝ × ℝ => (1:ℝ)) (by fun_prop) continuous_const)
  have hC : C2 = {q : ℝ × ℝ | 0 ≤ q.1} ∩ {q | 0 ≤ q.2} ∩ {q | q.1 + q.2 ≤ 1} := by
    ext q; simp [C2, and_assoc]
  rw [hC]
  exact (h1.inter h2).inter h3

private lemma C2_compact : IsCompact C2 := by
  let K : Set (ℝ × ℝ) := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  refine IsCompact.of_isClosed_subset hK C2_closed ?_
  intro q hq
  obtain ⟨hx, hy, hsum⟩ := hq
  refine ⟨⟨hx, by linarith⟩, ⟨hy, by linarith⟩⟩

private lemma integrand_continuousOn : ContinuousOn integrand D := by
  unfold integrand
  have hden : Continuous (fun p : (ℝ × ℝ) × ℝ => 2 + p.1.1 + p.1.2) := by fun_prop
  have hden2 : Continuous (fun p : (ℝ × ℝ) × ℝ => (2 + p.1.1 + p.1.2) ^ 2) :=
    hden.pow 2
  refine (continuousOn_const : ContinuousOn (fun _ : (ℝ × ℝ) × ℝ => (1:ℝ)) D).div
    hden2.continuousOn ?_
  intro p hp
  obtain ⟨hx, hy, hz, hsum⟩ := hp
  have hpos : 0 < 2 + p.1.1 + p.1.2 := by linarith
  positivity

private lemma integrand_integrable : IntegrableOn integrand D (volume : Measure ((ℝ × ℝ) × ℝ)) :=
  integrand_continuousOn.integrableOn_compact D_compact

private lemma setIntegral_slice
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set (α × β)} (hs : MeasurableSet s) {f : α × β → E}
    (hf : IntegrableOn f s (μ.prod ν)) :
    ∫ z in s, f z ∂(μ.prod ν) =
      ∫ x, ∫ y in {y | (x, y) ∈ s}, f (x, y) ∂ν ∂μ := by
  calc
    ∫ z in s, f z ∂(μ.prod ν) = ∫ z, s.indicator f z ∂(μ.prod ν) :=
      (MeasureTheory.integral_indicator hs).symm
    _ = ∫ x, ∫ y, s.indicator f (x, y) ∂ν ∂μ :=
      MeasureTheory.integral_prod (s.indicator f)
        ((MeasureTheory.integrable_indicator_iff hs).mpr hf)
    _ = ∫ x, ∫ y in {y | (x, y) ∈ s}, f (x, y) ∂ν ∂μ := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards with x
      have hslice : MeasurableSet {y : β | (x, y) ∈ s} :=
        hs.preimage (measurable_prodMk_left (x := x))
      have hfun : (fun y : β => s.indicator f (x, y)) =
          {y | (x, y) ∈ s}.indicator (fun y => f (x, y)) := by
        ext y
        by_cases h : (x, y) ∈ s <;> simp [Set.indicator, h]
      rw [hfun]
      exact MeasureTheory.integral_indicator hslice

private noncomputable def hfun (q : ℝ × ℝ) : ℝ :=
  (1 - q.1 - q.2) / (2 + q.1 + q.2) ^ 2

private lemma reduce_D_to_C :
    ∫ p in D, integrand p =
      ∫ q in C2, hfun q := by
  change ∫ p in D, integrand p ∂((volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ)) =
    ∫ q in C2, hfun q ∂((volume : Measure ℝ).prod (volume : Measure ℝ))
  have hDmeas : MeasurableSet D := D_closed.measurableSet
  have hstep1 := setIntegral_slice (μ := (volume : Measure (ℝ × ℝ))) (ν := (volume : Measure ℝ))
    (s := D) hDmeas (f := integrand) integrand_integrable
  rw [hstep1]
  have hCmeas : MeasurableSet C2 := C2_closed.measurableSet
  conv_rhs => rw [← MeasureTheory.integral_indicator hCmeas (f := hfun)
    (μ := (volume : Measure ℝ).prod (volume : Measure ℝ))]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with q
  by_cases hq : q ∈ C2
  · have hslice_eq : {z : ℝ | (q, z) ∈ D} = Icc 0 (1 - q.1 - q.2) := by
      ext z
      simp only [D, mem_ofPred_eq, mem_Icc]
      constructor
      · intro hz
        obtain ⟨_, _, hz0, hsum⟩ := hz
        exact ⟨hz0, by linarith [hq.1, hq.2.1, hsum]⟩
      · intro hz
        exact ⟨hq.1, hq.2.1, hz.1, by linarith [hz.2]⟩
    have hle : 0 ≤ 1 - q.1 - q.2 := by linarith [hq.2.2]
    have hval : ∫ z in {z : ℝ | (q, z) ∈ D}, integrand (q, z)
        = ∫ z in (0 : ℝ)..(1 - q.1 - q.2), integrand (q, z) := by
      rw [hslice_eq, MeasureTheory.integral_Icc_eq_integral_Ioc]
      exact (intervalIntegral.integral_of_le hle).symm
    rw [hval]
    have hcongr : ∫ z in (0 : ℝ)..(1 - q.1 - q.2), integrand (q, z)
        = ∫ z in (0 : ℝ)..(1 - q.1 - q.2), (fun _ : ℝ => 1 / (2 + q.1 + q.2) ^ 2) z := by
      apply intervalIntegral.integral_congr
      intro z _
      rfl
    rw [hcongr, intervalIntegral.integral_const]
    simp only [smul_eq_mul, sub_zero, Set.indicator_of_mem hq]
    unfold hfun
    field_simp
  · have hslice_eq : {z : ℝ | (q, z) ∈ D} = ∅ := by
      ext z
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hz
      apply hq
      obtain ⟨hx, hy, hz0, hsum⟩ := hz
      exact ⟨hx, hy, by linarith⟩
    rw [hslice_eq]
    simp [Set.indicator, hq]

private lemma reduce_C_to_iterated :
    ∫ q in C2, hfun q =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), hfun (x, y) := by
  have hCmeas : MeasurableSet C2 := C2_closed.measurableSet
  have hhcont : ContinuousOn hfun C2 := by
    unfold hfun
    have hnum : Continuous (fun q : ℝ × ℝ => 1 - q.1 - q.2) := by fun_prop
    have hden : Continuous (fun q : ℝ × ℝ => (2 + q.1 + q.2) ^ 2) := by fun_prop
    refine hnum.continuousOn.div hden.continuousOn ?_
    intro q hq
    have hpos : 0 < 2 + q.1 + q.2 := by linarith [hq.1, hq.2.1]
    positivity
  have hintC : IntegrableOn hfun C2 (volume : Measure (ℝ × ℝ)) :=
    hhcont.integrableOn_compact C2_compact
  change ∫ q in C2, hfun q ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) =
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), hfun (x, y)
  have hstep2 := setIntegral_slice (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (s := C2) hCmeas (f := hfun) hintC
  rw [hstep2]
  -- rewrite outer integral as interval integral over 0..1
  have hpoint : ∀ x : ℝ,
      ∫ y in {y | (x, y) ∈ C2}, hfun (x, y) =
        (Icc (0 : ℝ) 1).indicator (fun x : ℝ => ∫ y in (0 : ℝ)..(1 - x), hfun (x, y)) x := by
    intro x
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
      have hslice_eq : {y : ℝ | (x, y) ∈ C2} = Icc 0 (1 - x) := by
        ext y
        simp only [C2, mem_ofPred_eq, mem_Icc]
        constructor
        · intro hy
          obtain ⟨_, hy0, hsum⟩ := hy
          exact ⟨hy0, by linarith⟩
        · intro hy
          exact ⟨hx.1, hy.1, by linarith [hy.2]⟩
      have hle : 0 ≤ 1 - x := by linarith [hx.2]
      rw [hslice_eq, MeasureTheory.integral_Icc_eq_integral_Ioc]
      exact (intervalIntegral.integral_of_le hle).symm
    · rw [Set.indicator_of_notMem hx]
      have hslice_eq : {y : ℝ | (x, y) ∈ C2} = ∅ := by
        ext y
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro hy
        apply hx
        obtain ⟨hx0, hy0, hsum⟩ := hy
        exact ⟨hx0, by linarith⟩
      rw [hslice_eq]
      simp
  calc
    ∫ x : ℝ, ∫ y in {y | (x, y) ∈ C2}, hfun (x, y)
        = ∫ x : ℝ, (Icc (0 : ℝ) 1).indicator
            (fun x : ℝ => ∫ y in (0 : ℝ)..(1 - x), hfun (x, y)) x := by
          apply MeasureTheory.integral_congr_ae
          filter_upwards with x
          exact hpoint x
    _ = ∫ x in Icc (0 : ℝ) 1, ∫ y in (0 : ℝ)..(1 - x), hfun (x, y) := by
          rw [MeasureTheory.integral_indicator measurableSet_Icc]
    _ = ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), hfun (x, y) := by
          rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]

private noncomputable def Gy (x y : ℝ) : ℝ :=
  -3 / (2 + x + y) - Real.log (2 + x + y)

private lemma hasDerivAt_Gy (x y : ℝ) (hpos : 0 < 2 + x + y) :
    HasDerivAt (fun t : ℝ => Gy x t) ((1 - x - y) / (2 + x + y) ^ 2) y := by
  have hline : HasDerivAt (fun t : ℝ => 2 + x + t) 1 y := by
    simpa using (hasDerivAt_id y).const_add (2 + x)
  have hfrac : HasDerivAt (fun t : ℝ => (-3) / (2 + x + t)) (3 / (2 + x + y) ^ 2) y := by
    have hc : HasDerivAt (fun _ : ℝ => (-3 : ℝ)) 0 y := hasDerivAt_const y (-3)
    have h := hc.div hline hpos.ne'
    convert h using 1
    field_simp [hpos.ne']
    ring
  have hlog : HasDerivAt (fun t : ℝ => Real.log (2 + x + t)) ((2 + x + y)⁻¹) y := by
    simpa [one_div] using hline.log hpos.ne'
  have h := hfrac.sub hlog
  have hfun : (fun t : ℝ => Gy x t) =
      fun t : ℝ => (-3) / (2 + x + t) - Real.log (2 + x + t) := by
    ext t; rfl
  rw [hfun]
  convert h using 1
  field_simp [hpos.ne']
  ring

private lemma inner_eval (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ y in (0 : ℝ)..(1 - x), hfun (x, y) =
      3 / (x + 2) - 1 - Real.log 3 + Real.log (x + 2) := by
  have hle : (0 : ℝ) ≤ 1 - x := by linarith [hx.2]
  have hderiv : ∀ y ∈ uIcc (0 : ℝ) (1 - x),
      HasDerivAt (fun t : ℝ => Gy x t) (hfun (x, y)) y := by
    intro y hy
    rw [uIcc_of_le hle] at hy
    have hpos : 0 < 2 + x + y := by linarith [hx.1, hy.1]
    have h := hasDerivAt_Gy x y hpos
    convert h using 1
    unfold hfun
    ring
  have hcont : ContinuousOn (fun y : ℝ => hfun (x, y)) (uIcc (0 : ℝ) (1 - x)) := by
    unfold hfun
    have hnum : Continuous (fun y : ℝ => 1 - x - y) := by fun_prop
    have hden : Continuous (fun y : ℝ => (2 + x + y) ^ 2) := by fun_prop
    have hne : ∀ y ∈ uIcc (0 : ℝ) (1 - x), (2 + x + y) ^ 2 ≠ 0 := by
      intro y hy
      rw [uIcc_of_le hle] at hy
      have hpos : 0 < 2 + x + y := by linarith [hx.1, hy.1]
      positivity
    exact hnum.continuousOn.div hden.continuousOn hne
  calc
    ∫ y in (0 : ℝ)..(1 - x), hfun (x, y)
        = Gy x (1 - x) - Gy x 0 :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    _ = 3 / (x + 2) - 1 - Real.log 3 + Real.log (x + 2) := by
      unfold Gy
      have h1 : 2 + x + (1 - x) = 3 := by ring
      have h2 : 2 + x + 0 = x + 2 := by ring
      have hx2 : 2 + x ≠ 0 := by linarith [hx.1]
      rw [h1, h2]
      have h33 : (-3 : ℝ) / 3 = -1 := by norm_num
      rw [h33]
      field_simp [hx2]
      ring

private noncomputable def Fx (x : ℝ) : ℝ :=
  (x + 5) * Real.log (x + 2) - x * Real.log 3 - 2 * x - 2

private lemma hasDerivAt_Fx (x : ℝ) (hx : 0 < x + 2) :
    HasDerivAt Fx (3 / (x + 2) - 1 - Real.log 3 + Real.log (x + 2)) x := by
  have hline : HasDerivAt (fun t : ℝ => t + 2) 1 x := by
    simpa using (hasDerivAt_id x).add_const 2
  have hline5 : HasDerivAt (fun t : ℝ => t + 5) 1 x := by
    simpa using (hasDerivAt_id x).add_const 5
  have hlog : HasDerivAt (fun t : ℝ => Real.log (t + 2)) ((x + 2)⁻¹) x := by
    simpa [one_div] using hline.log hx.ne'
  have hprod : HasDerivAt (fun t : ℝ => (t + 5) * Real.log (t + 2))
      (1 * Real.log (x + 2) + (x + 5) * (x + 2)⁻¹) x := hline5.mul hlog
  have hlin : HasDerivAt (fun t : ℝ => t * Real.log 3 + 2 * t + 2)
      (Real.log 3 + 2) x := by
    have h1 : HasDerivAt (fun t : ℝ => t * Real.log 3) (Real.log 3) x := by
      simpa using (hasDerivAt_id x).mul_const (Real.log 3)
    have h2 : HasDerivAt (fun t : ℝ => 2 * t + 2) 2 x := by
      have h := (hasDerivAt_id x).const_mul 2
      simpa using h.add_const 2
    have hsum := h1.add h2
    have hfun : (fun t : ℝ => t * Real.log 3 + 2 * t + 2) =
        (fun t : ℝ => t * Real.log 3) + (fun t : ℝ => 2 * t + 2) := by
      ext t; simp [Pi.add_apply, add_assoc]
    rw [hfun]
    convert hsum using 1
  have h := hprod.sub hlin
  have hfun : Fx = fun t : ℝ => (t + 5) * Real.log (t + 2) - (t * Real.log 3 + 2 * t + 2) := by
    ext t; unfold Fx; ring
  rw [hfun]
  convert h using 1
  field_simp [hx.ne']
  ring

private lemma outer_eval :
    ∫ x in (0 : ℝ)..1, (3 / (x + 2) - 1 - Real.log 3 + Real.log (x + 2)) =
      5 * Real.log (3 / 2) - 2 := by
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt Fx (3 / (x + 2) - 1 - Real.log 3 + Real.log (x + 2)) x := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    exact hasDerivAt_Fx x (by linarith [hx.1])
  have hcont : ContinuousOn (fun x : ℝ => 3 / (x + 2) - 1 - Real.log 3 + Real.log (x + 2))
      (uIcc (0 : ℝ) 1) := by
    have hden : ContinuousOn (fun x : ℝ => x + 2) (uIcc (0 : ℝ) 1) := by fun_prop
    have hne : ∀ x ∈ uIcc (0 : ℝ) 1, x + 2 ≠ 0 := by
      intro x hx
      rw [uIcc_of_le zero_le_one] at hx
      linarith [hx.1]
    have h1 : ContinuousOn (fun x : ℝ => 3 / (x + 2)) (uIcc (0 : ℝ) 1) :=
      continuousOn_const.div hden hne
    have h2 : ContinuousOn (fun x : ℝ => Real.log (x + 2)) (uIcc (0 : ℝ) 1) :=
      hden.log hne
    exact ((h1.sub continuousOn_const).sub continuousOn_const).add h2
  calc
    ∫ x in (0 : ℝ)..1, (3 / (x + 2) - 1 - Real.log 3 + Real.log (x + 2))
        = Fx 1 - Fx 0 :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    _ = 5 * Real.log (3 / 2) - 2 := by
      unfold Fx
      norm_num
      rw [Real.log_div (by norm_num : (3:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]
      ring

private lemma iterated_eval :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), hfun (x, y)) =
      5 * Real.log (3 / 2) - 2 := by
  have hcongr : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), hfun (x, y)) =
      ∫ x in (0 : ℝ)..1, (3 / (x + 2) - 1 - Real.log 3 + Real.log (x + 2)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    exact inner_eval x hx
  rw [hcongr, outer_eval]

/-- 第 2 题：三重积分 $\iiint_D \frac{dx\,dy\,dz}{(2+x+y)^2}=5\ln\frac32-2$。 -/
theorem p2 : p2_stmt := by
  calc
    ∫ p in D, integrand p = ∫ q in C2, hfun q := reduce_D_to_C
    _ = ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), hfun (x, y) := reduce_C_to_iterated
    _ = 5 * Real.log (3 / 2) - 2 := iterated_eval

end

end awesome_exams.ma102a.final.y2024_spring.p2
