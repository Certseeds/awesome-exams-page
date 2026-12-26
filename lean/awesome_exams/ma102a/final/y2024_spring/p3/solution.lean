module

public import awesome_exams.ma102a.final.y2024_spring.p3.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Topology.TietzeExtension
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.final.y2024_spring.p3

open MeasureTheory Set Filter
open scoped Topology Interval

public section

private def C2 : Set (ℝ × ℝ) :=
  {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1}

private lemma region32_closed : IsClosed region32 := by
  have h1 : IsClosed {p : (ℝ × ℝ) × ℝ | 0 ≤ p.1.1} := by
    simpa using (isClosed_le (f := fun _ : (ℝ × ℝ) × ℝ => (0:ℝ))
      (g := fun p : (ℝ × ℝ) × ℝ => p.1.1) continuous_const (by fun_prop))
  have h2 : IsClosed {p : (ℝ × ℝ) × ℝ | p.1.1 ≤ 1} := by
    simpa using (isClosed_le (f := fun p : (ℝ × ℝ) × ℝ => p.1.1)
      (g := fun _ : (ℝ × ℝ) × ℝ => (1:ℝ)) (by fun_prop) continuous_const)
  have h3 : IsClosed {p : (ℝ × ℝ) × ℝ | 0 ≤ p.1.2} := by
    simpa using (isClosed_le (f := fun _ : (ℝ × ℝ) × ℝ => (0:ℝ))
      (g := fun p : (ℝ × ℝ) × ℝ => p.1.2) continuous_const (by fun_prop))
  have h4 : IsClosed {p : (ℝ × ℝ) × ℝ | p.1.2 ≤ 1 - p.1.1} := by
    simpa using (isClosed_le (f := fun p : (ℝ × ℝ) × ℝ => p.1.2)
      (g := fun p : (ℝ × ℝ) × ℝ => 1 - p.1.1) (by fun_prop) (by fun_prop))
  have h5 : IsClosed {p : (ℝ × ℝ) × ℝ | 0 ≤ p.2} := by
    simpa using (isClosed_le (f := fun _ : (ℝ × ℝ) × ℝ => (0:ℝ))
      (g := fun p : (ℝ × ℝ) × ℝ => p.2) continuous_const (by fun_prop))
  have h6 : IsClosed {p : (ℝ × ℝ) × ℝ | p.2 ≤ p.1.1 + p.1.2} := by
    simpa using (isClosed_le (f := fun p : (ℝ × ℝ) × ℝ => p.2)
      (g := fun p : (ℝ × ℝ) × ℝ => p.1.1 + p.1.2) (by fun_prop) (by fun_prop))
  have hR : region32 = {p : (ℝ × ℝ) × ℝ | 0 ≤ p.1.1} ∩ {p | p.1.1 ≤ 1} ∩
      {p | 0 ≤ p.1.2} ∩ {p | p.1.2 ≤ 1 - p.1.1} ∩
      {p | 0 ≤ p.2} ∩ {p | p.2 ≤ p.1.1 + p.1.2} := by
    ext p; simp [region32, and_assoc]
  rw [hR]
  exact ((((h1.inter h2).inter h3).inter h4).inter h5).inter h6

private lemma region32_subset :
    region32 ⊆ ((Icc (0:ℝ) 1) ×ˢ (Icc (0:ℝ) 1)) ×ˢ (Icc (0:ℝ) 1) := by
  intro p hp
  obtain ⟨hx0, hx1, hy0, hy1, hz0, hz2⟩ := hp
  refine ⟨⟨⟨hx0, hx1⟩, ⟨hy0, ?_⟩⟩, ⟨hz0, ?_⟩⟩
  · linarith
  · linarith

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

private lemma integral_indicator_slice
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure β}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set (α × β)} (hs : MeasurableSet s) (f : α × β → E) (x : α) :
    ∫ y, s.indicator f (x, y) ∂ν =
      ∫ y in {y | (x, y) ∈ s}, f (x, y) ∂ν := by
  have hslice : MeasurableSet {y : β | (x, y) ∈ s} :=
    hs.preimage (measurable_prodMk_left (x := x))
  have hfun : (fun y : β => s.indicator f (x, y)) =
      {y | (x, y) ∈ s}.indicator (fun y => f (x, y)) := by
    ext y
    by_cases h : (x, y) ∈ s <;> simp [Set.indicator, h]
  rw [hfun, MeasureTheory.integral_indicator hslice]

private lemma integral_indicator_slice_symm
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set (α × β)} (hs : MeasurableSet s) (f : α × β → E) (y : β) :
    ∫ x, s.indicator f (x, y) ∂μ =
      ∫ x in {x | (x, y) ∈ s}, f (x, y) ∂μ := by
  have hslice : MeasurableSet {x : α | (x, y) ∈ s} :=
    hs.preimage (measurable_prodMk_right (y := y))
  have hfun : (fun x : α => s.indicator f (x, y)) =
      {x | (x, y) ∈ s}.indicator (fun x => f (x, y)) := by
    ext x
    by_cases h : (x, y) ∈ s <;> simp [Set.indicator, h]
  rw [hfun, MeasureTheory.integral_indicator hslice]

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
      exact integral_indicator_slice hs f x

private lemma setIntegral_slice_symm
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set (α × β)} (hs : MeasurableSet s) {f : α × β → E}
    (hf : IntegrableOn f s (μ.prod ν)) :
    ∫ z in s, f z ∂(μ.prod ν) =
      ∫ y, ∫ x in {x | (x, y) ∈ s}, f (x, y) ∂μ ∂ν := by
  calc
    ∫ z in s, f z ∂(μ.prod ν) = ∫ z, s.indicator f z ∂(μ.prod ν) :=
      (MeasureTheory.integral_indicator hs).symm
    _ = ∫ y, ∫ x, s.indicator f (x, y) ∂μ ∂ν :=
      MeasureTheory.integral_prod_symm (s.indicator f)
        ((MeasureTheory.integrable_indicator_iff hs).mpr hf)
    _ = ∫ y, ∫ x in {x | (x, y) ∈ s}, f (x, y) ∂μ ∂ν := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards with y
      exact integral_indicator_slice_symm hs f y

private lemma interval_to_set_Icc (g : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    ∫ y in a..b, g y = ∫ y in Icc a b, g y := by
  rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc]

private lemma setIntegral_singleton_eq_zero {α : Type*} [MeasurableSpace α]
    [TopologicalSpace α] {μ : Measure α} [NullSingletonClass μ]
    (f : α → ℝ) (a : α) : ∫ x in ({a} : Set α), f x ∂μ = 0 := by
  rw [MeasureTheory.setIntegral_congr_set (t := (∅ : Set α)) ?_, MeasureTheory.setIntegral_empty]
  rw [MeasureTheory.ae_eq_empty]
  exact MeasureTheory.NullSingletonClass.measure_singleton a

private lemma ae_ne_zero_real : ∀ᵐ x : ℝ ∂(volume : Measure ℝ), x ≠ 0 := by
  rw [MeasureTheory.ae_iff]
  simp

private lemma region31_closed : IsClosed region31 := by
  have h1 : IsClosed {p : ℝ × ℝ | 1 ≤ p.1} := by
    simpa using (isClosed_le (f := fun _ : ℝ × ℝ => (1:ℝ))
      (g := fun p : ℝ × ℝ => p.1) continuous_const (by fun_prop))
  have h2 : IsClosed {p : ℝ × ℝ | p.1 ≤ 2} := by
    simpa using (isClosed_le (f := fun p : ℝ × ℝ => p.1)
      (g := fun _ : ℝ × ℝ => (2:ℝ)) (by fun_prop) continuous_const)
  have h3 : IsClosed {p : ℝ × ℝ | 2 - p.1 ≤ p.2} := by
    simpa using (isClosed_le (f := fun p : ℝ × ℝ => 2 - p.1)
      (g := fun p : ℝ × ℝ => p.2) (by fun_prop) (by fun_prop))
  have h4 : IsClosed {p : ℝ × ℝ | p.2 ≤ Real.sqrt (2 * p.1 - 1)} := by
    have hcont : Continuous (fun p : ℝ × ℝ => Real.sqrt (2 * p.1 - 1)) := by
      have h : Continuous (fun p : ℝ × ℝ => 2 * p.1 - 1) := by fun_prop
      exact Real.continuous_sqrt.comp h
    simpa using (isClosed_le (f := fun p : ℝ × ℝ => p.2)
      (g := fun p : ℝ × ℝ => Real.sqrt (2 * p.1 - 1)) (by fun_prop) hcont)
  have hR : region31 = {p : ℝ × ℝ | 1 ≤ p.1} ∩ {p | p.1 ≤ 2} ∩
      {p | 2 - p.1 ≤ p.2} ∩ {p | p.2 ≤ Real.sqrt (2 * p.1 - 1)} := by
    ext p; simp [region31, and_assoc]
  rw [hR]
  exact ((h1.inter h2).inter h3).inter h4

private lemma region31_subset : region31 ⊆ Icc (1:ℝ) 2 ×ˢ Icc (0:ℝ) (Real.sqrt 3) := by
  intro p hp
  obtain ⟨hx1, hx2, hy1, hy2⟩ := hp
  refine ⟨⟨hx1, hx2⟩, ⟨by linarith, ?_⟩⟩
  have h1 : (0:ℝ) ≤ 2 * p.1 - 1 := by linarith
  have h2 : 2 * p.1 - 1 ≤ 3 := by linarith
  exact hy2.trans (Real.sqrt_le_sqrt h2)

private lemma sqrt_lower_le {x : ℝ} (hx1 : 1 ≤ x) (_hx2 : x ≤ 2) :
    2 - x ≤ Real.sqrt (2 * x - 1) := by
  have h1 : (1 : ℝ) ≤ Real.sqrt (2 * x - 1) := by
    rw [Real.one_le_sqrt]
    linarith
  linarith

private lemma sliceX_eq {x : ℝ} (hx : x ∈ Icc (1 : ℝ) 2) :
    {y : ℝ | (x, y) ∈ region31} = Icc (2 - x) (Real.sqrt (2 * x - 1)) := by
  ext y
  simp only [region31, mem_ofPred_eq, mem_Icc]
  constructor
  · intro h
    exact ⟨h.2.2.1, h.2.2.2⟩
  · intro h
    exact ⟨hx.1, hx.2, h.1, h.2⟩

private lemma sliceY_eq0 {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    {x : ℝ | (x, y) ∈ region31} = Icc (2 - y) 2 := by
  ext x
  simp only [region31, mem_ofPred_eq, mem_Icc]
  constructor
  · intro h
    refine ⟨?_, h.2.1⟩
    linarith [h.2.2.1]
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · linarith [hy.2]
    · exact h.2
    · linarith [h.1]
    · have hy0 : 0 ≤ y := hy.1
      have hx0 : 0 ≤ 2 * x - 1 := by linarith [h.1, hy.2]
      rw [Real.le_sqrt hy0 hx0]
      have hxlo : 2 - y ≤ x := h.1
      have hprod : 0 ≤ (1 - y) * (y + 3) :=
        mul_nonneg (by linarith [hy.2]) (by linarith [hy.1])
      nlinarith [hy.1, hy.2, hxlo, hprod]

private lemma sliceY_eq1 {y : ℝ} (hy : y ∈ Icc (1 : ℝ) (Real.sqrt 3)) :
    {x : ℝ | (x, y) ∈ region31} = Icc ((y ^ 2 + 1) / 2) 2 := by
  have hy3 : y ^ 2 ≤ 3 := by
    have hy0 : 0 ≤ y := by linarith [hy.1]
    exact (Real.le_sqrt hy0 (by norm_num : (0:ℝ) ≤ 3)).mp hy.2
  ext x
  simp only [region31, mem_ofPred_eq, mem_Icc]
  constructor
  · intro h
    refine ⟨?_, h.2.1⟩
    have hy0 : 0 ≤ y := by linarith [hy.1]
    have hx0 : 0 ≤ 2 * x - 1 := by linarith [h.1]
    have hsq : y ^ 2 ≤ 2 * x - 1 := (Real.le_sqrt hy0 hx0).mp h.2.2.2
    linarith
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · nlinarith [hy.1]
    · exact h.2
    · nlinarith [hy.1, h.1]
    · have hy0 : 0 ≤ y := by linarith [hy.1]
      have hy_sq : 1 ≤ y ^ 2 := by nlinarith [hy.1]
      have hx0 : 0 ≤ 2 * x - 1 := by nlinarith [hy_sq, h.1]
      rw [Real.le_sqrt hy0 hx0]
      nlinarith [h.1]
private lemma p31_aux (f : ℝ → ℝ → ℝ)
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) :
    (∫ x in (1 : ℝ)..2, ∫ y in (2 - x)..Real.sqrt (2 * x - 1), f x y) =
      (∫ y in (0 : ℝ)..1, ∫ x in (2 - y)..2, f x y)
        + (∫ y in (1 : ℝ)..Real.sqrt 3, ∫ x in ((y ^ 2 + 1) / 2)..2, f x y) := by
  let F : ℝ × ℝ → ℝ := fun p => f p.1 p.2
  have hRmeas : MeasurableSet region31 := region31_closed.measurableSet
  have hK : IsCompact (Icc (1:ℝ) 2 ×ˢ Icc (0:ℝ) (Real.sqrt 3)) :=
    isCompact_Icc.prod isCompact_Icc
  have hIntK : IntegrableOn F (Icc (1:ℝ) 2 ×ˢ Icc (0:ℝ) (Real.sqrt 3)) (volume : Measure (ℝ × ℝ)) :=
    (hf.continuousOn.mono (subset_univ _)).integrableOn_compact hK
  have hIntR : IntegrableOn F region31 (volume : Measure (ℝ × ℝ)) :=
    hIntK.mono_set region31_subset
  have hsliceX := setIntegral_slice (μ := volume) (ν := volume) hRmeas (f := F) hIntR
  have hsliceY := setIntegral_slice_symm (μ := volume) (ν := volume) hRmeas (f := F) hIntR
  -- 导数/可积性：外层切片积分可积
  have hfi : Integrable (region31.indicator F) (volume : Measure (ℝ × ℝ)) :=
    (MeasureTheory.integrable_indicator_iff hRmeas).mpr hIntR
  have hGxInt : Integrable (fun x : ℝ => ∫ y in {y | (x, y) ∈ region31}, F (x, y)) volume := by
    have h := hfi.integral_prod_left
    refine h.congr ?_
    filter_upwards with x
    exact integral_indicator_slice hRmeas F x
  have hGyInt : Integrable (fun y : ℝ => ∫ x in {x | (x, y) ∈ region31}, F (x, y)) volume := by
    have h := hfi.integral_prod_right
    refine h.congr ?_
    filter_upwards with y
    exact integral_indicator_slice_symm hRmeas F y
  -- 左端化为 $\int_{Ioc(1,2)} G_x$
  have hGx_zero : ∀ x : ℝ, x ∉ Ioc (1 : ℝ) 2 →
      (∫ y in {y | (x, y) ∈ region31}, F (x, y)) = 0 := by
    intro x hx
    by_cases hx1 : x = 1
    · subst x
      have hsingle : {y : ℝ | (1, y) ∈ region31} = {1} := by
        ext y
        constructor
        · intro hy
          simp only [region31, mem_ofPred_eq] at hy
          obtain ⟨_, _, hy1, hy2⟩ := hy
          simp only [mem_singleton_iff]
          have hy2' : y ≤ 1 := by
            have hsq : 2 * (1 : ℝ) - 1 = 1 := by norm_num
            rw [hsq, Real.sqrt_one] at hy2
            exact hy2
          linarith
        · intro hy
          simp only [mem_singleton_iff] at hy
          subst y
          norm_num [region31]
      rw [hsingle]
      exact setIntegral_singleton_eq_zero _ 1
    · have hnotIcc : x ∉ Icc (1 : ℝ) 2 := by
        intro hxI
        apply hx
        refine ⟨?_, hxI.2⟩
        by_contra hle
        have hxle : x ≤ 1 := le_of_not_gt hle
        have hxge : 1 ≤ x := hxI.1
        exact hx1 (le_antisymm hxle hxge)
      have hempty : {y : ℝ | (x, y) ∈ region31} = ∅ := by
        ext y
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro h
        exact hnotIcc ⟨h.1, h.2.1⟩
      rw [hempty, MeasureTheory.setIntegral_empty]
  have hLHSrewrite :
      (∫ x in (1 : ℝ)..2, ∫ y in (2 - x)..Real.sqrt (2 * x - 1), f x y)
        = ∫ x in Ioc (1 : ℝ) 2, ∫ y in {y | (x, y) ∈ region31}, F (x, y) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    have hxIcc : x ∈ Icc (1 : ℝ) 2 := ⟨le_of_lt hx.1, hx.2⟩
    have hle : 2 - x ≤ Real.sqrt (2 * x - 1) := sqrt_lower_le hxIcc.1 hxIcc.2
    calc
      ∫ y in (2 - x)..Real.sqrt (2 * x - 1), f x y
          = ∫ y in Icc (2 - x) (Real.sqrt (2 * x - 1)), f x y :=
            interval_to_set_Icc (fun y => f x y) hle
      _ = ∫ y in {y | (x, y) ∈ region31}, F (x, y) := by
            rw [sliceX_eq hxIcc]
  have hLHS : (∫ x in (1 : ℝ)..2, ∫ y in (2 - x)..Real.sqrt (2 * x - 1), f x y)
      = ∫ z in region31, F z := by
    calc
      (∫ x in (1 : ℝ)..2, ∫ y in (2 - x)..Real.sqrt (2 * x - 1), f x y)
          = ∫ x in Ioc (1 : ℝ) 2, ∫ y in {y | (x, y) ∈ region31}, F (x, y) := hLHSrewrite
      _ = ∫ x : ℝ, ∫ y in {y | (x, y) ∈ region31}, F (x, y) :=
            MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hGx_zero
      _ = ∫ z in region31, F z := hsliceX.symm
  -- 右端两段化为 $\int_{Ioc(0,1)} G_y$ 与 $\int_{Ioc(1,\sqrt3)} G_y$
  have hRHS1 :
      (∫ y in (0 : ℝ)..1, ∫ x in (2 - y)..2, f x y)
        = ∫ y in Ioc (0 : ℝ) 1, ∫ x in {x | (x, y) ∈ region31}, F (x, y) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro y hy
    have hyIcc : y ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt hy.1, hy.2⟩
    have hle : 2 - y ≤ 2 := by linarith [hy.1]
    calc
      ∫ x in (2 - y)..2, f x y
          = ∫ x in Icc (2 - y) 2, f x y :=
            interval_to_set_Icc (fun x => f x y) hle
      _ = ∫ x in {x | (x, y) ∈ region31}, F (x, y) := by
            rw [sliceY_eq0 hyIcc]
  have hRHS2 :
      (∫ y in (1 : ℝ)..Real.sqrt 3, ∫ x in ((y ^ 2 + 1) / 2)..2, f x y)
        = ∫ y in Ioc (1 : ℝ) (Real.sqrt 3), ∫ x in {x | (x, y) ∈ region31}, F (x, y) := by
    have h13 : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [Real.one_le_sqrt]; norm_num
    rw [intervalIntegral.integral_of_le h13]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro y hy
    have hyIcc : y ∈ Icc (1 : ℝ) (Real.sqrt 3) := ⟨le_of_lt hy.1, hy.2⟩
    have hy3 : y ^ 2 ≤ 3 := by
      have hy0 : 0 ≤ y := by linarith [hyIcc.1]
      exact (Real.le_sqrt hy0 (by norm_num : (0:ℝ) ≤ 3)).mp hyIcc.2
    have hle : (y ^ 2 + 1) / 2 ≤ 2 := by linarith
    calc
      ∫ x in ((y ^ 2 + 1) / 2)..2, f x y
          = ∫ x in Icc ((y ^ 2 + 1) / 2) 2, f x y :=
            interval_to_set_Icc (fun x => f x y) hle
      _ = ∫ x in {x | (x, y) ∈ region31}, F (x, y) := by
            rw [sliceY_eq1 hyIcc]
  -- 将两段合并回整个 $y$ 轴
  have hGy_zero_outside : ∀ y : ℝ, y ∉ Ioc (0 : ℝ) (Real.sqrt 3) →
      (∫ x in {x | (x, y) ∈ region31}, F (x, y)) = 0 := by
    intro y hy
    by_cases hy0 : y = 0
    · subst y
      have hsingle : {x : ℝ | (x, 0) ∈ region31} = {2} := by
        ext x
        simp only [region31, mem_ofPred_eq, mem_singleton_iff]
        constructor
        · intro h; linarith [h.1, h.2.1, h.2.2.1]
        · intro h; subst x; norm_num
      rw [hsingle]
      exact setIntegral_singleton_eq_zero _ 2
    · have hnotIcc : y ∉ Icc (0 : ℝ) (Real.sqrt 3) := by
        intro hyI
        apply hy
        constructor
        · by_contra hle
          have hyeq : y = 0 := le_antisymm (le_of_not_gt hle) hyI.1
          exact hy0 hyeq
        · exact hyI.2
      have hempty : {x : ℝ | (x, y) ∈ region31} = ∅ := by
        ext x
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro h
        apply hnotIcc
        refine ⟨?_, ?_⟩
        · have hx2 : x ≤ 2 := h.2.1
          linarith [h.2.2.1]
        · have hx1 : 1 ≤ x := h.1
          have hx2 : x ≤ 2 := h.2.1
          have h2x : 2 * x - 1 ≤ 3 := by linarith
          exact h.2.2.2.trans (Real.sqrt_le_sqrt h2x)
      rw [hempty, MeasureTheory.setIntegral_empty]
  have hGy_int1 : Integrable ((Ioc (0 : ℝ) 1).indicator
      (fun y : ℝ => ∫ x in {x | (x, y) ∈ region31}, F (x, y))) volume :=
    hGyInt.indicator measurableSet_Ioc
  have hGy_int2 : Integrable ((Ioc (1 : ℝ) (Real.sqrt 3)).indicator
      (fun y : ℝ => ∫ x in {x | (x, y) ∈ region31}, F (x, y))) volume :=
    hGyInt.indicator measurableSet_Ioc
  have hjoin :
      (∫ y in Ioc (0 : ℝ) 1, ∫ x in {x | (x, y) ∈ region31}, F (x, y))
        + (∫ y in Ioc (1 : ℝ) (Real.sqrt 3), ∫ x in {x | (x, y) ∈ region31}, F (x, y))
        = ∫ z in region31, F z := by
    have hI1 : (∫ y in Ioc (0 : ℝ) 1, ∫ x in {x | (x, y) ∈ region31}, F (x, y))
        = ∫ y, (Ioc (0 : ℝ) 1).indicator
            (fun y : ℝ => ∫ x in {x | (x, y) ∈ region31}, F (x, y)) y :=
      (MeasureTheory.integral_indicator measurableSet_Ioc).symm
    have hI2 : (∫ y in Ioc (1 : ℝ) (Real.sqrt 3), ∫ x in {x | (x, y) ∈ region31}, F (x, y))
        = ∫ y, (Ioc (1 : ℝ) (Real.sqrt 3)).indicator
            (fun y : ℝ => ∫ x in {x | (x, y) ∈ region31}, F (x, y)) y :=
      (MeasureTheory.integral_indicator measurableSet_Ioc).symm
    rw [hI1, hI2, ← MeasureTheory.integral_add hGy_int1 hGy_int2]
    have hpoint : ∀ y : ℝ,
        (Ioc (0 : ℝ) 1).indicator
            (fun y : ℝ => ∫ x in {x | (x, y) ∈ region31}, F (x, y)) y
          + (Ioc (1 : ℝ) (Real.sqrt 3)).indicator
            (fun y : ℝ => ∫ x in {x | (x, y) ∈ region31}, F (x, y)) y
          = ∫ x in {x | (x, y) ∈ region31}, F (x, y) := by
      intro y
      by_cases hy1 : y ∈ Ioc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hy1]
        have hy2 : y ∉ Ioc (1 : ℝ) (Real.sqrt 3) := by
          intro h2; exact absurd h2.1 (not_lt.mpr hy1.2)
        rw [Set.indicator_of_notMem hy2, add_zero]
      · by_cases hy2 : y ∈ Ioc (1 : ℝ) (Real.sqrt 3)
        · rw [Set.indicator_of_mem hy2]
          have hy1' : y ∉ Ioc (0 : ℝ) 1 := hy1
          rw [Set.indicator_of_notMem hy1', zero_add]
        · rw [Set.indicator_of_notMem hy1, Set.indicator_of_notMem hy2, zero_add]
          by_cases hmem : y ∈ Ioc (0 : ℝ) (Real.sqrt 3)
          · exfalso
            have hgt1 : (1 : ℝ) < y := by
              by_contra hle
              exact hy1 ⟨hmem.1, le_of_not_gt hle⟩
            exact hy2 ⟨hgt1, hmem.2⟩
          · exact (hGy_zero_outside y hmem).symm
    rw [MeasureTheory.integral_congr_ae (Eventually.of_forall hpoint)]
    exact hsliceY.symm
  rw [hLHS, hRHS1, hRHS2, hjoin]

private lemma slice_z_pair {q : ℝ × ℝ} (hq : q ∈ C2) :
    {z : ℝ | (q, z) ∈ region32} = Icc 0 (q.1 + q.2) := by
  obtain ⟨hx0, hy0, hsum⟩ := hq
  have hx1 : q.1 ≤ 1 := by linarith
  have hy1 : q.2 ≤ 1 - q.1 := by linarith
  ext z
  constructor
  · intro h
    simp only [region32, mem_ofPred_eq] at h
    obtain ⟨_, _, _, _, hz0, hz2⟩ := h
    exact ⟨hz0, hz2⟩
  · intro h
    rw [mem_Icc] at h
    simp only [region32, mem_ofPred_eq]
    exact ⟨hx0, hx1, hy0, hy1, h.1, h.2⟩

private lemma slice_z_pair_empty {q : ℝ × ℝ} (hq : q ∉ C2) :
    {z : ℝ | (q, z) ∈ region32} = ∅ := by
  ext z
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
  intro h
  apply hq
  simp only [region32, mem_ofPred_eq] at h
  obtain ⟨hx0, hx1, hy0, hy1, _⟩ := h
  exact ⟨hx0, hy0, by linarith⟩

private lemma slice_C_x {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    {y : ℝ | (x, y) ∈ C2} = Icc 0 (1 - x) := by
  obtain ⟨hx0, hx1⟩ := hx
  ext y
  constructor
  · intro h
    simp only [C2, mem_ofPred_eq] at h
    obtain ⟨_, hy0, hsum⟩ := h
    exact ⟨hy0, by linarith⟩
  · intro h
    rw [mem_Icc] at h
    simp only [C2, mem_ofPred_eq]
    exact ⟨hx0, h.1, by linarith [h.2]⟩

private lemma slice_C_x_empty {x : ℝ} (hx : x ∉ Icc (0 : ℝ) 1) :
    {y : ℝ | (x, y) ∈ C2} = ∅ := by
  ext y
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
  intro h
  apply hx
  simp only [C2, mem_ofPred_eq] at h
  obtain ⟨hx0, hy0, hsum⟩ := h
  exact ⟨hx0, by linarith⟩

private noncomputable def F32 (f : ℝ → ℝ → ℝ → ℝ) (p : (ℝ × ℝ) × ℝ) : ℝ :=
  f p.1.1 p.1.2 p.2

private noncomputable def H32 (f : ℝ → ℝ → ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..(q.1 + q.2), f q.1 q.2 z

private lemma p32_lhs_aux (f : ℝ → ℝ → ℝ → ℝ)
    (hf : Continuous (fun p : (ℝ × ℝ) × ℝ => f p.1.1 p.1.2 p.2)) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), ∫ z in (0 : ℝ)..(x + y), f x y z)
      = ∫ p in region32, F32 f p := by
  have hRmeas : MeasurableSet region32 := region32_closed.measurableSet
  let K : Set ((ℝ × ℝ) × ℝ) := ((Icc (0:ℝ) 1) ×ˢ (Icc (0:ℝ) 1)) ×ˢ (Icc (0:ℝ) 1)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have hIntK : IntegrableOn (F32 f) K (volume : Measure ((ℝ × ℝ) × ℝ)) :=
    (hf.continuousOn.mono (subset_univ _)).integrableOn_compact hK
  have hIntR : IntegrableOn (F32 f) region32 (volume : Measure ((ℝ × ℝ) × ℝ)) :=
    hIntK.mono_set region32_subset
  have hsliceZ := setIntegral_slice (μ := (volume : Measure (ℝ × ℝ))) (ν := (volume : Measure ℝ))
    hRmeas (f := F32 f) hIntR
  have hfi : Integrable (region32.indicator (F32 f)) (volume : Measure ((ℝ × ℝ) × ℝ)) :=
    (MeasureTheory.integrable_indicator_iff hRmeas).mpr hIntR
  have hZint : Integrable (fun q : ℝ × ℝ => ∫ z in {z | (q, z) ∈ region32}, F32 f (q, z))
      (volume : Measure (ℝ × ℝ)) := by
    have h := hfi.integral_prod_left
    refine h.congr ?_
    filter_upwards with q
    exact integral_indicator_slice hRmeas (F32 f) q
  have hCmeas : MeasurableSet C2 := C2_closed.measurableSet
  have hpointZ : ∀ q : ℝ × ℝ,
      (∫ z in {z | (q, z) ∈ region32}, F32 f (q, z))
        = C2.indicator (H32 f) q := by
    intro q
    by_cases hq : q ∈ C2
    · have hle : (0 : ℝ) ≤ q.1 + q.2 := by linarith [hq.1, hq.2.1]
      rw [slice_z_pair hq, Set.indicator_of_mem hq]
      have hfun : ∫ z in Icc (0 : ℝ) (q.1 + q.2), F32 f (q, z)
          = ∫ z in Icc (0 : ℝ) (q.1 + q.2), f q.1 q.2 z := by
        apply MeasureTheory.setIntegral_congr_fun measurableSet_Icc
        intro z _
        rfl
      rw [hfun, ← interval_to_set_Icc (fun z => f q.1 q.2 z) hle]
      rfl
    · have hempty := slice_z_pair_empty hq
      rw [hempty, MeasureTheory.setIntegral_empty, Set.indicator_of_notMem hq]
  have hCindint : Integrable (C2.indicator (H32 f)) (volume : Measure (ℝ × ℝ)) :=
    hZint.congr (Eventually.of_forall hpointZ)
  have hIntC_H : IntegrableOn (H32 f) C2 (volume : Measure (ℝ × ℝ)) :=
    (MeasureTheory.integrable_indicator_iff hCmeas).mp hCindint
  have hsliceC := setIntegral_slice (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    hCmeas (f := H32 f) hIntC_H
  -- 左端的嵌套积分化为 $\int_{Ioc(0,1)} G_x$
  have hLHSrewrite :
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), ∫ z in (0 : ℝ)..(x + y), f x y z)
        = ∫ x in Ioc (0 : ℝ) 1,
            ∫ y in {y | (x, y) ∈ C2}, H32 f (x, y) := by
    rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    have hxIcc : x ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt hx.1, hx.2⟩
    have hle : (0 : ℝ) ≤ 1 - x := by linarith [hx.2]
    change (∫ y in (0 : ℝ)..(1 - x), H32 f (x, y))
      = ∫ y in {y | (x, y) ∈ C2}, H32 f (x, y)
    calc
      ∫ y in (0 : ℝ)..(1 - x), H32 f (x, y)
          = ∫ y in Icc 0 (1 - x), H32 f (x, y) :=
            interval_to_set_Icc (fun y => H32 f (x, y)) hle
      _ = ∫ y in {y | (x, y) ∈ C2}, H32 f (x, y) := by
            rw [← slice_C_x hxIcc]
  have hGx_zero_ae : ∀ᵐ x : ℝ ∂(volume : Measure ℝ),
      x ∉ Ioc (0 : ℝ) 1 →
        (∫ y in {y | (x, y) ∈ C2}, H32 f (x, y)) = 0 := by
    filter_upwards [ae_ne_zero_real] with x hxne hx
    have hnotIcc : x ∉ Icc (0 : ℝ) 1 := by
      intro hxI
      apply hx
      constructor
      · by_contra hle
        exact hxne (le_antisymm (le_of_not_gt hle) hxI.1)
      · exact hxI.2
    rw [slice_C_x_empty hnotIcc, MeasureTheory.setIntegral_empty]
  have hLHS : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), ∫ z in (0 : ℝ)..(x + y), f x y z)
      = ∫ q in C2, H32 f q := by
    calc
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), ∫ z in (0 : ℝ)..(x + y), f x y z)
          = ∫ x in Ioc (0 : ℝ) 1, ∫ y in {y | (x, y) ∈ C2}, H32 f (x, y) := hLHSrewrite
      _ = ∫ x : ℝ, ∫ y in {y | (x, y) ∈ C2}, H32 f (x, y) :=
            MeasureTheory.setIntegral_eq_integral_of_ae_compl_eq_zero hGx_zero_ae
      _ = ∫ q in C2, H32 f q := hsliceC.symm
  rw [hLHS]
  calc
    ∫ q in C2, H32 f q = ∫ q : ℝ × ℝ, C2.indicator (H32 f) q :=
      (MeasureTheory.integral_indicator hCmeas).symm
    _ = ∫ q : ℝ × ℝ, (∫ z in {z | (q, z) ∈ region32}, F32 f (q, z)) := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards with q
      exact (hpointZ q).symm
    _ = ∫ p in region32, F32 f p := hsliceZ.symm

private noncomputable def Rz (z : ℝ) : Set (ℝ × ℝ) :=
  {q | (q, z) ∈ region32}

private lemma slice_Rz_y0 {z y : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) z) :
    {x : ℝ | (x, y) ∈ Rz z} = Icc (z - y) (1 - y) := by
  obtain ⟨hz0, hz1⟩ := hz
  obtain ⟨hy0, hyz⟩ := hy
  ext x
  simp only [Rz, region32, mem_ofPred_eq, mem_Icc]
  constructor
  · intro h
    obtain ⟨hx0, _, _, _, _, hxy⟩ := h
    refine ⟨by linarith [hxy], ?_⟩
    linarith [hxy]
  · intro h
    obtain ⟨hxz, hxu⟩ := h
    refine ⟨by linarith, by linarith, hy0, by linarith, hz0, by linarith⟩

private lemma slice_Rz_y1 {z y : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc z 1) :
    {x : ℝ | (x, y) ∈ Rz z} = Icc 0 (1 - y) := by
  obtain ⟨hz0, hz1⟩ := hz
  obtain ⟨hzy, hy1⟩ := hy
  have hy0 : 0 ≤ y := by linarith
  ext x
  simp only [Rz, region32, mem_ofPred_eq, mem_Icc]
  constructor
  · intro h
    obtain ⟨hx0, _, _, _, _, hxy⟩ := h
    exact ⟨hx0, by linarith [hxy]⟩
  · intro h
    obtain ⟨hx0, hxu⟩ := h
    refine ⟨hx0, by linarith, hy0, by linarith, hz0, by linarith⟩

private lemma slice_Rz_y_empty {z y : ℝ} (_hz : z ∈ Icc (0 : ℝ) 1) (hy : y ∉ Icc (0 : ℝ) 1) :
    {x : ℝ | (x, y) ∈ Rz z} = ∅ := by
  ext x
  simp only [Rz, region32, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  intro h
  apply hy
  obtain ⟨hx0, hx1, hy0, hy1, hz0, hxy⟩ := h
  exact ⟨hy0, by linarith [hx0, hxy]⟩

private lemma p32_rhs_inner (f : ℝ → ℝ → ℝ → ℝ)
    (hf : Continuous (fun p : (ℝ × ℝ) × ℝ => f p.1.1 p.1.2 p.2))
    {z : ℝ} (hz : z ∈ Ioc (0 : ℝ) 1) :
    (∫ q in Rz z, f q.1 q.2 z) =
      (∫ y in z..1, ∫ x in (0 : ℝ)..(1 - y), f x y z)
        + (∫ y in (0 : ℝ)..z, ∫ x in (z - y)..(1 - y), f x y z) := by
  have hzIcc : z ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt hz.1, hz.2⟩
  have hRzmeas : MeasurableSet (Rz z) :=
    region32_closed.measurableSet.preimage (measurable_prodMk_right (y := z))
  let Fz : ℝ × ℝ → ℝ := fun q => f q.1 q.2 z
  have hFzcont : Continuous Fz := by
    have hmap : Continuous (fun q : ℝ × ℝ => (q, z)) := by fun_prop
    exact hf.comp hmap
  have hRz_sub : Rz z ⊆ C2 := by
    intro q hq
    simp only [Rz, region32, mem_ofPred_eq] at hq
    obtain ⟨hx0, hx1, hy0, hy1, hz0, hxy⟩ := hq
    exact ⟨hx0, hy0, by linarith⟩
  have hIntRz : IntegrableOn Fz (Rz z) (volume : Measure (ℝ × ℝ)) :=
    (hFzcont.continuousOn.mono (subset_univ _)).integrableOn_compact C2_compact |>.mono_set hRz_sub
  have hslice := setIntegral_slice_symm (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    hRzmeas (f := Fz) hIntRz
  let Jy : ℝ → ℝ := fun y => ∫ x in {x | (x, y) ∈ Rz z}, f x y z
  have hfiRz : Integrable ((Rz z).indicator Fz) (volume : Measure (ℝ × ℝ)) :=
    (MeasureTheory.integrable_indicator_iff hRzmeas).mpr hIntRz
  have hJyInt : Integrable Jy (volume : Measure ℝ) := by
    have h := hfiRz.integral_prod_right
    refine h.congr ?_
    filter_upwards with y
    exact integral_indicator_slice_symm hRzmeas Fz y
  let J1 : ℝ → ℝ := fun y => ∫ x in (0 : ℝ)..(1 - y), f x y z
  let J2 : ℝ → ℝ := fun y => ∫ x in (z - y)..(1 - y), f x y z
  have hJy_J1 : ∀ y ∈ Ioc z 1, Jy y = J1 y := by
    intro y hy
    have hyIcc : y ∈ Icc z (1 : ℝ) := ⟨le_of_lt hy.1, hy.2⟩
    have hle : (0 : ℝ) ≤ 1 - y := by linarith [hy.2]
    simp only [Jy, J1]
    rw [slice_Rz_y1 hzIcc hyIcc, interval_to_set_Icc (fun x : ℝ => f x y z) hle]
  have hJy_J2 : ∀ y ∈ Ioc (0 : ℝ) z, Jy y = J2 y := by
    intro y hy
    have hyIcc : y ∈ Icc (0 : ℝ) z := ⟨le_of_lt hy.1, hy.2⟩
    have hle : z - y ≤ 1 - y := by linarith [hzIcc.2]
    simp only [Jy, J2]
    rw [slice_Rz_y0 hzIcc hyIcc, interval_to_set_Icc (fun x : ℝ => f x y z) hle]
  have hpoint_ae : ∀ᵐ y : ℝ ∂(volume : Measure ℝ),
      Jy y = (Ioc z 1).indicator J1 y + (Ioc (0 : ℝ) z).indicator J2 y := by
    filter_upwards [ae_ne_zero_real] with y hyne
    by_cases hy1 : y ∈ Ioc z 1
    · rw [Set.indicator_of_mem hy1]
      have hy2 : y ∉ Ioc (0 : ℝ) z := by
        intro h2; linarith [hy1.1, h2.2]
      rw [Set.indicator_of_notMem hy2, add_zero]
      exact hJy_J1 y hy1
    · by_cases hy2 : y ∈ Ioc (0 : ℝ) z
      · rw [Set.indicator_of_mem hy2]
        have hy1' : y ∉ Ioc z 1 := hy1
        rw [Set.indicator_of_notMem hy1', zero_add]
        exact hJy_J2 y hy2
      · rw [Set.indicator_of_notMem hy1, Set.indicator_of_notMem hy2, zero_add]
        have hyIcc : y ∉ Icc (0 : ℝ) 1 := by
          intro hyI
          have hypos : 0 < y := lt_of_le_of_ne hyI.1 (Ne.symm hyne)
          have hzy : z < y := by
            by_contra hle
            exact hy2 ⟨hypos, le_of_not_gt hle⟩
          exact hy1 ⟨hzy, hyI.2⟩
        simp only [Jy]
        rw [slice_Rz_y_empty hzIcc hyIcc, MeasureTheory.setIntegral_empty]
  have hJ1eq : ((Ioc z 1).indicator J1) = (Ioc z 1).indicator Jy := by
    ext y
    by_cases hy : y ∈ Ioc z 1
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, hJy_J1 y hy]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
  have hJ2eq : ((Ioc (0 : ℝ) z).indicator J2) = (Ioc (0 : ℝ) z).indicator Jy := by
    ext y
    by_cases hy : y ∈ Ioc (0 : ℝ) z
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, hJy_J2 y hy]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
  have hJ1int : Integrable ((Ioc z 1).indicator J1) (volume : Measure ℝ) := by
    rw [hJ1eq]
    exact hJyInt.indicator measurableSet_Ioc
  have hJ2int : Integrable ((Ioc (0 : ℝ) z).indicator J2) (volume : Measure ℝ) := by
    rw [hJ2eq]
    exact hJyInt.indicator measurableSet_Ioc
  calc
    ∫ q in Rz z, f q.1 q.2 z
        = ∫ y : ℝ, Jy y := hslice
    _ = ∫ y : ℝ, ((Ioc z 1).indicator J1 y + (Ioc (0 : ℝ) z).indicator J2 y) :=
          MeasureTheory.integral_congr_ae hpoint_ae
    _ = (∫ y : ℝ, (Ioc z 1).indicator J1 y)
          + (∫ y : ℝ, (Ioc (0 : ℝ) z).indicator J2 y) :=
          MeasureTheory.integral_add hJ1int hJ2int
    _ = (∫ y in Ioc z 1, J1 y) + (∫ y in Ioc (0 : ℝ) z, J2 y) := by
          rw [MeasureTheory.integral_indicator measurableSet_Ioc,
            MeasureTheory.integral_indicator measurableSet_Ioc]
    _ = (∫ y in z..1, J1 y) + (∫ y in (0 : ℝ)..z, J2 y) := by
          rw [← intervalIntegral.integral_of_le (le_of_lt hz.1),
            ← intervalIntegral.integral_of_le hz.2]
    _ = (∫ y in z..1, ∫ x in (0 : ℝ)..(1 - y), f x y z)
          + (∫ y in (0 : ℝ)..z, ∫ x in (z - y)..(1 - y), f x y z) := rfl
private noncomputable def Gp (f : ℝ → ℝ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..(1 - p.2), f x p.2 p.1

private noncomputable def R1f (f : ℝ → ℝ → ℝ → ℝ) (z : ℝ) : ℝ :=
  ∫ y in z..1, ∫ x in (0 : ℝ)..(1 - y), f x y z

private noncomputable def R2f (f : ℝ → ℝ → ℝ → ℝ) (z : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..z, ∫ x in (z - y)..(1 - y), f x y z

private lemma continuous_Gp (f : ℝ → ℝ → ℝ → ℝ)
    (hf : Continuous (fun p : (ℝ × ℝ) × ℝ => f p.1.1 p.1.2 p.2)) :
    Continuous (Gp f) := by
  have huncurry : Continuous (Function.uncurry (fun p : ℝ × ℝ => fun x : ℝ => f x p.2 p.1)) := by
    change Continuous (fun q : (ℝ × ℝ) × ℝ => f q.2 q.1.2 q.1.1)
    have hmap : Continuous (fun q : (ℝ × ℝ) × ℝ => (((q.2, q.1.2), q.1.1) : (ℝ × ℝ) × ℝ)) := by
      fun_prop
    exact hf.comp hmap
  have hs : Continuous (fun p : ℝ × ℝ => (1 : ℝ) - p.2) := by fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := (volume : Measure ℝ)) (a₀ := (0 : ℝ)) huncurry hs

private lemma continuous_R1f (f : ℝ → ℝ → ℝ → ℝ)
    (hf : Continuous (fun p : (ℝ × ℝ) × ℝ => f p.1.1 p.1.2 p.2)) :
    Continuous (R1f f) := by
  have hG := continuous_Gp f hf
  have huncurry1 : Continuous (Function.uncurry (fun z : ℝ => fun y : ℝ => Gp f (z, y))) := by
    change Continuous (fun p : ℝ × ℝ => Gp f (p.1, p.2))
    simpa using hG
  have hG_interval1 : Continuous (fun z : ℝ => ∫ y in (0 : ℝ)..1, Gp f (z, y)) := by
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := (volume : Measure ℝ)) (a₀ := (0 : ℝ))
      (f := fun z : ℝ => fun y : ℝ => Gp f (z, y)) huncurry1 continuous_const
  have hG_interval2 : Continuous (fun z : ℝ => ∫ y in (0 : ℝ)..z, Gp f (z, y)) := by
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := (volume : Measure ℝ)) (a₀ := (0 : ℝ))
      (f := fun z : ℝ => fun y : ℝ => Gp f (z, y)) huncurry1
      (by fun_prop : Continuous fun z : ℝ => z)
  have hdiff := hG_interval1.sub hG_interval2
  have heq : R1f f = fun z : ℝ =>
      (∫ y in (0 : ℝ)..1, Gp f (z, y)) - ∫ y in (0 : ℝ)..z, Gp f (z, y) := by
    ext z
    unfold R1f
    have hcontY : Continuous (fun y : ℝ => Gp f (z, y)) :=
      hG.comp (continuous_const.prodMk continuous_id)
    have hintY1 : IntervalIntegrable (fun y : ℝ => Gp f (z, y)) volume (0 : ℝ) 1 :=
      hcontY.intervalIntegrable 0 1
    have hintY2 : IntervalIntegrable (fun y : ℝ => Gp f (z, y)) volume (0 : ℝ) z :=
      hcontY.intervalIntegrable 0 z
    exact (intervalIntegral.integral_interval_sub_left hintY1 hintY2).symm
  rw [heq]
  exact hdiff

private lemma continuous_R2f (f : ℝ → ℝ → ℝ → ℝ)
    (hf : Continuous (fun p : (ℝ × ℝ) × ℝ => f p.1.1 p.1.2 p.2)) :
    Continuous (R2f f) := by
  let H : ℝ → ℝ → ℝ := fun z y =>
    (∫ x in (0 : ℝ)..(1 - y), f x y z) - ∫ x in (0 : ℝ)..(z - y), f x y z
  have huncurry_inner :
      Continuous (Function.uncurry (fun p : ℝ × ℝ => fun x : ℝ => f x p.2 p.1)) := by
    change Continuous (fun q : (ℝ × ℝ) × ℝ => f q.2 q.1.2 q.1.1)
    have hmap : Continuous (fun q : (ℝ × ℝ) × ℝ => (((q.2, q.1.2), q.1.1) : (ℝ × ℝ) × ℝ)) := by
      fun_prop
    exact hf.comp hmap
  have hHcont : Continuous (Function.uncurry H) := by
    have hHfun : Function.uncurry H = fun p : ℝ × ℝ =>
        (∫ x in (0 : ℝ)..(1 - p.2), f x p.2 p.1) -
          ∫ x in (0 : ℝ)..(p.1 - p.2), f x p.2 p.1 := by
      ext p
      simp [H, Function.uncurry]
    rw [hHfun]
    have hA : Continuous (fun p : ℝ × ℝ => ∫ x in (0 : ℝ)..(1 - p.2), f x p.2 p.1) := by
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (μ := (volume : Measure ℝ)) (a₀ := (0 : ℝ)) huncurry_inner
        (by fun_prop : Continuous fun p : ℝ × ℝ => (1 : ℝ) - p.2)
    have hB : Continuous (fun p : ℝ × ℝ => ∫ x in (0 : ℝ)..(p.1 - p.2), f x p.2 p.1) := by
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (μ := (volume : Measure ℝ)) (a₀ := (0 : ℝ)) huncurry_inner
        (by fun_prop : Continuous fun p : ℝ × ℝ => p.1 - p.2)
    exact hA.sub hB
  have hH_interval : Continuous (fun z : ℝ => ∫ y in (0 : ℝ)..z, H z y) := by
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := (volume : Measure ℝ)) (a₀ := (0 : ℝ)) hHcont
      (by fun_prop : Continuous fun z : ℝ => z)
  have heq : R2f f = fun z : ℝ => ∫ y in (0 : ℝ)..z, H z y := by
    ext z
    unfold R2f
    apply intervalIntegral.integral_congr
    intro y hy
    have hcontX : Continuous (fun x : ℝ => f x y z) := by
      have hmap : Continuous (fun x : ℝ => ((x, y), z)) := by fun_prop
      exact hf.comp hmap
    have h1 : IntervalIntegrable (fun x : ℝ => f x y z) volume (0 : ℝ) (1 - y) :=
      hcontX.intervalIntegrable 0 (1 - y)
    have h2 : IntervalIntegrable (fun x : ℝ => f x y z) volume (0 : ℝ) (z - y) :=
      hcontX.intervalIntegrable 0 (z - y)
    exact (intervalIntegral.integral_interval_sub_left h1 h2).symm
  rw [heq]
  exact hH_interval

private lemma Rz_empty_of_neg {z : ℝ} (hz : z < 0) : Rz z = ∅ := by
  ext q
  simp only [Rz, region32, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  intro h
  obtain ⟨_, _, _, _, hz0, _⟩ := h
  linarith

private lemma Rz_empty_of_gt_one {z : ℝ} (hz : 1 < z) : Rz z = ∅ := by
  ext q
  simp only [Rz, region32, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  intro h
  obtain ⟨hx0', hx1', hy0', hy1', hz0, hle⟩ := h
  have hsum : q.1 + q.2 ≤ 1 := by linarith
  linarith

private lemma p32_rhs_aux (f : ℝ → ℝ → ℝ → ℝ)
    (hf : Continuous (fun p : (ℝ × ℝ) × ℝ => f p.1.1 p.1.2 p.2)) :
    (∫ z in (0 : ℝ)..1, ∫ y in z..1, ∫ x in (0 : ℝ)..(1 - y), f x y z)
      + (∫ z in (0 : ℝ)..1, ∫ y in (0 : ℝ)..z, ∫ x in (z - y)..(1 - y), f x y z)
      = ∫ p in region32, F32 f p := by
  have hRmeas : MeasurableSet region32 := region32_closed.measurableSet
  let K : Set ((ℝ × ℝ) × ℝ) := ((Icc (0:ℝ) 1) ×ˢ (Icc (0:ℝ) 1)) ×ˢ (Icc (0:ℝ) 1)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have hIntK : IntegrableOn (F32 f) K (volume : Measure ((ℝ × ℝ) × ℝ)) :=
    (hf.continuousOn.mono (subset_univ _)).integrableOn_compact hK
  have hIntR : IntegrableOn (F32 f) region32 (volume : Measure ((ℝ × ℝ) × ℝ)) :=
    hIntK.mono_set region32_subset
  have hsliceZsymm := setIntegral_slice_symm
    (μ := (volume : Measure (ℝ × ℝ))) (ν := (volume : Measure ℝ))
    hRmeas (f := F32 f) hIntR
  let Sz : ℝ → ℝ := fun z => ∫ q in Rz z, f q.1 q.2 z
  have hsliceZsymm' : (∫ p in region32, F32 f p) = ∫ z : ℝ, Sz z := hsliceZsymm
  have hSz_zero_ae : ∀ᵐ z : ℝ ∂(volume : Measure ℝ),
      z ∉ Ioc (0 : ℝ) 1 → Sz z = 0 := by
    filter_upwards [ae_ne_zero_real] with z hzne hz
    have hnotIcc : z ∉ Icc (0 : ℝ) 1 := by
      intro hzI
      apply hz
      constructor
      · by_contra hle
        exact hzne (le_antisymm (le_of_not_gt hle) hzI.1)
      · exact hzI.2
    have hRzempty : Rz z = ∅ := by
      by_cases hle : z ≤ 0
      · have hlt : z < 0 := lt_of_le_of_ne hle hzne
        exact Rz_empty_of_neg hlt
      · have hgt : 1 < z := by
          by_contra hle1
          exact hnotIcc ⟨le_of_lt (not_le.mp hle), le_of_not_gt hle1⟩
        exact Rz_empty_of_gt_one hgt
    simp only [Sz]
    rw [hRzempty, MeasureTheory.setIntegral_empty]
  -- 积分区间转换为 Ioc
  have h13 : (0 : ℝ) ≤ 1 := zero_le_one
  have hRHS1_eq : (∫ z in (0 : ℝ)..1, ∫ y in z..1, ∫ x in (0 : ℝ)..(1 - y), f x y z)
      = ∫ z in Ioc (0 : ℝ) 1, R1f f z := by
    rw [intervalIntegral.integral_of_le h13]
    rfl
  have hRHS2_eq : (∫ z in (0 : ℝ)..1, ∫ y in (0 : ℝ)..z, ∫ x in (z - y)..(1 - y), f x y z)
      = ∫ z in Ioc (0 : ℝ) 1, R2f f z := by
    rw [intervalIntegral.integral_of_le h13]
    rfl
  have hR1cont : Continuous (R1f f) := continuous_R1f f hf
  have hR2cont : Continuous (R2f f) := continuous_R2f f hf
  have hR1_int : IntegrableOn (R1f f) (Ioc (0 : ℝ) 1) (volume : Measure ℝ) :=
    ((hR1cont.continuousOn.mono (subset_univ _)).integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have hR2_int : IntegrableOn (R2f f) (Ioc (0 : ℝ) 1) (volume : Measure ℝ) :=
    ((hR2cont.continuousOn.mono (subset_univ _)).integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have hR1_ind_int : Integrable ((Ioc (0 : ℝ) 1).indicator (R1f f)) (volume : Measure ℝ) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Ioc).mpr hR1_int
  have hR2_ind_int : Integrable ((Ioc (0 : ℝ) 1).indicator (R2f f)) (volume : Measure ℝ) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Ioc).mpr hR2_int
  have hpoint_ae : ∀ᵐ z : ℝ ∂(volume : Measure ℝ),
      (Ioc (0 : ℝ) 1).indicator (R1f f) z + (Ioc (0 : ℝ) 1).indicator (R2f f) z = Sz z := by
    filter_upwards [ae_ne_zero_real, hSz_zero_ae] with z hzne hzero
    by_cases hz : z ∈ Ioc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
      have h := p32_rhs_inner f hf hz
      simpa [Sz, R1f, R2f] using h.symm
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, add_zero]
      exact (hzero hz).symm
  calc
    (∫ z in (0 : ℝ)..1, ∫ y in z..1, ∫ x in (0 : ℝ)..(1 - y), f x y z)
        + (∫ z in (0 : ℝ)..1, ∫ y in (0 : ℝ)..z, ∫ x in (z - y)..(1 - y), f x y z)
        = (∫ z in Ioc (0 : ℝ) 1, R1f f z) + (∫ z in Ioc (0 : ℝ) 1, R2f f z) := by
          rw [hRHS1_eq, hRHS2_eq]
    _ = (∫ z : ℝ, (Ioc (0 : ℝ) 1).indicator (R1f f) z)
          + ∫ z : ℝ, (Ioc (0 : ℝ) 1).indicator (R2f f) z := by
          rw [← MeasureTheory.integral_indicator measurableSet_Ioc
                (f := R1f f) (μ := (volume : Measure ℝ)),
            ← MeasureTheory.integral_indicator measurableSet_Ioc
                (f := R2f f) (μ := (volume : Measure ℝ))]
    _ = ∫ z : ℝ, ((Ioc (0 : ℝ) 1).indicator (R1f f) z
          + (Ioc (0 : ℝ) 1).indicator (R2f f) z) := by
          rw [← MeasureTheory.integral_add hR1_ind_int hR2_ind_int]
    _ = ∫ z : ℝ, Sz z := by
          apply MeasureTheory.integral_congr_ae
          exact hpoint_ae
    _ = ∫ p in region32, F32 f p := hsliceZsymm'.symm

private lemma exists_continuous_ext_of_isClosed {X : Type*} [TopologicalSpace X] [NormalSpace X]
    {s : Set X} (hs : IsClosed s) {g : X → ℝ} (hg : ContinuousOn g s) :
    ∃ G : X → ℝ, Continuous G ∧ ∀ x ∈ s, G x = g x := by
  let gc : C(s, ℝ) := ⟨fun x => g x.1, continuousOn_iff_continuous_domRestrict.mp hg⟩
  obtain ⟨G, -, hG⟩ := ContinuousMap.exists_extension_forall_mem_of_isClosedEmbedding
    gc (t := Set.univ) (fun _ => Set.mem_univ _) Set.univ_nonempty hs.isClosedEmbedding_subtypeVal
  exact ⟨G, G.continuous, fun x hx => congrFun hG ⟨x, hx⟩⟩

theorem p3_1 : p3_1_stmt := by
  intro f hf
  obtain ⟨F, hFcont, hFeq⟩ := exists_continuous_ext_of_isClosed region31_closed hf
  have h := p31_aux (fun x y => F (x, y)) hFcont
  have hLHS : (∫ x in (1 : ℝ)..2, ∫ y in (2 - x)..Real.sqrt (2 * x - 1), f x y) =
      ∫ x in (1 : ℝ)..2, ∫ y in (2 - x)..Real.sqrt (2 * x - 1), F (x, y) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hx
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le (sqrt_lower_le hx.1 hx.2)] at hy
    exact (hFeq (x, y) ⟨hx.1, hx.2, hy.1, hy.2⟩).symm
  have hRHS1 : (∫ y in (0 : ℝ)..1, ∫ x in (2 - y)..2, f x y) =
      ∫ y in (0 : ℝ)..1, ∫ x in (2 - y)..2, F (x, y) := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith [hy.1] : 2 - y ≤ 2)] at hx
    have hmem : (x, y) ∈ region31 := by
      rw [← Set.mem_ofPred_eq (p := fun x => (x, y) ∈ region31), sliceY_eq0 hy]
      exact hx
    exact (hFeq (x, y) hmem).symm
  have hRHS2 : (∫ y in (1 : ℝ)..Real.sqrt 3, ∫ x in ((y ^ 2 + 1) / 2)..2, f x y) =
      ∫ y in (1 : ℝ)..Real.sqrt 3, ∫ x in ((y ^ 2 + 1) / 2)..2, F (x, y) := by
    have h13 : (1 : ℝ) ≤ Real.sqrt 3 := by rw [Real.one_le_sqrt]; norm_num
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le h13] at hy
    have hy3 : y ^ 2 ≤ 3 := (Real.le_sqrt (by linarith [hy.1]) (by norm_num)).mp hy.2
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith : (y ^ 2 + 1) / 2 ≤ 2)] at hx
    have hmem : (x, y) ∈ region31 := by
      rw [← Set.mem_ofPred_eq (p := fun x => (x, y) ∈ region31), sliceY_eq1 hy]
      exact hx
    exact (hFeq (x, y) hmem).symm
  rw [hLHS, hRHS1, hRHS2]
  exact h

theorem p3_2 : p3_2_stmt := by
  intro f hf
  obtain ⟨F, hFcont, hFeq⟩ := exists_continuous_ext_of_isClosed region32_closed hf
  have h := (p32_lhs_aux (fun x y z => F ((x, y), z)) hFcont).trans
    (p32_rhs_aux (fun x y z => F ((x, y), z)) hFcont).symm
  have hLHS :
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), ∫ z in (0 : ℝ)..(x + y), f x y z) =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), ∫ z in (0 : ℝ)..(x + y), F ((x, y), z) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le (by linarith [hx.2] : (0 : ℝ) ≤ 1 - x)] at hy
    apply intervalIntegral.integral_congr
    intro z hz
    rw [Set.uIcc_of_le (by linarith [hx.1, hy.1] : (0 : ℝ) ≤ x + y)] at hz
    exact (hFeq ((x, y), z) ⟨hx.1, hx.2, hy.1, hy.2, hz.1, hz.2⟩).symm
  have hRHS1 :
      (∫ z in (0 : ℝ)..1, ∫ y in z..1, ∫ x in (0 : ℝ)..(1 - y), f x y z) =
      ∫ z in (0 : ℝ)..1, ∫ y in z..1, ∫ x in (0 : ℝ)..(1 - y), F ((x, y), z) := by
    apply intervalIntegral.integral_congr
    intro z hz
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hz
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le hz.2] at hy
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith [hy.2] : (0 : ℝ) ≤ 1 - y)] at hx
    exact (hFeq ((x, y), z) ⟨hx.1, by linarith [hx.2, hz.1, hy.1], by linarith [hz.1, hy.1],
      by linarith [hx.2], hz.1, by linarith [hx.1, hy.1]⟩).symm
  have hRHS2 :
      (∫ z in (0 : ℝ)..1, ∫ y in (0 : ℝ)..z, ∫ x in (z - y)..(1 - y), f x y z) =
      ∫ z in (0 : ℝ)..1, ∫ y in (0 : ℝ)..z, ∫ x in (z - y)..(1 - y), F ((x, y), z) := by
    apply intervalIntegral.integral_congr
    intro z hz
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hz
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le hz.1] at hy
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith [hz.2] : z - y ≤ 1 - y)] at hx
    exact (hFeq ((x, y), z) ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1], hy.1,
      by linarith [hx.2], hz.1, by linarith [hx.1]⟩).symm
  rw [hLHS, hRHS1, hRHS2]
  exact h

theorem p3 : p3_stmt := ⟨p3_1, p3_2⟩

end

end awesome_exams.ma102a.final.y2024_spring.p3
