module

public import awesome_exams.ma127.final.y2019_spring.p9.statement
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2019_spring.p9

open MeasureTheory Filter Set
open scoped Topology Interval

public section

private noncomputable def T9 : ℝ × ℝ → ℝ × ℝ := fun q =>
  ((q.2 - q.1) / 2, (q.1 + q.2) / 2)

private noncomputable def LT9 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  LinearMap.toContinuousLinearMap
    ((Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ))
      !![(-1 / 2 : ℝ), 1 / 2; 1 / 2, 1 / 2])

private noncomputable def S9 : Set (ℝ × ℝ) := T9 ⁻¹' region9

private lemma T9_eq_LT9 (q : ℝ × ℝ) : T9 q = LT9 q := by
  simp [T9, LT9, Matrix.toLin_finTwoProd_toContinuousLinearMap]
  constructor <;> ring

private lemma det_LT9 : LT9.det = -1 / 2 := by
  simp [LT9, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin,
    Matrix.det_fin_two]
  norm_num

private lemma S9_eq :
    S9 = {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ 2 ∧ -q.2 ≤ q.1 ∧ q.1 ≤ q.2} := by
  ext q
  simp only [S9, Set.mem_preimage, region9, Set.mem_ofPred_eq, T9]
  constructor
  · rintro ⟨hx, hy, hsum⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨hv0, hv2, hu1, hu2⟩
    refine ⟨?_, ?_, ?_⟩ <;> linarith

private lemma region9_closed : IsClosed region9 := by
  have h1 : IsClosed {p : ℝ × ℝ | 0 ≤ p.1} := by
    simpa using (isClosed_le (f := fun _ : ℝ × ℝ => (0 : ℝ))
      (g := fun p : ℝ × ℝ => p.1) continuous_const (by fun_prop))
  have h2 : IsClosed {p : ℝ × ℝ | 0 ≤ p.2} := by
    simpa using (isClosed_le (f := fun _ : ℝ × ℝ => (0 : ℝ))
      (g := fun p : ℝ × ℝ => p.2) continuous_const (by fun_prop))
  have h3 : IsClosed {p : ℝ × ℝ | p.1 + p.2 ≤ 2} := by
    simpa using (isClosed_le (f := fun p : ℝ × ℝ => p.1 + p.2)
      (g := fun _ : ℝ × ℝ => (2 : ℝ)) (by fun_prop) continuous_const)
  have hR : region9 = {p : ℝ × ℝ | 0 ≤ p.1} ∩ {p | 0 ≤ p.2} ∩
      {p | p.1 + p.2 ≤ 2} := by
    ext p
    simp [region9, and_assoc]
  rw [hR]
  exact (h1.inter h2).inter h3

private lemma S9_measurable : MeasurableSet S9 := by
  have hcont : Continuous T9 := by
    unfold T9
    fun_prop
  exact region9_closed.measurableSet.preimage hcont.measurable

private lemma T9_hasFDerivWithin (q : ℝ × ℝ) (_hq : q ∈ S9) :
    HasFDerivWithinAt T9 LT9 S9 q := by
  have hfun : T9 = ⇑LT9 := funext T9_eq_LT9
  have h : HasFDerivAt T9 LT9 q := by
    rw [hfun]
    exact LT9.hasFDerivAt (x := q)
  exact h.hasFDerivWithinAt

private lemma T9_injOn : Set.InjOn T9 S9 := by
  intro q _ q' _ h
  have h1 : (q.2 - q.1) / 2 = (q'.2 - q'.1) / 2 := congrArg Prod.fst h
  have h2 : (q.1 + q.2) / 2 = (q'.1 + q'.2) / 2 := congrArg Prod.snd h
  apply Prod.ext
  · linarith
  · linarith

private lemma integrand9_T9 (q : ℝ × ℝ) :
    integrand9 (T9 q) = Real.exp (q.1 / q.2) := by
  unfold integrand9 T9
  have hnum : (q.1 + q.2) / 2 - (q.2 - q.1) / 2 = q.1 := by ring
  have hden : (q.1 + q.2) / 2 + (q.2 - q.1) / 2 = q.2 := by ring
  rw [hnum, hden]

private noncomputable def S9' : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | 0 ≤ z.1 ∧ z.1 ≤ 2 ∧ -z.1 ≤ z.2 ∧ z.2 ≤ z.1}

private lemma S9'_eq_preimage : S9' = Prod.swap ⁻¹' S9 := by
  ext z
  obtain ⟨a, b⟩ := z
  simp only [S9', S9_eq, Set.mem_ofPred_eq, Set.mem_preimage, Prod.swap]

private lemma setIntegral_swap (S : Set (ℝ × ℝ)) (hS : MeasurableSet S)
    (f : ℝ × ℝ → ℝ) :
    (∫ q in S, f q) =
      ∫ q in Prod.swap ⁻¹' S, f q.swap := by
  have hpre : MeasurableSet (Prod.swap ⁻¹' S) :=
    hS.preimage measurable_swap
  calc
    (∫ q in S, f q) = ∫ q : ℝ × ℝ, S.indicator f q := by
      rw [MeasureTheory.integral_indicator hS]
    _ = ∫ q : ℝ × ℝ, S.indicator f q.swap := by
      rw [Measure.volume_eq_prod ℝ ℝ]
      exact (integral_prod_swap (μ := (volume : Measure ℝ))
        (ν := (volume : Measure ℝ)) (f := S.indicator f)).symm
    _ = ∫ q in Prod.swap ⁻¹' S, f q.swap := by
      rw [← MeasureTheory.integral_indicator hpre]
      apply MeasureTheory.integral_congr_ae
      filter_upwards with q
      by_cases hq : q.swap ∈ S
      · simp [Set.indicator, Set.mem_preimage, hq]
      · simp [Set.indicator, Set.mem_preimage, hq]

private lemma T9_continuous : Continuous T9 := by
  unfold T9
  fun_prop

private lemma S9_closed : IsClosed S9 := region9_closed.preimage T9_continuous

private lemma S9'_closed : IsClosed S9' := by
  rw [S9'_eq_preimage]
  exact S9_closed.preimage continuous_swap

private lemma S9'_compact : IsCompact S9' := by
  refine IsCompact.of_isClosed_subset
    ((isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 2)).prod
      (isCompact_Icc : IsCompact (Set.Icc (-2 : ℝ) 2)))
    S9'_closed ?_
  intro z hz
  simp only [S9', Set.mem_ofPred_eq] at hz
  rcases hz with ⟨h0, h2, h3, h4⟩
  refine ⟨⟨h0, h2⟩, ?_, ?_⟩
  · linarith
  · linarith

private lemma integrableOn_S9' :
    IntegrableOn (fun z : ℝ × ℝ => Real.exp (z.2 / z.1) / 2) S9'
      (volume : Measure (ℝ × ℝ)) := by
  have hfin : (volume : Measure (ℝ × ℝ)) S9' ≠ ⊤ :=
    S9'_compact.measure_lt_top.ne
  have hmeas : AEStronglyMeasurable
      (fun z : ℝ × ℝ => Real.exp (z.2 / z.1) / 2) (volume : Measure (ℝ × ℝ)) := by
    have hm : Measurable (fun z : ℝ × ℝ => Real.exp (z.2 / z.1) / 2) := by
      have hdiv : Measurable (fun z : ℝ × ℝ => z.2 / z.1) :=
        measurable_snd.div measurable_fst
      exact (Real.measurable_exp.comp hdiv).div_const 2
    exact hm.aestronglyMeasurable
  refine Measure.integrableOn_of_bounded hfin hmeas (M := Real.exp 1) ?_
  filter_upwards [ae_restrict_mem S9'_closed.measurableSet] with z hz
  simp only [S9', Set.mem_ofPred_eq] at hz
  rcases hz with ⟨h0, h2, h3, h4⟩
  by_cases hv : z.1 = 0
  · have hz2 : z.2 = 0 := by linarith
    have hratio : z.2 / z.1 = 0 := by rw [hv, hz2]; norm_num
    rw [Real.norm_eq_abs, hratio, Real.exp_zero]
    norm_num
    have he := Real.add_one_le_exp (1 : ℝ)
    linarith
  · have hpos : 0 < z.1 := lt_of_le_of_ne h0 (Ne.symm hv)
    have hr1 : z.2 / z.1 ≤ 1 := by
      rw [div_le_one₀ hpos]
      exact h4
    have hrn : -1 ≤ z.2 / z.1 := by
      rw [le_div_iff₀ hpos]
      linarith
    have hexp_le : Real.exp (z.2 / z.1) ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr hr1
    have hnonneg : 0 ≤ Real.exp (z.2 / z.1) / 2 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    have hpos_exp : 0 < Real.exp (z.2 / z.1) := Real.exp_pos _
    linarith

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

private lemma setIntegral_S9'_eq_iterated :
    (∫ q in S9', Real.exp (q.2 / q.1) / 2) =
      ∫ v in (0 : ℝ)..2, ∫ u in (-v)..v, Real.exp (u / v) / 2 := by
  have hSmeas : MeasurableSet S9' := S9'_closed.measurableSet
  have hfInt : IntegrableOn (fun q : ℝ × ℝ => Real.exp (q.2 / q.1) / 2)
      S9' (volume : Measure (ℝ × ℝ)) := integrableOn_S9'
  have hvol : (volume : Measure (ℝ × ℝ)) =
      (volume : Measure ℝ).prod (volume : Measure ℝ) := Measure.volume_eq_prod ℝ ℝ
  rw [hvol]
  rw [setIntegral_slice (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (s := S9') hSmeas (f := fun q : ℝ × ℝ => Real.exp (q.2 / q.1) / 2)
    (by simpa only [← hvol] using hfInt)]
  have hpoint : ∀ v : ℝ,
      (∫ u in {u : ℝ | (v, u) ∈ S9'}, Real.exp (u / v) / 2) =
        (Set.Icc (0 : ℝ) 2).indicator
          (fun v : ℝ => ∫ u in (-v)..v, Real.exp (u / v) / 2) v := by
    intro v
    by_cases hv : v ∈ Set.Icc (0 : ℝ) 2
    · rw [Set.indicator_of_mem hv]
      have hslice_eq : {u : ℝ | (v, u) ∈ S9'} = Set.Icc (-v) v := by
        ext u
        simp only [S9', Set.mem_ofPred_eq, Set.mem_Icc]
        constructor
        · rintro ⟨_, _, h3, h4⟩
          exact ⟨h3, h4⟩
        · intro hu
          exact ⟨hv.1, hv.2, hu.1, hu.2⟩
      have hle : -v ≤ v := by linarith [hv.1]
      rw [hslice_eq, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hle]
    · rw [Set.indicator_of_notMem hv]
      have hempty : {u : ℝ | (v, u) ∈ S9'} = ∅ := by
        ext u
        simp only [S9', Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h0, h2, _, _⟩
        exact hv ⟨h0, h2⟩
      rw [hempty]
      simp
  calc
    (∫ v : ℝ, ∫ u in {u : ℝ | (v, u) ∈ S9'}, Real.exp (u / v) / 2)
        = ∫ v : ℝ, (Set.Icc (0 : ℝ) 2).indicator
            (fun v : ℝ => ∫ u in (-v)..v, Real.exp (u / v) / 2) v := by
          apply MeasureTheory.integral_congr_ae
          filter_upwards with v
          exact hpoint v
    _ = ∫ v in Set.Icc (0 : ℝ) 2, ∫ u in (-v)..v, Real.exp (u / v) / 2 := by
          rw [MeasureTheory.integral_indicator measurableSet_Icc]
    _ = ∫ v in (0 : ℝ)..2, ∫ u in (-v)..v, Real.exp (u / v) / 2 := by
          rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le (zero_le_two : (0 : ℝ) ≤ 2)]

private lemma transformedIntegral9_eval :
    transformedIntegral9 = Real.exp 1 - Real.exp (-1) := by
  unfold transformedIntegral9
  have hinner : ∀ v ∈ Set.uIcc (0 : ℝ) 2,
      (∫ u in (-v)..v, Real.exp (u / v) / 2) =
        v / 2 * (Real.exp 1 - Real.exp (-1)) := by
    intro v hv
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hv
    by_cases hv0 : v = 0
    · subst hv0
      simp
    · have hderiv : ∀ u ∈ Set.uIcc (-v) v,
          HasDerivAt (fun u : ℝ => (v / 2) * Real.exp (u / v))
            (Real.exp (u / v) / 2) u := by
        intro u _
        have hinner : HasDerivAt (fun u : ℝ => u / v) (1 / v) u := by
          simpa using (hasDerivAt_id u).div_const v
        have hcomp := (Real.hasDerivAt_exp (u / v)).comp u hinner
        have hmul : HasDerivAt (fun s : ℝ => (v / 2) * Real.exp (s / v))
            (v / 2 * (Real.exp (u / v) * (1 / v))) u := by
          simpa [Function.comp_def] using hcomp.const_mul (v / 2)
        convert hmul using 1
        field_simp [hv0]
      have hint : IntervalIntegrable
          (fun u : ℝ => Real.exp (u / v) / 2) volume (-v) v := by
        have hcont : Continuous (fun u : ℝ => Real.exp (u / v) / 2) := by
          fun_prop
        exact hcont.intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      have hexp_v : Real.exp (v / v) = Real.exp 1 := by
        rw [div_self hv0]
      have hexp_negv : Real.exp (-v / v) = Real.exp (-1) := by
        have : -v / v = -1 := by
          field_simp [hv0]
        rw [this]
      rw [hexp_v, hexp_negv]
      ring
  have houter :
      (∫ v in (0 : ℝ)..2, ∫ u in (-v)..v, Real.exp (u / v) / 2) =
      ∫ v in (0 : ℝ)..2, v / 2 * (Real.exp 1 - Real.exp (-1)) := by
    apply intervalIntegral.integral_congr
    intro v hv
    exact hinner v hv
  rw [houter]
  rw [show (fun v : ℝ => v / 2 * (Real.exp 1 - Real.exp (-1))) =
      fun v : ℝ => v * ((Real.exp 1 - Real.exp (-1)) / 2) by
    funext v
    ring]
  rw [intervalIntegral.integral_mul_const, integral_id]
  norm_num
  ring

private lemma doubleIntegral9_eq_S9 :
    doubleIntegral9 = ∫ q in S9, (1 / 2 : ℝ) • integrand9 (T9 q) := by
  have hJ := integral_image_eq_integral_abs_det_fderiv_smul
    (μ := (volume : Measure (ℝ × ℝ))) (s := S9) (f := T9)
    (f' := fun _ => LT9) S9_measurable T9_hasFDerivWithin T9_injOn
    (integrand9 : ℝ × ℝ → ℝ)
  unfold doubleIntegral9
  have himage : T9 '' S9 = region9 := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩; exact hq
    · intro hp
      refine ⟨(p.2 - p.1, p.1 + p.2), ?_, ?_⟩
      · have hTq : T9 (p.2 - p.1, p.1 + p.2) = p := by
          ext <;> simp [T9] <;> ring
        change T9 (p.2 - p.1, p.1 + p.2) ∈ region9
        rw [hTq]; exact hp
      · ext <;> simp [T9] <;> ring
  rw [← himage, hJ]
  have habs : |LT9.det| = (1 / 2 : ℝ) := by rw [det_LT9]; norm_num
  simp only [habs]

theorem p9 : p9_stmt := by
  unfold p9_stmt
  have hchange : doubleIntegral9 = transformedIntegral9 := by
    calc
      doubleIntegral9 = ∫ q in S9, (1 / 2 : ℝ) • integrand9 (T9 q) :=
        doubleIntegral9_eq_S9
      _ = ∫ q in S9, Real.exp (q.1 / q.2) / 2 := by
        apply MeasureTheory.setIntegral_congr_fun S9_measurable
        intro q _
        change (1 / 2 : ℝ) • integrand9 (T9 q) = Real.exp (q.1 / q.2) / 2
        rw [integrand9_T9 q, smul_eq_mul]
        ring
      _ = ∫ q in S9', Real.exp (q.2 / q.1) / 2 := by
        rw [S9'_eq_preimage]
        have h := setIntegral_swap S9 S9_measurable
          (fun q : ℝ × ℝ => Real.exp (q.1 / q.2) / 2)
        rw [h]
        apply MeasureTheory.setIntegral_congr_fun (S9_measurable.preimage measurable_swap)
        intro q _
        simp [Prod.swap]
      _ = ∫ v in (0 : ℝ)..2, ∫ u in (-v)..v, Real.exp (u / v) / 2 :=
        setIntegral_S9'_eq_iterated
      _ = transformedIntegral9 := by
        unfold transformedIntegral9
        rfl
  exact ⟨hchange, transformedIntegral9_eval⟩
end

end awesome_exams.ma127.final.y2019_spring.p9
