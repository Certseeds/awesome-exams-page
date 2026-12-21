module

public import awesome_exams.ma127.final.y2019_spring.p5.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2019_spring.p5

open MeasureTheory Filter Set
open scoped Topology Interval

public section

private noncomputable def R5 : ℝ := Real.sqrt 2 / 2

private lemma R5_pos : 0 < R5 := by
  unfold R5
  positivity

private lemma R5_nonneg : 0 ≤ R5 := le_of_lt R5_pos

private lemma R5_sq : R5 ^ 2 = 1 / 2 := by
  unfold R5
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma sq_le_half_of_le_R5 {r : ℝ} (h0 : 0 ≤ r) (h : r ≤ R5) :
    r ^ 2 ≤ 1 / 2 := by
  have hR := R5_nonneg
  nlinarith [sq_nonneg (R5 - r), R5_sq]

private lemma sq_lt_half_of_lt_R5 {r : ℝ} (h0 : 0 < r) (h : r < R5) :
    r ^ 2 < 1 / 2 := by
  have hR := R5_pos
  have hmul : 0 < (R5 - r) * (R5 + r) := mul_pos (sub_pos.mpr h) (by linarith)
  nlinarith [R5_sq, hmul]

private lemma le_R5_of_sq_le_half {r : ℝ} (h0 : 0 < r) (h : r ^ 2 ≤ 1 / 2) :
    r ≤ R5 := by
  by_contra hnot
  have hlt : R5 < r := lt_of_not_ge hnot
  have hmul : 0 < (r - R5) * (r + R5) :=
    mul_pos (sub_pos.mpr hlt) (by linarith [R5_nonneg, h0])
  nlinarith [R5_sq, h, hmul]

private lemma lt_R5_of_sq_lt_half {r : ℝ} (h0 : 0 < r) (h : r ^ 2 < 1 / 2) :
    r < R5 := by
  by_contra hnot
  have hge : R5 ≤ r := le_of_not_gt hnot
  have hmul : 0 ≤ (r - R5) * (r + R5) :=
    mul_nonneg (sub_nonneg.mpr hge) (by linarith [R5_nonneg, h0])
  nlinarith [R5_sq, h, hmul]

private def K5 : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ 1 / 2}

private lemma K5_closed : IsClosed K5 := by
  have h : IsClosed {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ (1 / 2 : ℝ)} := by
    simpa using (isClosed_le
      (f := fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2)
      (g := fun _ : ℝ × ℝ => (1 / 2 : ℝ)) (by fun_prop) continuous_const)
  simpa [K5] using h

private lemma region5_mem_K5 {p : Point5} (hp : p ∈ region5) :
    p.1.1 ^ 2 + p.1.2 ^ 2 ≤ 1 / 2 := by
  simp only [region5, Set.mem_ofPred_eq] at hp
  rcases hp with ⟨hlow, hup⟩
  have hsqrt : Real.sqrt (p.1.1 ^ 2 + p.1.2 ^ 2) ≤
      Real.sqrt (1 - p.1.1 ^ 2 - p.1.2 ^ 2) := le_trans hlow hup
  have hnonneg : 0 ≤ 1 - p.1.1 ^ 2 - p.1.2 ^ 2 := by
    by_contra hneg
    have hlt : 1 - p.1.1 ^ 2 - p.1.2 ^ 2 < 0 := lt_of_not_ge hneg
    have h0 : Real.sqrt (1 - p.1.1 ^ 2 - p.1.2 ^ 2) = 0 :=
      Real.sqrt_eq_zero_of_nonpos hlt.le
    rw [h0] at hsqrt
    have hsq0 : Real.sqrt (p.1.1 ^ 2 + p.1.2 ^ 2) = 0 :=
      le_antisymm hsqrt (Real.sqrt_nonneg _)
    have hsum0 : p.1.1 ^ 2 + p.1.2 ^ 2 = 0 := by
      have := congrArg (fun t : ℝ => t ^ 2) hsq0
      rw [Real.sq_sqrt (by positivity)] at this
      simpa using this
    linarith
  have hsq : Real.sqrt (p.1.1 ^ 2 + p.1.2 ^ 2) ^ 2 ≤
      Real.sqrt (1 - p.1.1 ^ 2 - p.1.2 ^ 2) ^ 2 :=
    sq_le_sq' (by linarith [Real.sqrt_nonneg (p.1.1 ^ 2 + p.1.2 ^ 2),
      Real.sqrt_nonneg (1 - p.1.1 ^ 2 - p.1.2 ^ 2)]) hsqrt
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt hnonneg] at hsq
  linarith

private lemma region5_closed : IsClosed region5 := by
  have h1 : IsClosed {p : Point5 | Real.sqrt (p.1.1 ^ 2 + p.1.2 ^ 2) ≤ p.2} := by
    simpa using (isClosed_le
      (f := fun p : Point5 => Real.sqrt (p.1.1 ^ 2 + p.1.2 ^ 2))
      (g := fun p : Point5 => p.2) (by fun_prop) (by fun_prop))
  have h2 : IsClosed {p : Point5 | p.2 ≤ Real.sqrt (1 - p.1.1 ^ 2 - p.1.2 ^ 2)} := by
    simpa using (isClosed_le
      (f := fun p : Point5 => p.2)
      (g := fun p : Point5 => Real.sqrt (1 - p.1.1 ^ 2 - p.1.2 ^ 2))
      (by fun_prop) (by fun_prop))
  have hR : region5 = {p : Point5 | Real.sqrt (p.1.1 ^ 2 + p.1.2 ^ 2) ≤ p.2} ∩
        {p : Point5 | p.2 ≤ Real.sqrt (1 - p.1.1 ^ 2 - p.1.2 ^ 2)} := by
    ext p
    simp [region5]
  rw [hR]
  exact h1.inter h2

private lemma region5_subset_box :
    region5 ⊆ ((Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) 1) := by
  intro p hp
  have hxy : p.1.1 ^ 2 + p.1.2 ^ 2 ≤ 1 / 2 := region5_mem_K5 hp
  simp only [region5, Set.mem_ofPred_eq] at hp
  rcases hp with ⟨hlow, hup⟩
  have hx2 : p.1.1 ^ 2 ≤ 1 := by linarith [sq_nonneg p.1.2]
  have hy2 : p.1.2 ^ 2 ≤ 1 := by linarith [sq_nonneg p.1.1]
  have hxabs : |p.1.1| ≤ 1 := by
    have h1 : p.1.1 ^ 2 ≤ (1 : ℝ) ^ 2 := by simpa using hx2
    simpa using sq_le_sq.mp h1
  have hyabs : |p.1.2| ≤ 1 := by
    have h1 : p.1.2 ^ 2 ≤ (1 : ℝ) ^ 2 := by simpa using hy2
    simpa using sq_le_sq.mp h1
  have hz0 : 0 ≤ p.2 := le_trans (Real.sqrt_nonneg _) hlow
  have hz1 : p.2 ≤ 1 := by
    have harg : 1 - p.1.1 ^ 2 - p.1.2 ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg p.1.1, sq_nonneg p.1.2]
    have hsqrt : Real.sqrt (1 - p.1.1 ^ 2 - p.1.2 ^ 2) ≤ Real.sqrt 1 :=
      Real.sqrt_le_sqrt harg
    have hone : Real.sqrt 1 = 1 := by norm_num
    linarith
  exact ⟨⟨abs_le.mp hxabs, abs_le.mp hyabs⟩, ⟨hz0, hz1⟩⟩

private lemma region5_compact : IsCompact region5 := by
  have hbox : IsCompact
      ((Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  exact IsCompact.of_isClosed_subset hbox region5_closed region5_subset_box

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

private noncomputable def G5 (f : ℝ → ℝ → ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  ∫ z in (Real.sqrt (q.1 ^ 2 + q.2 ^ 2))..(Real.sqrt (1 - q.1 ^ 2 - q.2 ^ 2)),
    f q.1 q.2 z

private lemma region5_integral_eq_K5 (f : ℝ → ℝ → ℝ → ℝ)
    (hf : Continuous (fun p : Point5 => f p.1.1 p.1.2 p.2)) :
    cartesian5 f = ∫ q in K5, G5 f q := by
  let F : Point5 → ℝ := fun p => f p.1.1 p.1.2 p.2
  have hRmeas : MeasurableSet region5 := region5_closed.measurableSet
  have hKmeas : MeasurableSet K5 := K5_closed.measurableSet
  have hFInt : IntegrableOn F region5 (volume : Measure Point5) :=
    hf.continuousOn.integrableOn_compact region5_compact
  have hvol : (volume : Measure Point5) =
      (volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ) :=
    Measure.volume_eq_prod (ℝ × ℝ) ℝ
  unfold cartesian5
  change (∫ p in region5, F p) = ∫ q in K5, G5 f q
  rw [hvol]
  rw [setIntegral_slice (μ := (volume : Measure (ℝ × ℝ))) (ν := (volume : Measure ℝ))
    (s := region5) hRmeas (f := F) (by simpa only [← hvol] using hFInt)]
  have hpoint : ∀ q : ℝ × ℝ,
      (∫ z in {z : ℝ | (q, z) ∈ region5}, F (q, z)) = K5.indicator (G5 f) q := by
    intro q
    by_cases hq : q ∈ K5
    · rw [Set.indicator_of_mem hq]
      have hq' : q.1 ^ 2 + q.2 ^ 2 ≤ 1 / 2 := by simpa [K5] using hq
      have hslice_eq : {z : ℝ | (q, z) ∈ region5} =
          Set.Icc (Real.sqrt (q.1 ^ 2 + q.2 ^ 2))
            (Real.sqrt (1 - q.1 ^ 2 - q.2 ^ 2)) := by
        ext z
        simp [region5]
      have hle : Real.sqrt (q.1 ^ 2 + q.2 ^ 2) ≤
          Real.sqrt (1 - q.1 ^ 2 - q.2 ^ 2) :=
        Real.sqrt_le_sqrt (by linarith)
      rw [hslice_eq, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hle]
      rfl
    · rw [Set.indicator_of_notMem hq]
      have hempty : {z : ℝ | (q, z) ∈ region5} = ∅ := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hmem
        exact hq (by simpa [K5] using region5_mem_K5 hmem)
      rw [hempty]
      simp
  calc
    (∫ q : ℝ × ℝ, ∫ z in {z : ℝ | (q, z) ∈ region5}, F (q, z))
        = ∫ q : ℝ × ℝ, K5.indicator (G5 f) q := by
          apply MeasureTheory.integral_congr_ae
          filter_upwards with q
          exact hpoint q
    _ = ∫ q in K5, G5 f q := by
          rw [MeasureTheory.integral_indicator hKmeas]

private noncomputable def rectangle5 : Set (ℝ × ℝ) :=
  Set.Ioc (0 : ℝ) R5 ×ˢ Set.Ioo (-Real.pi) Real.pi

private noncomputable def H5 (f : ℝ → ℝ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 * G5 f (polarCoord.symm p)

private noncomputable def H5_cyl (f : ℝ → ℝ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ z in p.1..Real.sqrt (1 - p.1 ^ 2),
    f (p.1 * Real.cos p.2) (p.1 * Real.sin p.2) z * p.1

private lemma polarCoord_symm_pair (p : ℝ × ℝ) :
    polarCoord.symm p = (p.1 * Real.cos p.2, p.1 * Real.sin p.2) := rfl

private lemma polar_symm_norm_sq (p : ℝ × ℝ) :
    (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
  rw [polarCoord_symm_pair]
  calc
    (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
        = p.1 ^ 2 * ((Real.cos p.2) ^ 2 + (Real.sin p.2) ^ 2) := by ring
    _ = p.1 ^ 2 := by
      have hsc : (Real.cos p.2) ^ 2 + (Real.sin p.2) ^ 2 = 1 := by
        rw [add_comm, Real.sin_sq_add_cos_sq p.2]
      rw [hsc, mul_one]

private lemma H5_eq_H5_cyl (f : ℝ → ℝ → ℝ → ℝ) (p : ℝ × ℝ) (hp : p ∈ rectangle5) :
    H5 f p = H5_cyl f p := by
  have hrpos : 0 < p.1 := hp.1.1
  unfold H5 G5 H5_cyl
  rw [polarCoord_symm_pair]
  dsimp only
  have hnorm : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 :=
    polar_symm_norm_sq p
  have harg : 1 - (p.1 * Real.cos p.2) ^ 2 - (p.1 * Real.sin p.2) ^ 2 = 1 - p.1 ^ 2 := by
    rw [show 1 - (p.1 * Real.cos p.2) ^ 2 - (p.1 * Real.sin p.2) ^ 2 =
        1 - ((p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2) by ring, hnorm]
  rw [hnorm, harg, Real.sqrt_sq hrpos.le]
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro z _
  ring

private lemma cartesian_K5_eq_rectangle (f : ℝ → ℝ → ℝ → ℝ) :
    (∫ q in K5, G5 f q) = ∫ p in rectangle5, H5_cyl f p := by
  have hKmeas : MeasurableSet K5 := K5_closed.measurableSet
  have htarget_meas : MeasurableSet polarCoord.target := polarCoord.open_target.measurableSet
  have hrect_meas : MeasurableSet rectangle5 :=
    measurableSet_Ioc.prod measurableSet_Ioo
  have hpolar := integral_comp_polarCoord_symm (f := K5.indicator (G5 f))
  calc
    (∫ q in K5, G5 f q) = ∫ q, K5.indicator (G5 f) q :=
      (MeasureTheory.integral_indicator hKmeas).symm
    _ = ∫ p in polarCoord.target, p.1 • (K5.indicator (G5 f)) (polarCoord.symm p) :=
      hpolar.symm
    _ = ∫ p in polarCoord.target, rectangle5.indicator (H5 f) p := by
      apply MeasureTheory.setIntegral_congr_fun htarget_meas
      intro p hp
      have hpT : 0 < p.1 ∧ -Real.pi < p.2 ∧ p.2 < Real.pi := by
        simpa [polarCoord_target, Set.mem_prod, Set.mem_Ioi, Set.mem_Ioo] using hp
      have hrectmem_iff : p ∈ rectangle5 ↔ p.1 ≤ R5 := by
        simp only [rectangle5, Set.mem_prod, Set.mem_Ioc, Set.mem_Ioo]
        constructor
        · intro h
          exact h.1.2
        · intro hle
          exact ⟨⟨hpT.1, hle⟩, hpT.2.1, hpT.2.2⟩
      change p.1 • (K5.indicator (G5 f)) (polarCoord.symm p) =
        rectangle5.indicator (H5 f) p
      by_cases hle : p.1 ≤ R5
      · have hs : polarCoord.symm p ∈ K5 := by
          simp only [K5, Set.mem_ofPred_eq]
          rw [polar_symm_norm_sq]
          exact sq_le_half_of_le_R5 (le_of_lt hpT.1) hle
        rw [Set.indicator_of_mem (hrectmem_iff.mpr hle), Set.indicator_of_mem hs]
        unfold H5
        rw [smul_eq_mul]
      · have hnotmem : p ∉ rectangle5 := fun hmem => hle (hrectmem_iff.mp hmem)
        have hs : polarCoord.symm p ∉ K5 := by
          intro hm
          have hm' : (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 ≤ 1 / 2 := by
            simpa [K5] using hm
          have hp2 : p.1 ^ 2 ≤ 1 / 2 := by
            rw [← polar_symm_norm_sq p]
            exact hm'
          exact hle (le_R5_of_sq_le_half hpT.1 hp2)
        rw [Set.indicator_of_notMem hnotmem, Set.indicator_of_notMem hs]
        simp
    _ = ∫ p in polarCoord.target ∩ rectangle5, H5 f p := by
      rw [MeasureTheory.setIntegral_indicator hrect_meas]
    _ = ∫ p in rectangle5, H5 f p := by
      have hsub : rectangle5 ⊆ polarCoord.target := by
        intro p hp
        simp only [rectangle5, Set.mem_prod, Set.mem_Ioc, Set.mem_Ioo,
          polarCoord_target, Set.mem_Ioi, Set.mem_Ioo] at hp ⊢
        exact ⟨hp.1.1, hp.2.1, hp.2.2⟩
      have hEq : polarCoord.target ∩ rectangle5 = rectangle5 := by
        ext p
        exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
      rw [hEq]
    _ = ∫ p in rectangle5, H5_cyl f p := by
      apply MeasureTheory.setIntegral_congr_fun hrect_meas
      intro p hp
      exact H5_eq_H5_cyl f p hp

private def cylSet5 : Set ((ℝ × ℝ) × ℝ) :=
  {u | 0 ≤ u.1.1 ∧ u.1.1 ≤ R5 ∧ -Real.pi ≤ u.1.2 ∧ u.1.2 ≤ Real.pi ∧
    u.1.1 ≤ u.2 ∧ u.2 ≤ Real.sqrt (1 - u.1.1 ^ 2)}

private lemma cylSet5_closed : IsClosed cylSet5 := by
  have h1 : IsClosed {u : (ℝ × ℝ) × ℝ | (0 : ℝ) ≤ u.1.1} :=
    isClosed_le continuous_const (by fun_prop)
  have h2 : IsClosed {u : (ℝ × ℝ) × ℝ | u.1.1 ≤ R5} :=
    isClosed_le (by fun_prop) continuous_const
  have h3 : IsClosed {u : (ℝ × ℝ) × ℝ | -Real.pi ≤ u.1.2} :=
    isClosed_le continuous_const (by fun_prop)
  have h4 : IsClosed {u : (ℝ × ℝ) × ℝ | u.1.2 ≤ Real.pi} :=
    isClosed_le (by fun_prop) continuous_const
  have h5 : IsClosed {u : (ℝ × ℝ) × ℝ | u.1.1 ≤ u.2} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have h6 : IsClosed {u : (ℝ × ℝ) × ℝ | u.2 ≤ Real.sqrt (1 - u.1.1 ^ 2)} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hEq : cylSet5 =
      {u : (ℝ × ℝ) × ℝ | (0 : ℝ) ≤ u.1.1} ∩ {u | u.1.1 ≤ R5} ∩
      {u | -Real.pi ≤ u.1.2} ∩ {u | u.1.2 ≤ Real.pi} ∩
      {u | u.1.1 ≤ u.2} ∩ {u | u.2 ≤ Real.sqrt (1 - u.1.1 ^ 2)} := by
    ext u
    simp [cylSet5, and_assoc]
  rw [hEq]
  exact ((((h1.inter h2).inter h3).inter h4).inter h5).inter h6

private lemma cylSet5_compact : IsCompact cylSet5 := by
  have hbox : IsCompact
      ((Set.Icc (0 : ℝ) R5 ×ˢ Set.Icc (-Real.pi) Real.pi) ×ˢ Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  refine IsCompact.of_isClosed_subset hbox cylSet5_closed ?_
  intro u hu
  simp only [cylSet5, Set.mem_ofPred_eq] at hu
  rcases hu with ⟨hr0, hrR, hθ0, hθ1, hz0, hz1⟩
  have hle1 : u.2 ≤ 1 := by
    have hsqrt : Real.sqrt (1 - u.1.1 ^ 2) ≤ Real.sqrt 1 :=
      Real.sqrt_le_sqrt (by nlinarith [sq_nonneg u.1.1])
    have hone : Real.sqrt 1 = 1 := by norm_num
    linarith
  exact ⟨⟨⟨hr0, hrR⟩, ⟨hθ0, hθ1⟩⟩, ⟨le_trans hr0 hz0, hle1⟩⟩

private lemma integrableOn_H5_cyl_rectangle5 (f : ℝ → ℝ → ℝ → ℝ)
    (hf : Continuous (fun p : Point5 => f p.1.1 p.1.2 p.2)) :
    IntegrableOn (H5_cyl f) rectangle5 ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  let Φ : (ℝ × ℝ) × ℝ → ℝ := fun u =>
    f (u.1.1 * Real.cos u.1.2) (u.1.1 * Real.sin u.1.2) u.2 * u.1.1
  have hΦcont : Continuous Φ := by
    have hmap : Continuous (fun u : (ℝ × ℝ) × ℝ =>
        ((u.1.1 * Real.cos u.1.2, u.1.1 * Real.sin u.1.2), u.2)) := by
      fun_prop
    exact (hf.comp hmap).mul (by fun_prop)
  have hCmeas : MeasurableSet cylSet5 := cylSet5_closed.measurableSet
  have hIntOn : IntegrableOn Φ cylSet5 (volume : Measure ((ℝ × ℝ) × ℝ)) :=
    hΦcont.continuousOn.integrableOn_compact cylSet5_compact
  have hvol : (volume : Measure ((ℝ × ℝ) × ℝ)) =
      ((volume : Measure ℝ).prod (volume : Measure ℝ)).prod (volume : Measure ℝ) := by
    rw [Measure.volume_eq_prod (ℝ × ℝ) ℝ, Measure.volume_eq_prod ℝ ℝ]
  have hIntInd : Integrable (cylSet5.indicator Φ)
      (((volume : Measure ℝ).prod (volume : Measure ℝ)).prod (volume : Measure ℝ)) := by
    rw [← hvol]
    exact (MeasureTheory.integrable_indicator_iff hCmeas).mpr hIntOn
  have hIntLeft : Integrable (fun q : ℝ × ℝ => ∫ z : ℝ, cylSet5.indicator Φ (q, z))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    hIntInd.integral_prod_left
  have hrect_meas : MeasurableSet rectangle5 := measurableSet_Ioc.prod measurableSet_Ioo
  refine hIntLeft.integrableOn.congr_fun ?_ hrect_meas
  intro q hq
  simp only [rectangle5, Set.mem_prod, Set.mem_Ioc, Set.mem_Ioo] at hq
  rcases hq with ⟨⟨hr0, hrR⟩, ⟨hθ0, hθ1⟩⟩
  have hslice : {z : ℝ | (q, z) ∈ cylSet5} = Set.Icc q.1 (Real.sqrt (1 - q.1 ^ 2)) := by
    ext z
    simp only [cylSet5, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨_, _, _, _, hz0, hz1⟩; exact ⟨hz0, hz1⟩
    · rintro ⟨hz0, hz1⟩
      exact ⟨hr0.le, hrR, hθ0.le, hθ1.le, hz0, hz1⟩
  have hfun : (fun z : ℝ => cylSet5.indicator Φ (q, z)) =
      (Set.Icc q.1 (Real.sqrt (1 - q.1 ^ 2))).indicator (fun z => Φ (q, z)) := by
    ext z
    have hiff : (q, z) ∈ cylSet5 ↔ z ∈ Set.Icc q.1 (Real.sqrt (1 - q.1 ^ 2)) := by
      rw [← hslice]; rfl
    by_cases h : (q, z) ∈ cylSet5
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.mp h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun hm => h (hiff.mpr hm))]
  have hle : q.1 ≤ Real.sqrt (1 - q.1 ^ 2) := by
    have hr2 : q.1 ^ 2 ≤ 1 / 2 := sq_le_half_of_le_R5 hr0.le hrR
    rw [Real.le_sqrt hr0.le (by linarith)]
    linarith
  dsimp only
  rw [hfun, MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  rfl

private lemma setIntegral_prod_symm5
    {s t : Set ℝ} {f : ℝ × ℝ → ℝ}
    (hf : IntegrableOn f (s ×ˢ t) ((volume : Measure ℝ).prod (volume : Measure ℝ))) :
    ∫ p in s ×ˢ t, f p ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) =
      ∫ y in t, ∫ x in s, f (x, y) := by
  rw [← Measure.prod_restrict]
  have hf' : Integrable f
      (((volume : Measure ℝ).restrict s).prod ((volume : Measure ℝ).restrict t)) := by
    rw [Measure.prod_restrict]
    exact hf
  exact MeasureTheory.integral_prod_symm f hf'

private lemma cartesian5_eq_cylindrical5 (f : ℝ → ℝ → ℝ → ℝ)
    (hf : Continuous (fun p : Point5 => f p.1.1 p.1.2 p.2)) :
    cartesian5 f = cylindrical5 f := by
  have hIntRect := integrableOn_H5_cyl_rectangle5 f hf
  have hvolpair : (volume : Measure (ℝ × ℝ)) =
      (volume : Measure ℝ).prod (volume : Measure ℝ) := Measure.volume_eq_prod ℝ ℝ
  have hswap : (∫ p in rectangle5, H5_cyl f p) =
      ∫ θ in Set.Ioo (-Real.pi) Real.pi, ∫ r in Set.Ioc (0 : ℝ) R5, H5_cyl f (r, θ) := by
    rw [hvolpair]
    exact setIntegral_prod_symm5 hIntRect
  have hiter : (∫ θ in Set.Ioo (-Real.pi) Real.pi, ∫ r in Set.Ioc (0 : ℝ) R5, H5_cyl f (r, θ)) =
      ∫ θ in (-Real.pi)..Real.pi, ∫ r in (0 : ℝ)..R5, H5_cyl f (r, θ) := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
    apply intervalIntegral.integral_congr
    intro θ _
    dsimp only
    rw [← intervalIntegral.integral_of_le R5_nonneg]
  let g : ℝ → ℝ := fun θ => ∫ r in (0 : ℝ)..R5, H5_cyl f (r, θ)
  have hper : Function.Periodic g (2 * Real.pi) := by
    intro θ
    dsimp [g, H5_cyl]
    apply intervalIntegral.integral_congr
    intro r _
    apply intervalIntegral.integral_congr
    intro z _
    rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hshift : (∫ θ in (-Real.pi)..Real.pi, g θ) = ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
    have h := hper.intervalIntegral_add_eq (-Real.pi) (0 : ℝ)
    simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using h
  calc
    cartesian5 f = ∫ q in K5, G5 f q := region5_integral_eq_K5 f hf
    _ = ∫ p in rectangle5, H5_cyl f p := cartesian_K5_eq_rectangle f
    _ = ∫ θ in (-Real.pi)..Real.pi, g θ := by rw [hswap, hiter]
    _ = ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := hshift
    _ = cylindrical5 f := rfl

private def D5_zr : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 ^ 2 + p.2 ^ 2 < 1}

private lemma D5_zr_isOpen : IsOpen D5_zr := by
  have h1 : IsOpen {p : ℝ × ℝ | (0 : ℝ) < p.2} :=
    isOpen_lt continuous_const (by fun_prop)
  have h2 : IsOpen {p : ℝ × ℝ | p.2 < p.1} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  have h3 : IsOpen {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < (1 : ℝ)} :=
    isOpen_lt (by fun_prop) continuous_const
  have hEq : D5_zr = {p : ℝ × ℝ | (0 : ℝ) < p.2} ∩ {p | p.2 < p.1} ∩
      {p | p.1 ^ 2 + p.2 ^ 2 < (1 : ℝ)} := by
    ext p
    simp [D5_zr, and_assoc]
  rw [hEq]
  exact (h1.inter h2).inter h3

private lemma D5_zr_subset_box : D5_zr ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  intro p hp
  simp only [D5_zr, Set.mem_ofPred_eq] at hp
  rcases hp with ⟨hr0, hrz, hsq⟩
  have hz0 : 0 < p.1 := lt_trans hr0 hrz
  have hz1 : p.1 < 1 := by nlinarith [sq_nonneg p.2, hz0]
  have hr1 : p.2 < 1 := lt_trans hrz hz1
  exact ⟨⟨hz0.le, hz1.le⟩, ⟨hr0.le, hr1.le⟩⟩

private noncomputable def rectSph5 : Set (ℝ × ℝ) :=
  Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) (Real.pi / 4)

private lemma sin_pos_iff_pos_on_Ioo_neg_pi_pi {φ : ℝ} (h1 : -Real.pi < φ) (h2 : φ < Real.pi) :
    0 < Real.sin φ ↔ 0 < φ := by
  constructor
  · intro hsin
    by_contra hle
    have hφ : φ ≤ 0 := le_of_not_gt hle
    rcases eq_or_lt_of_le hφ with rfl | hneg
    · simp at hsin
    · have hpos : 0 < Real.sin (-φ) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      rw [Real.sin_neg] at hpos
      linarith
  · intro hpos
    exact Real.sin_pos_of_pos_of_lt_pi hpos h2

private lemma sin_lt_cos_iff_lt_pi_div_four {φ : ℝ} (h0 : 0 < φ) (hpi : φ < Real.pi) :
    Real.sin φ < Real.cos φ ↔ φ < Real.pi / 4 := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  constructor
  · intro hlt
    by_contra hge
    have hle : Real.pi / 4 ≤ φ := le_of_not_gt hge
    by_cases hhalf : φ ≤ Real.pi / 2
    · have hsin_ge : Real.sin (Real.pi / 4) ≤ Real.sin φ :=
        Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith, by linarith⟩ ⟨by linarith, hhalf⟩ hle
      have hcos_le : Real.cos φ ≤ Real.cos (Real.pi / 4) :=
        Real.strictAntiOn_cos.antitoneOn
          ⟨by linarith, by linarith⟩ ⟨h0.le, hpi.le⟩ hle
      rw [Real.sin_pi_div_four] at hsin_ge
      rw [Real.cos_pi_div_four] at hcos_le
      linarith
    · have hgt : Real.pi / 2 < φ := lt_of_not_ge hhalf
      have hcos_neg : Real.cos φ < 0 := by
        have := Real.strictAntiOn_cos
          ⟨by linarith, by linarith⟩ ⟨h0.le, hpi.le⟩ hgt
        simpa [Real.cos_pi_div_two] using this
      have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi h0 hpi
      linarith
  · intro hlt
    have hsin_lt : Real.sin φ < Real.sin (Real.pi / 4) :=
      Real.strictMonoOn_sin
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hlt
    have hcos_gt : Real.cos (Real.pi / 4) < Real.cos φ :=
      Real.strictAntiOn_cos
        ⟨h0.le, hpi.le⟩ ⟨by linarith, by linarith⟩ hlt
    rw [Real.sin_pi_div_four] at hsin_lt
    rw [Real.cos_pi_div_four] at hcos_gt
    linarith

private lemma polar_mem_D5_zr_iff {q : ℝ × ℝ} (hq : q ∈ polarCoord.target) :
    polarCoord.symm q ∈ D5_zr ↔ q ∈ rectSph5 := by
  have hqT : 0 < q.1 ∧ -Real.pi < q.2 ∧ q.2 < Real.pi := by
    simpa [polarCoord_target, Set.mem_prod, Set.mem_Ioi, Set.mem_Ioo] using hq
  rcases hqT with ⟨hρ0, hφ_lo, hφ_hi⟩
  simp only [D5_zr, rectSph5, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ioo]
  rw [polar_symm_norm_sq, polarCoord_symm_pair]
  dsimp only
  constructor
  · rintro ⟨hsin_mul, hlt_mul, hρsq⟩
    have hsin : 0 < Real.sin q.2 := pos_of_mul_pos_right hsin_mul hρ0.le
    have hφ0 : 0 < q.2 := (sin_pos_iff_pos_on_Ioo_neg_pi_pi hφ_lo hφ_hi).mp hsin
    have hsc : Real.sin q.2 < Real.cos q.2 := by nlinarith [hρ0, hlt_mul]
    have hφ4 : q.2 < Real.pi / 4 := (sin_lt_cos_iff_lt_pi_div_four hφ0 hφ_hi).mp hsc
    have hρ1 : q.1 < 1 := by nlinarith [hρ0, hρsq]
    exact ⟨⟨hρ0, hρ1⟩, ⟨hφ0, hφ4⟩⟩
  · rintro ⟨⟨_, hρ1⟩, ⟨hφ0, hφ4⟩⟩
    have hsin : 0 < Real.sin q.2 := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [Real.pi_pos])
    have hsc : Real.sin q.2 < Real.cos q.2 :=
      (sin_lt_cos_iff_lt_pi_div_four hφ0 (by linarith [Real.pi_pos])).mpr hφ4
    exact ⟨mul_pos hρ0 hsin, mul_lt_mul_of_pos_left hsc hρ0, by nlinarith [hρ0, hρ1]⟩

private lemma zr_slice_integral (g : ℝ × ℝ → ℝ) (hg : Continuous g) :
    (∫ p in D5_zr, g p) =
      ∫ r in (0 : ℝ)..R5, ∫ z in r..Real.sqrt (1 - r ^ 2), g (z, r) := by
  have hDmeas : MeasurableSet D5_zr := D5_zr_isOpen.measurableSet
  have hIntD : IntegrableOn g D5_zr (volume : Measure (ℝ × ℝ)) :=
    (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      D5_zr_subset_box
  have hvol : (volume : Measure (ℝ × ℝ)) =
      (volume : Measure ℝ).prod (volume : Measure ℝ) := Measure.volume_eq_prod ℝ ℝ
  have hIntInd : Integrable (D5_zr.indicator g)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [← hvol]
    exact (MeasureTheory.integrable_indicator_iff hDmeas).mpr hIntD
  have hpoint : ∀ r : ℝ,
      (∫ z : ℝ, D5_zr.indicator g (z, r)) =
        (Set.Ioo (0 : ℝ) R5).indicator
          (fun r : ℝ => ∫ z in r..Real.sqrt (1 - r ^ 2), g (z, r)) r := by
    intro r
    by_cases hr : r ∈ Set.Ioo (0 : ℝ) R5
    · rw [Set.indicator_of_mem hr]
      rcases hr with ⟨hr0, hrR⟩
      have hr2 : r ^ 2 < 1 / 2 := sq_lt_half_of_lt_R5 hr0 hrR
      have hslice : {z : ℝ | (z, r) ∈ D5_zr} = Set.Ioo r (Real.sqrt (1 - r ^ 2)) := by
        ext z
        simp only [D5_zr, Set.mem_ofPred_eq, Set.mem_Ioo]
        constructor
        · rintro ⟨_, hrz, hsq⟩
          refine ⟨hrz, ?_⟩
          rw [Real.lt_sqrt (lt_trans hr0 hrz).le]
          linarith
        · rintro ⟨hrz, hzsq⟩
          refine ⟨hr0, hrz, ?_⟩
          have hz2 : z ^ 2 < 1 - r ^ 2 := (Real.lt_sqrt (lt_trans hr0 hrz).le).mp hzsq
          linarith
      have hfun : (fun z : ℝ => D5_zr.indicator g (z, r)) =
          (Set.Ioo r (Real.sqrt (1 - r ^ 2))).indicator (fun z => g (z, r)) := by
        ext z
        have hiff : (z, r) ∈ D5_zr ↔ z ∈ Set.Ioo r (Real.sqrt (1 - r ^ 2)) := by
          rw [← hslice]; rfl
        by_cases h : (z, r) ∈ D5_zr
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.mp h)]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun hm => h (hiff.mpr hm))]
      have hle : r ≤ Real.sqrt (1 - r ^ 2) := by
        rw [Real.le_sqrt hr0.le (by linarith)]
        linarith
      rw [hfun, MeasureTheory.integral_indicator measurableSet_Ioo,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hle]
    · rw [Set.indicator_of_notMem hr]
      have hzero : ∀ z : ℝ, D5_zr.indicator g (z, r) = 0 := by
        intro z
        apply Set.indicator_of_notMem
        intro hmem
        simp only [D5_zr, Set.mem_ofPred_eq] at hmem
        rcases hmem with ⟨hr0, hrz, hsq⟩
        have hr2 : r ^ 2 < 1 / 2 := by nlinarith [hr0, hrz, hsq]
        exact hr ⟨hr0, lt_R5_of_sq_lt_half hr0 hr2⟩
      simp [hzero]
  calc
    (∫ p in D5_zr, g p) = ∫ p, D5_zr.indicator g p :=
      (MeasureTheory.integral_indicator hDmeas).symm
    _ = ∫ r : ℝ, ∫ z : ℝ, D5_zr.indicator g (z, r) := by
      rw [hvol]
      exact MeasureTheory.integral_prod_symm (D5_zr.indicator g) hIntInd
    _ = ∫ r : ℝ, (Set.Ioo (0 : ℝ) R5).indicator
          (fun r : ℝ => ∫ z in r..Real.sqrt (1 - r ^ 2), g (z, r)) r := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards with r
      exact hpoint r
    _ = ∫ r in Set.Ioo (0 : ℝ) R5, ∫ z in r..Real.sqrt (1 - r ^ 2), g (z, r) := by
      rw [MeasureTheory.integral_indicator measurableSet_Ioo]
    _ = ∫ r in (0 : ℝ)..R5, ∫ z in r..Real.sqrt (1 - r ^ 2), g (z, r) := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le R5_nonneg]

private lemma zr_polar_integral (g : ℝ × ℝ → ℝ) (hg : Continuous g) :
    (∫ p in D5_zr, g p) =
      ∫ φ in (0 : ℝ)..(Real.pi / 4),
        ∫ ρ in (0 : ℝ)..1, ρ * g (ρ * Real.cos φ, ρ * Real.sin φ) := by
  have hDmeas : MeasurableSet D5_zr := D5_zr_isOpen.measurableSet
  have htarget_meas : MeasurableSet polarCoord.target := polarCoord.open_target.measurableSet
  have hrect_meas : MeasurableSet rectSph5 := measurableSet_Ioo.prod measurableSet_Ioo
  let K : ℝ × ℝ → ℝ := fun q => q.1 * g (polarCoord.symm q)
  have hKcont : Continuous K :=
    continuous_fst.mul (hg.comp continuous_polarCoord_symm)
  have hKInt : IntegrableOn K rectSph5 ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    have hcomp : IntegrableOn K (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (Real.pi / 4))
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
      hKcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    refine hcomp.mono_set ?_
    intro q hq
    exact ⟨⟨hq.1.1.le, hq.1.2.le⟩, ⟨hq.2.1.le, hq.2.2.le⟩⟩
  have hpolar := integral_comp_polarCoord_symm (f := D5_zr.indicator g)
  have hsub : rectSph5 ⊆ polarCoord.target := by
    intro q hq
    simp only [rectSph5, polarCoord_target, Set.mem_prod, Set.mem_Ioo, Set.mem_Ioi] at hq ⊢
    exact ⟨hq.1.1, by linarith [Real.pi_pos, hq.2.1], by linarith [Real.pi_pos, hq.2.2]⟩
  have hvolpair : (volume : Measure (ℝ × ℝ)) =
      (volume : Measure ℝ).prod (volume : Measure ℝ) := Measure.volume_eq_prod ℝ ℝ
  calc
    (∫ p in D5_zr, g p) = ∫ p, D5_zr.indicator g p :=
      (MeasureTheory.integral_indicator hDmeas).symm
    _ = ∫ q in polarCoord.target, q.1 • (D5_zr.indicator g) (polarCoord.symm q) :=
      hpolar.symm
    _ = ∫ q in polarCoord.target, rectSph5.indicator K q := by
      apply MeasureTheory.setIntegral_congr_fun htarget_meas
      intro q hq
      dsimp only
      have hiff := polar_mem_D5_zr_iff hq
      by_cases hm : q ∈ rectSph5
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hiff.mpr hm), smul_eq_mul]
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (fun h => hm (hiff.mp h)),
          smul_zero]
    _ = ∫ q in polarCoord.target ∩ rectSph5, K q := by
      rw [MeasureTheory.setIntegral_indicator hrect_meas]
    _ = ∫ q in rectSph5, K q := by
      have hEq : polarCoord.target ∩ rectSph5 = rectSph5 := by
        ext q
        exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
      rw [hEq]
    _ = ∫ φ in Set.Ioo (0 : ℝ) (Real.pi / 4), ∫ ρ in Set.Ioo (0 : ℝ) 1, K (ρ, φ) := by
      rw [hvolpair]
      exact setIntegral_prod_symm5 hKInt
    _ = ∫ φ in (0 : ℝ)..(Real.pi / 4),
          ∫ ρ in (0 : ℝ)..1, ρ * g (ρ * Real.cos φ, ρ * Real.sin φ) := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : (0 : ℝ) ≤ Real.pi / 4)]
      apply intervalIntegral.integral_congr
      intro φ _
      dsimp only
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      rfl

private lemma cylindrical5_eq_spherical5 (f : ℝ → ℝ → ℝ → ℝ)
    (hf : Continuous (fun p : Point5 => f p.1.1 p.1.2 p.2)) :
    cylindrical5 f = spherical5 f := by
  unfold cylindrical5 spherical5
  apply intervalIntegral.integral_congr
  intro θ _
  let g : ℝ × ℝ → ℝ := fun p => f (p.2 * Real.cos θ) (p.2 * Real.sin θ) p.1 * p.2
  have hg : Continuous g := by
    have hmap : Continuous (fun p : ℝ × ℝ =>
        ((p.2 * Real.cos θ, p.2 * Real.sin θ), p.1)) := by
      fun_prop
    exact (hf.comp hmap).mul continuous_snd
  have h1 := zr_slice_integral g hg
  have h2 := zr_polar_integral g hg
  calc
    (∫ r in (0 : ℝ)..(Real.sqrt 2 / 2),
        ∫ z in r..Real.sqrt (1 - r ^ 2), f (r * Real.cos θ) (r * Real.sin θ) z * r)
        = ∫ p in D5_zr, g p := h1.symm
    _ = ∫ φ in (0 : ℝ)..(Real.pi / 4),
          ∫ ρ in (0 : ℝ)..1, ρ * g (ρ * Real.cos φ, ρ * Real.sin φ) := h2
    _ = ∫ φ in (0 : ℝ)..(Real.pi / 4),
          ∫ ρ in (0 : ℝ)..1,
            f (ρ * Real.sin φ * Real.cos θ) (ρ * Real.sin φ * Real.sin θ) (ρ * Real.cos φ) *
              (ρ ^ 2 * Real.sin φ) := by
      apply intervalIntegral.integral_congr
      intro φ _
      apply intervalIntegral.integral_congr
      intro ρ _
      dsimp [g]
      ring

private noncomputable def S5A (φ : ℝ) : ℝ := (Real.sin φ) ^ 2 / 4

private noncomputable def S5B (φ : ℝ) : ℝ := Real.sin φ * Real.cos φ / 4

private lemma continuous_S5A : Continuous S5A := by
  unfold S5A
  fun_prop

private lemma continuous_S5B : Continuous S5B := by
  unfold S5B
  fun_prop

private lemma spherical_rho_inner (θ φ : ℝ) :
    (∫ ρ in (0 : ℝ)..1,
      (ρ * Real.sin φ * Real.cos θ + ρ * Real.cos φ) *
        (ρ ^ 2 * Real.sin φ)) =
      Real.cos θ * S5A φ + S5B φ := by
  have hcongr :
      (∫ ρ in (0 : ℝ)..1,
        (ρ * Real.sin φ * Real.cos θ + ρ * Real.cos φ) *
          (ρ ^ 2 * Real.sin φ)) =
        ∫ ρ in (0 : ℝ)..1,
          ρ ^ 3 * ((Real.sin φ) ^ 2 * Real.cos θ +
            Real.sin φ * Real.cos φ) := by
    apply intervalIntegral.integral_congr
    intro ρ _
    ring
  rw [hcongr]
  rw [intervalIntegral.integral_mul_const, integral_pow]
  unfold S5A S5B
  norm_num
  ring

private lemma integral_S5B :
    (∫ φ in (0 : ℝ)..(Real.pi / 4), S5B φ) = 1 / 16 := by
  have hderiv : ∀ φ ∈ Set.uIcc (0 : ℝ) (Real.pi / 4),
      HasDerivAt (fun x : ℝ => (1 / 8) * (Real.sin x) ^ 2) (S5B φ) φ := by
    intro φ _
    have hsin : HasDerivAt Real.sin (Real.cos φ) φ := Real.hasDerivAt_sin φ
    have hsq : HasDerivAt (fun x : ℝ => (Real.sin x) ^ 2)
        (2 * Real.sin φ * Real.cos φ) φ := by
      have h := hsin.pow 2
      convert h using 1
      ring
    have hmul := hsq.const_mul (1 / 8)
    convert hmul using 1
    unfold S5B
    ring
  have hint : IntervalIntegrable S5B volume (0 : ℝ) (Real.pi / 4) :=
    continuous_S5B.intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hsin2 : (Real.sin (Real.pi / 4)) ^ 2 = 1 / 2 := by
    rw [Real.sin_pi_div_four]
    calc
      (Real.sqrt 2 / 2) ^ 2 = (Real.sqrt 2) ^ 2 / 4 := by ring
      _ = 2 / 4 := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      _ = 1 / 2 := by norm_num
  rw [hsin2, Real.sin_zero]
  norm_num

private lemma integral_cos_mul_add_const_zero_two_pi (C D : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ * C + D)) =
      2 * Real.pi * D := by
  have hcosInt : IntervalIntegrable (fun θ : ℝ => Real.cos θ * C)
      volume (0 : ℝ) (2 * Real.pi) :=
    (by fun_prop : Continuous fun θ : ℝ => Real.cos θ * C).intervalIntegrable _ _
  have hconstInt : IntervalIntegrable (fun _ : ℝ => D)
      volume (0 : ℝ) (2 * Real.pi) :=
    (continuous_const : Continuous fun _ : ℝ => D).intervalIntegrable _ _
  have hcosval : (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ) = 0 := by
    rw [integral_cos, Real.sin_two_pi, Real.sin_zero, sub_zero]
  rw [intervalIntegral.integral_add hcosInt hconstInt]
  rw [intervalIntegral.integral_mul_const, hcosval, zero_mul, zero_add,
    intervalIntegral.integral_const]
  simp only [smul_eq_mul, sub_zero]

private lemma spherical5_integrand5_eq_pi_div_eight :
    spherical5 integrand5 = Real.pi / 8 := by
  unfold spherical5 integrand5
  have h1 :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ φ in (0 : ℝ)..(Real.pi / 4),
          ∫ ρ in (0 : ℝ)..1,
            (ρ * Real.sin φ * Real.cos θ + ρ * Real.cos φ) *
              (ρ ^ 2 * Real.sin φ)) =
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ φ in (0 : ℝ)..(Real.pi / 4),
          (Real.cos θ * S5A φ + S5B φ)) := by
    apply intervalIntegral.integral_congr
    intro θ _
    apply intervalIntegral.integral_congr
    intro φ _
    exact spherical_rho_inner θ φ
  let SC : ℝ := ∫ φ in (0 : ℝ)..(Real.pi / 4), S5A φ
  let SD : ℝ := ∫ φ in (0 : ℝ)..(Real.pi / 4), S5B φ
  have hSD : SD = 1 / 16 := by
    simpa [SD] using integral_S5B
  have h2 :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ φ in (0 : ℝ)..(Real.pi / 4),
          (Real.cos θ * S5A φ + S5B φ)) =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ * SC + SD)) := by
    apply intervalIntegral.integral_congr
    intro θ _
    dsimp only
    have hSA : IntervalIntegrable (fun φ : ℝ => Real.cos θ * S5A φ)
        volume (0 : ℝ) (Real.pi / 4) :=
      ((continuous_const : Continuous fun _ : ℝ => Real.cos θ).mul
        continuous_S5A).intervalIntegrable _ _
    have hSB : IntervalIntegrable S5B volume (0 : ℝ) (Real.pi / 4) :=
      continuous_S5B.intervalIntegrable _ _
    rw [intervalIntegral.integral_add hSA hSB]
    rw [intervalIntegral.integral_const_mul]
  rw [h1, h2, integral_cos_mul_add_const_zero_two_pi, hSD]
  ring

theorem p5_1 : p5_1_stmt :=
  fun f hf => cartesian5_eq_cylindrical5 f hf

theorem p5_2 : p5_2_stmt :=
  fun f hf => (cartesian5_eq_cylindrical5 f hf).trans (cylindrical5_eq_spherical5 f hf)

theorem p5 : p5_stmt := by
  refine ⟨p5_1, p5_2, ?_⟩
  have hcont : Continuous (fun p : Point5 => integrand5 p.1.1 p.1.2 p.2) := by
    unfold integrand5
    fun_prop
  rw [p5_2 integrand5 hcont]
  exact spherical5_integrand5_eq_pi_div_eight

end

end awesome_exams.ma127.final.y2019_spring.p5
