module

public import awesome_exams.ma127.final.y2019_spring.p8.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2019_spring.p8

open MeasureTheory Filter Set
open scoped Topology Interval

public section

private def K28 : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ 2 ∧ 0 ≤ q.2 ∧ q.2 ≤ Real.sqrt q.1}

private lemma sqrt_le_two_of_le_two {x : ℝ} (hx : x ≤ 2) : Real.sqrt x ≤ 2 := by
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hle4 : x ≤ 4 := by linarith
  rw [← h4]
  exact Real.sqrt_le_sqrt hle4

private lemma K28_closed : IsClosed K28 := by
  have h1 : IsClosed {q : ℝ × ℝ | 0 ≤ q.1} := by
    simpa using (isClosed_le (f := fun _ : ℝ × ℝ => (0 : ℝ))
      (g := fun q : ℝ × ℝ => q.1) continuous_const (by fun_prop))
  have h2 : IsClosed {q : ℝ × ℝ | q.1 ≤ 2} := by
    simpa using (isClosed_le (f := fun q : ℝ × ℝ => q.1)
      (g := fun _ : ℝ × ℝ => (2 : ℝ)) (by fun_prop) continuous_const)
  have h3 : IsClosed {q : ℝ × ℝ | 0 ≤ q.2} := by
    simpa using (isClosed_le (f := fun _ : ℝ × ℝ => (0 : ℝ))
      (g := fun q : ℝ × ℝ => q.2) continuous_const (by fun_prop))
  have h4 : IsClosed {q : ℝ × ℝ | q.2 ≤ Real.sqrt q.1} := by
    simpa using (isClosed_le (f := fun q : ℝ × ℝ => q.2)
      (g := fun q : ℝ × ℝ => Real.sqrt q.1) (by fun_prop) (by fun_prop))
  have hK : K28 = {q : ℝ × ℝ | 0 ≤ q.1} ∩ {q | q.1 ≤ 2} ∩
      {q | 0 ≤ q.2} ∩ {q | q.2 ≤ Real.sqrt q.1} := by
    ext q
    simp [K28, and_assoc]
  rw [hK]
  exact ((h1.inter h2).inter h3).inter h4

private lemma K28_compact : IsCompact K28 := by
  let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 2
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  refine IsCompact.of_isClosed_subset hK K28_closed ?_
  intro q hq
  simp only [K28, Set.mem_ofPred_eq] at hq
  rcases hq with ⟨h0, h2, h3, h4⟩
  refine ⟨⟨h0, h2⟩, ⟨h3, ?_⟩⟩
  exact le_trans h4 (sqrt_le_two_of_le_two h2)

private lemma region8_closed : IsClosed region8 := by
  have h0 : IsClosed {p : (ℝ × ℝ) × ℝ | 0 ≤ p.1.1} := by
    simpa using (isClosed_le (f := fun _ : (ℝ × ℝ) × ℝ => (0 : ℝ))
      (g := fun p : (ℝ × ℝ) × ℝ => p.1.1) continuous_const (by fun_prop))
  have h1 : IsClosed {p : (ℝ × ℝ) × ℝ | p.1.1 ≤ 2} := by
    simpa using (isClosed_le (f := fun p : (ℝ × ℝ) × ℝ => p.1.1)
      (g := fun _ : (ℝ × ℝ) × ℝ => (2 : ℝ)) (by fun_prop) continuous_const)
  have h2 : IsClosed {p : (ℝ × ℝ) × ℝ | 0 ≤ p.1.2} := by
    simpa using (isClosed_le (f := fun _ : (ℝ × ℝ) × ℝ => (0 : ℝ))
      (g := fun p : (ℝ × ℝ) × ℝ => p.1.2) continuous_const (by fun_prop))
  have h3 : IsClosed {p : (ℝ × ℝ) × ℝ | p.1.2 ≤ Real.sqrt p.1.1} := by
    simpa using (isClosed_le (f := fun p : (ℝ × ℝ) × ℝ => p.1.2)
      (g := fun p : (ℝ × ℝ) × ℝ => Real.sqrt p.1.1) (by fun_prop) (by fun_prop))
  have h4 : IsClosed {p : (ℝ × ℝ) × ℝ | 0 ≤ p.2} := by
    simpa using (isClosed_le (f := fun _ : (ℝ × ℝ) × ℝ => (0 : ℝ))
      (g := fun p : (ℝ × ℝ) × ℝ => p.2) continuous_const (by fun_prop))
  have h5 : IsClosed {p : (ℝ × ℝ) × ℝ | p.2 ≤ 4 - (p.1.1) ^ 2} := by
    simpa using (isClosed_le (f := fun p : (ℝ × ℝ) × ℝ => p.2)
      (g := fun p : (ℝ × ℝ) × ℝ => 4 - (p.1.1) ^ 2) (by fun_prop) (by fun_prop))
  have hR : region8 = {p : (ℝ × ℝ) × ℝ | 0 ≤ p.1.1} ∩
      {p | p.1.1 ≤ 2} ∩ {p | 0 ≤ p.1.2} ∩
        {p | p.1.2 ≤ Real.sqrt p.1.1} ∩
          {p | 0 ≤ p.2} ∩ {p | p.2 ≤ 4 - (p.1.1) ^ 2} := by
    ext p
    simp [region8, and_assoc]
  rw [hR]
  exact ((((h0.inter h1).inter h2).inter h3).inter h4).inter h5

private lemma region8_subset_box :
    region8 ⊆ ((Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 2) ×ˢ Set.Icc (0 : ℝ) 4) := by
  intro p hp
  simp only [region8, Set.mem_ofPred_eq] at hp
  rcases hp with ⟨hx0, hx2, hy0, hy, hz0, hz⟩
  refine ⟨⟨⟨hx0, hx2⟩, ⟨hy0, ?_⟩⟩, ⟨hz0, ?_⟩⟩
  · exact le_trans hy (sqrt_le_two_of_le_two hx2)
  · nlinarith [sq_nonneg p.1.1]

private lemma region8_compact : IsCompact region8 := by
  have hbox : IsCompact ((Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 2) ×ˢ Set.Icc (0 : ℝ) 4) :=
    (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  exact IsCompact.of_isClosed_subset hbox region8_closed region8_subset_box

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

private lemma K28_integral_eq_iterated {H : ℝ × ℝ → ℝ} (hH : Continuous H) :
    (∫ q in K28, H q) =
      ∫ x in (0 : ℝ)..2, ∫ y in (0 : ℝ)..(Real.sqrt x), H (x, y) := by
  have hKmeas : MeasurableSet K28 := K28_closed.measurableSet
  have hHInt : IntegrableOn H K28 (volume : Measure (ℝ × ℝ)) :=
    hH.continuousOn.integrableOn_compact K28_compact
  have hvol : (volume : Measure (ℝ × ℝ)) =
      (volume : Measure ℝ).prod (volume : Measure ℝ) := Measure.volume_eq_prod ℝ ℝ
  rw [hvol]
  rw [setIntegral_slice (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (s := K28) hKmeas (f := H) (by simpa only [← hvol] using hHInt)]
  have hpoint : ∀ x : ℝ,
      (∫ y in {y : ℝ | (x, y) ∈ K28}, H (x, y)) =
        (Set.Icc (0 : ℝ) 2).indicator
          (fun x : ℝ => ∫ y in (0 : ℝ)..(Real.sqrt x), H (x, y)) x := by
    intro x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 2
    · rw [Set.indicator_of_mem hx]
      have hslice_eq : {y : ℝ | (x, y) ∈ K28} = Set.Icc 0 (Real.sqrt x) := by
        ext y
        simp only [K28, Set.mem_ofPred_eq, Set.mem_Icc]
        constructor
        · rintro ⟨_, _, h3, h4⟩
          exact ⟨h3, h4⟩
        · intro hy
          exact ⟨hx.1, hx.2, hy.1, hy.2⟩
      have hle : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
      rw [hslice_eq, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hle]
    · rw [Set.indicator_of_notMem hx]
      have hempty : {y : ℝ | (x, y) ∈ K28} = ∅ := by
        ext y
        simp only [K28, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h0, h2, _, _⟩
        exact hx ⟨h0, h2⟩
      rw [hempty]
      simp
  calc
    (∫ x : ℝ, ∫ y in {y : ℝ | (x, y) ∈ K28}, H (x, y))
        = ∫ x : ℝ, (Set.Icc (0 : ℝ) 2).indicator
            (fun x : ℝ => ∫ y in (0 : ℝ)..(Real.sqrt x), H (x, y)) x := by
          apply MeasureTheory.integral_congr_ae
          filter_upwards with x
          exact hpoint x
    _ = ∫ x in Set.Icc (0 : ℝ) 2, ∫ y in (0 : ℝ)..(Real.sqrt x), H (x, y) := by
          rw [MeasureTheory.integral_indicator measurableSet_Icc]
    _ = ∫ x in (0 : ℝ)..2, ∫ y in (0 : ℝ)..(Real.sqrt x), H (x, y) := by
          rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le (zero_le_two : (0 : ℝ) ≤ 2)]

private lemma region8_integral_eq_K28 (F : (ℝ × ℝ) × ℝ → ℝ) (hF : Continuous F)
    (G : ℝ × ℝ → ℝ)
    (hslice : ∀ q ∈ K28,
      (∫ z in (0 : ℝ)..(4 - q.1 ^ 2), F (q, z)) = G q) :
    (∫ p in region8, F p) = ∫ q in K28, G q := by
  have hRmeas : MeasurableSet region8 := region8_closed.measurableSet
  have hKmeas : MeasurableSet K28 := K28_closed.measurableSet
  have hFInt : IntegrableOn F region8 (volume : Measure ((ℝ × ℝ) × ℝ)) :=
    hF.continuousOn.integrableOn_compact region8_compact
  have hvol : (volume : Measure ((ℝ × ℝ) × ℝ)) =
      (volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ) :=
    Measure.volume_eq_prod (ℝ × ℝ) ℝ
  have hvolpair : (volume : Measure (ℝ × ℝ)) =
      (volume : Measure ℝ).prod (volume : Measure ℝ) := Measure.volume_eq_prod ℝ ℝ
  rw [hvol]
  rw [setIntegral_slice (μ := (volume : Measure (ℝ × ℝ))) (ν := (volume : Measure ℝ))
    (s := region8) hRmeas (f := F) (by simpa only [← hvol] using hFInt)]
  have hpoint : ∀ q : ℝ × ℝ,
      (∫ z in {z : ℝ | (q, z) ∈ region8}, F (q, z)) =
        K28.indicator G q := by
    intro q
    by_cases hq : q ∈ K28
    · rw [Set.indicator_of_mem hq]
      have hq' : 0 ≤ q.1 ∧ q.1 ≤ 2 ∧ 0 ≤ q.2 ∧ q.2 ≤ Real.sqrt q.1 := by
        simpa [K28] using hq
      have hslice_eq : {z : ℝ | (q, z) ∈ region8} = Set.Icc 0 (4 - q.1 ^ 2) := by
        ext z
        simp only [Set.mem_ofPred_eq]
        have hzmem : (q, z) ∈ region8 ↔
            0 ≤ q.1 ∧ q.1 ≤ 2 ∧ 0 ≤ q.2 ∧ q.2 ≤ Real.sqrt q.1 ∧
              0 ≤ z ∧ z ≤ 4 - q.1 ^ 2 := by
          simp [region8]
        rw [hzmem, Set.mem_Icc]
        constructor
        · rintro ⟨_, _, _, _, hz0, hz⟩
          exact ⟨hz0, hz⟩
        · intro hz
          exact ⟨hq'.1, hq'.2.1, hq'.2.2.1, hq'.2.2.2, hz.1, hz.2⟩
      have hle : 0 ≤ 4 - q.1 ^ 2 := by nlinarith [hq'.1, hq'.2.1]
      rw [hslice_eq, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hle]
      exact hslice q hq
    · rw [Set.indicator_of_notMem hq]
      have hempty : {z : ℝ | (q, z) ∈ region8} = ∅ := by
        ext z
        simp only [Set.mem_ofPred_eq]
        have hzmem : (q, z) ∈ region8 ↔
            0 ≤ q.1 ∧ q.1 ≤ 2 ∧ 0 ≤ q.2 ∧ q.2 ≤ Real.sqrt q.1 ∧
              0 ≤ z ∧ z ≤ 4 - q.1 ^ 2 := by
          simp [region8]
        rw [hzmem]
        constructor
        · rintro ⟨hx0, hx2, hy0, hy, _, _⟩
          exact absurd (show q ∈ K28 from by simpa [K28] using
            (⟨hx0, hx2, hy0, hy⟩ : 0 ≤ q.1 ∧ q.1 ≤ 2 ∧ 0 ≤ q.2 ∧
              q.2 ≤ Real.sqrt q.1)) hq
        · intro h; exact False.elim h
      rw [hempty]
      simp
  calc
    (∫ q : ℝ × ℝ, ∫ z in {z : ℝ | (q, z) ∈ region8}, F (q, z))
        = ∫ q : ℝ × ℝ, K28.indicator G q := by
          apply MeasureTheory.integral_congr_ae
          filter_upwards with q
          exact hpoint q
    _ = ∫ q in K28, G q := by
          rw [MeasureTheory.integral_indicator hKmeas]


private lemma mass8_eval : mass8 = 32 / 15 := by
  let F : (ℝ × ℝ) × ℝ → ℝ := fun p => density8 p
  let G : ℝ × ℝ → ℝ := fun q => q.1 * q.2 * (4 - q.1 ^ 2)
  have hF : Continuous F := by
    dsimp [F, density8]
    fun_prop
  have hG : Continuous G := by
    dsimp [G]
    fun_prop
  have hslice : ∀ q ∈ K28,
      (∫ z in (0 : ℝ)..(4 - q.1 ^ 2), F (q, z)) = G q := by
    intro q _
    dsimp [F, G, density8]
    rw [intervalIntegral.integral_const]
    simp only [smul_eq_mul, sub_zero]
    ring
  have hred : mass8 = ∫ q in K28, G q := by
    unfold mass8
    exact region8_integral_eq_K28 F hF G hslice
  rw [hred, K28_integral_eq_iterated hG]
  have hinner : ∀ x ∈ Set.uIcc (0 : ℝ) 2,
      (∫ y in (0 : ℝ)..(Real.sqrt x), G (x, y)) =
        x ^ 2 * (4 - x ^ 2) / 2 := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hx
    have hx0 : 0 ≤ x := hx.1
    have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0
    dsimp [G]
    have hcongr : (fun y : ℝ => x * y * (4 - x ^ 2)) =
        fun y : ℝ => (x * (4 - x ^ 2)) * y := by
      funext y
      ring
    rw [hcongr, intervalIntegral.integral_const_mul, integral_id]
    simp only [sub_zero, zero_pow two_ne_zero]
    rw [hsq]
    ring
  have houter :
      (∫ x in (0 : ℝ)..2, ∫ y in (0 : ℝ)..(Real.sqrt x), G (x, y)) =
      ∫ x in (0 : ℝ)..2, x ^ 2 * (4 - x ^ 2) / 2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    exact hinner x hx
  rw [houter]
  rw [show (fun x : ℝ => x ^ 2 * (4 - x ^ 2) / 2) =
      fun x : ℝ => 2 * x ^ 2 - (1 / 2) * x ^ 4 by
    funext x
    ring]
  rw [intervalIntegral.integral_sub]
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pow, integral_pow]
    norm_num
  · exact (by fun_prop : Continuous fun x : ℝ => 2 * x ^ 2).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun x : ℝ => (1 / 2) * x ^ 4).intervalIntegrable _ _

private lemma momentYZ8_eval : momentYZ8 = 8 / 3 := by
  let F : (ℝ × ℝ) × ℝ → ℝ := fun p => p.1.1 * density8 p
  let G : ℝ × ℝ → ℝ := fun q => q.1 ^ 2 * q.2 * (4 - q.1 ^ 2)
  have hF : Continuous F := by
    dsimp [F, density8]
    fun_prop
  have hG : Continuous G := by
    dsimp [G]
    fun_prop
  have hslice : ∀ q ∈ K28,
      (∫ z in (0 : ℝ)..(4 - q.1 ^ 2), F (q, z)) = G q := by
    intro q _
    dsimp [F, G, density8]
    rw [intervalIntegral.integral_const]
    simp only [smul_eq_mul, sub_zero]
    ring
  have hred : momentYZ8 = ∫ q in K28, G q := by
    unfold momentYZ8
    exact region8_integral_eq_K28 F hF G hslice
  rw [hred, K28_integral_eq_iterated hG]
  have hinner : ∀ x ∈ Set.uIcc (0 : ℝ) 2,
      (∫ y in (0 : ℝ)..(Real.sqrt x), G (x, y)) =
        x ^ 3 * (4 - x ^ 2) / 2 := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hx
    have hx0 : 0 ≤ x := hx.1
    have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0
    dsimp [G]
    have hcongr : (fun y : ℝ => x ^ 2 * y * (4 - x ^ 2)) =
        fun y : ℝ => (x ^ 2 * (4 - x ^ 2)) * y := by
      funext y
      ring
    rw [hcongr, intervalIntegral.integral_const_mul, integral_id]
    simp only [sub_zero, zero_pow two_ne_zero]
    rw [hsq]
    ring
  have houter :
      (∫ x in (0 : ℝ)..2, ∫ y in (0 : ℝ)..(Real.sqrt x), G (x, y)) =
      ∫ x in (0 : ℝ)..2, x ^ 3 * (4 - x ^ 2) / 2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    exact hinner x hx
  rw [houter]
  rw [show (fun x : ℝ => x ^ 3 * (4 - x ^ 2) / 2) =
      fun x : ℝ => 2 * x ^ 3 - (1 / 2) * x ^ 5 by
    funext x
    ring]
  rw [intervalIntegral.integral_sub]
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pow, integral_pow]
    norm_num
  · exact (by fun_prop : Continuous fun x : ℝ => 2 * x ^ 3).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun x : ℝ => (1 / 2) * x ^ 5).intervalIntegrable _ _

private lemma momentXY8_eval : momentXY8 = 256 / 105 := by
  let F : (ℝ × ℝ) × ℝ → ℝ := fun p => p.2 * density8 p
  let G : ℝ × ℝ → ℝ := fun q => q.1 * q.2 * (4 - q.1 ^ 2) ^ 2 / 2
  have hF : Continuous F := by
    dsimp [F, density8]
    fun_prop
  have hG : Continuous G := by
    dsimp [G]
    fun_prop
  have hslice : ∀ q ∈ K28,
      (∫ z in (0 : ℝ)..(4 - q.1 ^ 2), F (q, z)) = G q := by
    intro q _
    dsimp [F, G, density8]
    have hcongr : (fun z : ℝ => z * (q.1 * q.2)) =
        fun z : ℝ => (q.1 * q.2) * z := by
      funext z
      ring
    rw [hcongr, intervalIntegral.integral_const_mul, integral_id]
    simp only [sub_zero, zero_pow two_ne_zero]
    ring
  have hred : momentXY8 = ∫ q in K28, G q := by
    unfold momentXY8
    exact region8_integral_eq_K28 F hF G hslice
  rw [hred, K28_integral_eq_iterated hG]
  have hinner : ∀ x ∈ Set.uIcc (0 : ℝ) 2,
      (∫ y in (0 : ℝ)..(Real.sqrt x), G (x, y)) =
        x ^ 2 * (4 - x ^ 2) ^ 2 / 4 := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hx
    have hx0 : 0 ≤ x := hx.1
    have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0
    dsimp [G]
    have hcongr : (fun y : ℝ => x * y * (4 - x ^ 2) ^ 2 / 2) =
        fun y : ℝ => (x * (4 - x ^ 2) ^ 2 / 2) * y := by
      funext y
      ring
    rw [hcongr, intervalIntegral.integral_const_mul, integral_id]
    simp only [sub_zero, zero_pow two_ne_zero]
    rw [hsq]
    ring
  have houter :
      (∫ x in (0 : ℝ)..2, ∫ y in (0 : ℝ)..(Real.sqrt x), G (x, y)) =
      ∫ x in (0 : ℝ)..2, x ^ 2 * (4 - x ^ 2) ^ 2 / 4 := by
    apply intervalIntegral.integral_congr
    intro x hx
    exact hinner x hx
  rw [houter]
  rw [show (fun x : ℝ => x ^ 2 * (4 - x ^ 2) ^ 2 / 4) =
      fun x : ℝ => 4 * x ^ 2 - 2 * x ^ 4 + (1 / 4) * x ^ 6 by
    funext x
    ring]
  rw [intervalIntegral.integral_add]
  · rw [intervalIntegral.integral_sub]
    · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,
        integral_pow, integral_pow, integral_pow]
      norm_num
    · exact (by fun_prop : Continuous fun x : ℝ => 4 * x ^ 2).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun x : ℝ => 2 * x ^ 4).intervalIntegrable _ _
  · exact ((by fun_prop : Continuous fun x : ℝ => 4 * x ^ 2 -
      2 * x ^ 4)).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun x : ℝ => (1 / 4) * x ^ 6).intervalIntegrable _ _

private lemma integral_rpow_five_halves :
    (∫ x in (0 : ℝ)..2, x ^ (5 / 2 : ℝ)) = 16 * Real.sqrt 2 / 7 := by
  rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < 5 / 2))]
  have hzero : (0 : ℝ) ^ ((5 / 2 : ℝ) + 1) = 0 := Real.zero_rpow (by norm_num)
  have h2 : (2 : ℝ) ^ ((5 / 2 : ℝ) + 1) = 8 * Real.sqrt 2 := by
    have hexp : (5 / 2 : ℝ) + 1 = 7 / 2 := by norm_num
    rw [hexp, Real.rpow_div_two_eq_sqrt 7 (by norm_num : (0 : ℝ) ≤ 2)]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpow : Real.sqrt 2 ^ (7 : ℝ) = 8 * Real.sqrt 2 := by
      rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      calc
        Real.sqrt 2 ^ 7 = (Real.sqrt 2 ^ 2) ^ 3 * Real.sqrt 2 := by ring
        _ = 8 * Real.sqrt 2 := by rw [hsq]; norm_num
    exact hpow
  rw [hzero, h2]
  have hden : (5 / 2 : ℝ) + 1 = 7 / 2 := by norm_num
  rw [hden]
  field_simp
  ring

private lemma integral_rpow_nine_halves :
    (∫ x in (0 : ℝ)..2, x ^ (9 / 2 : ℝ)) = 64 * Real.sqrt 2 / 11 := by
  rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < 9 / 2))]
  have hzero : (0 : ℝ) ^ ((9 / 2 : ℝ) + 1) = 0 := Real.zero_rpow (by norm_num)
  have h2 : (2 : ℝ) ^ ((9 / 2 : ℝ) + 1) = 32 * Real.sqrt 2 := by
    have hexp : (9 / 2 : ℝ) + 1 = 11 / 2 := by norm_num
    rw [hexp, Real.rpow_div_two_eq_sqrt 11 (by norm_num : (0 : ℝ) ≤ 2)]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpow : Real.sqrt 2 ^ (11 : ℝ) = 32 * Real.sqrt 2 := by
      rw [show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      calc
        Real.sqrt 2 ^ 11 = (Real.sqrt 2 ^ 2) ^ 5 * Real.sqrt 2 := by ring
        _ = 32 * Real.sqrt 2 := by rw [hsq]; norm_num
    exact hpow
  rw [hzero, h2]
  have hden : (9 / 2 : ℝ) + 1 = 11 / 2 := by norm_num
  rw [hden]
  field_simp
  ring

private lemma momentXZ8_eval : momentXZ8 = 256 * Real.sqrt 2 / 231 := by
  let F : (ℝ × ℝ) × ℝ → ℝ := fun p => p.1.2 * density8 p
  let G : ℝ × ℝ → ℝ := fun q => q.1 * q.2 ^ 2 * (4 - q.1 ^ 2)
  have hF : Continuous F := by
    dsimp [F, density8]
    fun_prop
  have hG : Continuous G := by
    dsimp [G]
    fun_prop
  have hslice : ∀ q ∈ K28,
      (∫ z in (0 : ℝ)..(4 - q.1 ^ 2), F (q, z)) = G q := by
    intro q _
    dsimp [F, G, density8]
    rw [intervalIntegral.integral_const]
    simp only [smul_eq_mul, sub_zero]
    ring
  have hred : momentXZ8 = ∫ q in K28, G q := by
    unfold momentXZ8
    exact region8_integral_eq_K28 F hF G hslice
  rw [hred, K28_integral_eq_iterated hG]
  have hinner : ∀ x ∈ Set.uIcc (0 : ℝ) 2,
      (∫ y in (0 : ℝ)..(Real.sqrt x), G (x, y)) =
        x * (4 - x ^ 2) * (Real.sqrt x) ^ 3 / 3 := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hx
    have hx0 : 0 ≤ x := hx.1
    have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0
    dsimp [G]
    have hcongr : (fun y : ℝ => x * y ^ 2 * (4 - x ^ 2)) =
        fun y : ℝ => (x * (4 - x ^ 2)) * y ^ 2 := by
      funext y
      ring
    rw [hcongr, intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring
  have houter :
      (∫ x in (0 : ℝ)..2, ∫ y in (0 : ℝ)..(Real.sqrt x), G (x, y)) =
      ∫ x in (0 : ℝ)..2, x * (4 - x ^ 2) * (Real.sqrt x) ^ 3 / 3 := by
    apply intervalIntegral.integral_congr
    intro x hx
    exact hinner x hx
  rw [houter]
  have hcongr : ∀ x ∈ Set.uIcc (0 : ℝ) 2,
      x * (4 - x ^ 2) * (Real.sqrt x) ^ 3 / 3 =
        (4 / 3) * x ^ (5 / 2 : ℝ) - (1 / 3) * x ^ (9 / 2 : ℝ) := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hx
    have hx0 : 0 ≤ x := hx.1
    have hcube : (Real.sqrt x) ^ 3 = x ^ (3 / 2 : ℝ) := by
      have hnat : (Real.sqrt x) ^ 3 = (Real.sqrt x) ^ ((3 : ℕ) : ℝ) :=
        (Real.rpow_natCast (Real.sqrt x) 3).symm
      rw [hnat]
      simpa using (Real.rpow_div_two_eq_sqrt 3 hx0).symm
    have h1 : x * x ^ (3 / 2 : ℝ) = x ^ (5 / 2 : ℝ) := by
      calc
        x * x ^ (3 / 2 : ℝ) = x ^ (1 : ℝ) * x ^ (3 / 2 : ℝ) := by
          rw [Real.rpow_one]
        _ = x ^ ((1 : ℝ) + 3 / 2) :=
            (Real.rpow_add' hx0 (by norm_num)).symm
        _ = x ^ (5 / 2 : ℝ) := by norm_num
    have h2 : x ^ 3 * x ^ (3 / 2 : ℝ) = x ^ (9 / 2 : ℝ) := by
      have hx3 : x ^ 3 = x ^ (3 : ℝ) := by
        simp
      calc
        x ^ 3 * x ^ (3 / 2 : ℝ) = x ^ (3 : ℝ) * x ^ (3 / 2 : ℝ) := by
          rw [hx3]
        _ = x ^ ((3 : ℝ) + 3 / 2) :=
            (Real.rpow_add' hx0 (by norm_num)).symm
        _ = x ^ (9 / 2 : ℝ) := by norm_num
    rw [hcube]
    calc
      x * (4 - x ^ 2) * x ^ (3 / 2 : ℝ) / 3 =
          (4 * (x * x ^ (3 / 2 : ℝ)) -
            (x ^ 3 * x ^ (3 / 2 : ℝ))) / 3 := by ring
      _ = (4 / 3) * x ^ (5 / 2 : ℝ) - (1 / 3) * x ^ (9 / 2 : ℝ) := by
            rw [h1, h2]
            ring
  have houter' :
      (∫ x in (0 : ℝ)..2, x * (4 - x ^ 2) * (Real.sqrt x) ^ 3 / 3) =
      ∫ x in (0 : ℝ)..2, ((4 / 3) * x ^ (5 / 2 : ℝ) -
        (1 / 3) * x ^ (9 / 2 : ℝ)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    exact hcongr x hx
  rw [houter']
  rw [intervalIntegral.integral_sub]
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [integral_rpow_five_halves, integral_rpow_nine_halves]
    ring
  · exact ((Real.continuous_rpow_const (q := (5 / 2 : ℝ)) (by norm_num)).const_mul
      (4 / 3)).intervalIntegrable _ _
  · exact ((Real.continuous_rpow_const (q := (9 / 2 : ℝ)) (by norm_num)).const_mul
      (1 / 3)).intervalIntegrable _ _


theorem p8 : p8_stmt := by
  unfold p8_stmt
  unfold centerX8 centerY8 centerZ8
  rw [mass8_eval, momentYZ8_eval, momentXZ8_eval, momentXY8_eval]
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    ring

end

end awesome_exams.ma127.final.y2019_spring.p8
