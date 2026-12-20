module

public import awesome_exams.ma117.final.y2020_fall.p6.statement

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2020_fall.p6

open Filter
open scoped Topology

public section

private lemma sqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)

private lemma sqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private lemma f6_split {x : ℝ} (hx : x ≠ -1) : f6 x = x - 1 + 2 / (x + 1) := by
  unfold f6
  have hx1 : x + 1 ≠ 0 := by intro h; apply hx; linarith
  field_simp [hx1]
  ring

private lemma f6_at_a : f6 (-1 - Real.sqrt 2) = -2 - 2 * Real.sqrt 2 := by
  have hne : -1 - Real.sqrt 2 ≠ -1 := by linarith [sqrt2_pos]
  rw [f6_split hne]
  have hden : -1 - Real.sqrt 2 + 1 = -Real.sqrt 2 := by ring
  rw [hden]
  field_simp [sqrt2_pos.ne']
  nlinarith [sqrt2_sq]

private lemma f6_at_b : f6 (-1 + Real.sqrt 2) = -2 + 2 * Real.sqrt 2 := by
  have hne : -1 + Real.sqrt 2 ≠ -1 := by linarith [sqrt2_pos]
  rw [f6_split hne]
  have hden : -1 + Real.sqrt 2 + 1 = Real.sqrt 2 := by ring
  rw [hden]
  field_simp [sqrt2_pos.ne']
  nlinarith [sqrt2_sq]

private lemma hasDerivAt_f6_of_ne {x : ℝ} (hx : x ≠ -1) :
    HasDerivAt f6 ((x ^ 2 + 2 * x - 1) / (x + 1) ^ 2) x := by
  have hx1 : x + 1 ≠ 0 := by intro h; apply hx; linarith
  have hpow2 : HasDerivAt (fun z : ℝ => z ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hnum : HasDerivAt (fun z : ℝ => z ^ 2 + 1) (2 * x) x := by
    simpa using hpow2.add_const 1
  have hden : HasDerivAt (fun z : ℝ => z + 1) 1 x := by
    simpa using (hasDerivAt_id x).add_const 1
  have h := hnum.fun_div hden hx1
  unfold f6
  convert h using 1
  ring

private lemma deriv_f6_of_ne {x : ℝ} (hx : x ≠ -1) :
    deriv f6 x = (x ^ 2 + 2 * x - 1) / (x + 1) ^ 2 :=
  (hasDerivAt_f6_of_ne hx).deriv

private lemma num_factor (x : ℝ) :
    x ^ 2 + 2 * x - 1 = (x + 1 + Real.sqrt 2) * (x + 1 - Real.sqrt 2) := by
  calc x ^ 2 + 2 * x - 1 = (x + 1) ^ 2 - 2 := by ring
    _ = (x + 1) ^ 2 - Real.sqrt 2 ^ 2 := by rw [sqrt2_sq]
    _ = (x + 1 + Real.sqrt 2) * (x + 1 - Real.sqrt 2) := by ring

private lemma deriv_f6_pos_of_lt_a {x : ℝ} (hx : x < -1 - Real.sqrt 2) :
    0 < deriv f6 x := by
  have hne : x ≠ -1 := by linarith [sqrt2_pos]
  rw [deriv_f6_of_ne hne]
  have hnum : 0 < x ^ 2 + 2 * x - 1 := by
    rw [num_factor]
    exact mul_pos_of_neg_of_neg (by linarith [sqrt2_pos]) (by linarith [sqrt2_pos])
  have hden : 0 < (x + 1) ^ 2 := sq_pos_of_ne_zero (by linarith [sqrt2_pos])
  exact div_pos hnum hden

private lemma deriv_f6_neg_of_between_a_neg1 {x : ℝ}
    (hx1 : -1 - Real.sqrt 2 < x) (hx2 : x < -1) :
    deriv f6 x < 0 := by
  have hne : x ≠ -1 := by linarith
  rw [deriv_f6_of_ne hne]
  have hnum : x ^ 2 + 2 * x - 1 < 0 := by
    rw [num_factor]
    exact mul_neg_of_pos_of_neg (by linarith [sqrt2_pos]) (by linarith [sqrt2_pos])
  have hden : 0 < (x + 1) ^ 2 := sq_pos_of_ne_zero (by linarith)
  exact div_neg_of_neg_of_pos hnum hden

private lemma deriv_f6_neg_of_between_neg1_b {x : ℝ}
    (hx1 : -1 < x) (hx2 : x < -1 + Real.sqrt 2) :
    deriv f6 x < 0 := by
  have hne : x ≠ -1 := by linarith
  rw [deriv_f6_of_ne hne]
  have hnum : x ^ 2 + 2 * x - 1 < 0 := by
    rw [num_factor]
    exact mul_neg_of_pos_of_neg (by linarith [sqrt2_pos]) (by linarith [sqrt2_pos])
  have hden : 0 < (x + 1) ^ 2 := sq_pos_of_ne_zero (by linarith)
  exact div_neg_of_neg_of_pos hnum hden

private lemma deriv_f6_pos_of_gt_b {x : ℝ} (hx : -1 + Real.sqrt 2 < x) :
    0 < deriv f6 x := by
  have hne : x ≠ -1 := by linarith [sqrt2_pos]
  rw [deriv_f6_of_ne hne]
  have hnum : 0 < x ^ 2 + 2 * x - 1 := by
    rw [num_factor]
    apply mul_pos <;> linarith [sqrt2_pos]
  have hden : 0 < (x + 1) ^ 2 := sq_pos_of_ne_zero (by linarith [sqrt2_pos])
  exact div_pos hnum hden

private lemma differentiableOn_f6 {s : Set ℝ} (hs : ∀ x ∈ s, x ≠ -1) :
    DifferentiableOn ℝ f6 s := fun x hx =>
  (hasDerivAt_f6_of_ne (hs x hx)).differentiableAt.differentiableWithinAt

private lemma strictMonoOn_f6_of_deriv_pos {l u : ℝ}
    (hne : ∀ x ∈ Set.Icc l u, x ≠ -1)
    (hpos : ∀ x ∈ Set.Ioo l u, 0 < deriv f6 x) :
    StrictMonoOn f6 (Set.Icc l u) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc l u)
  · exact (differentiableOn_f6 hne).continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    exact hpos x hx

private lemma not_localMax_of_right {b c : ℝ} (hbc : b < c)
    (hstrict : ∀ y ∈ Set.Ioo b c, f6 b < f6 y) : ¬ IsLocalMax f6 b := by
  intro hmax
  have hset : {y : ℝ | f6 y ≤ f6 b} ∈ 𝓝 b := hmax
  rcases Metric.mem_nhds_iff.mp hset with ⟨ε, hεpos, hball⟩
  let y : ℝ := b + min (ε / 2) ((c - b) / 2)
  have hminpos : 0 < min (ε / 2) ((c - b) / 2) :=
    lt_min (half_pos hεpos) (half_pos (sub_pos.mpr hbc))
  have hygt : b < y := by dsimp [y]; linarith
  have hylt : y < c := by
    dsimp [y]
    have := min_le_right (ε / 2) ((c - b) / 2)
    linarith
  have hydist : dist y b < ε := by
    have hminle : min (ε / 2) ((c - b) / 2) ≤ ε / 2 := min_le_left _ _
    rw [Real.dist_eq]
    have hnonneg : 0 ≤ y - b := by dsimp [y]; linarith
    rw [abs_of_nonneg hnonneg]
    dsimp [y]
    linarith
  have hle : f6 y ≤ f6 b := hball hydist
  have hlt : f6 b < f6 y := hstrict y ⟨hygt, hylt⟩
  linarith

private lemma not_localMin_of_left {l a : ℝ} (hla : l < a)
    (hstrict : ∀ y ∈ Set.Ioo l a, f6 y < f6 a) : ¬ IsLocalMin f6 a := by
  intro hmin
  have hset : {y : ℝ | f6 a ≤ f6 y} ∈ 𝓝 a := hmin
  rcases Metric.mem_nhds_iff.mp hset with ⟨ε, hεpos, hball⟩
  let y : ℝ := a - min (ε / 2) ((a - l) / 2)
  have hminpos : 0 < min (ε / 2) ((a - l) / 2) :=
    lt_min (half_pos hεpos) (half_pos (sub_pos.mpr hla))
  have hylt : y < a := by dsimp [y]; linarith
  have hygt : l < y := by
    dsimp [y]
    have := min_le_right (ε / 2) ((a - l) / 2)
    linarith
  have hydist : dist y a < ε := by
    have hminle : min (ε / 2) ((a - l) / 2) ≤ ε / 2 := min_le_left _ _
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg]
    · dsimp [y]; linarith
    · dsimp [y]; linarith
  have hle : f6 a ≤ f6 y := hball hydist
  have hlt : f6 y < f6 a := hstrict y ⟨hygt, hylt⟩
  linarith

private lemma deriv_deriv_f6_of_ne {y : ℝ} (hy : y ≠ -1) :
    deriv (deriv f6) y = 4 / (y + 1) ^ 3 := by
  have hy1 : y + 1 ≠ 0 := by intro h; apply hy; linarith
  have hev : deriv f6 =ᶠ[𝓝 y] fun z : ℝ => 1 - 2 / (z + 1) ^ 2 := by
    filter_upwards [eventually_ne_nhds (a := y) (b := (-1 : ℝ)) hy] with z hz
    rw [deriv_f6_of_ne hz]
    have hz1 : z + 1 ≠ 0 := by intro h; apply hz; linarith
    field_simp [hz1]
    ring
  rw [Filter.EventuallyEq.deriv_eq hev]
  -- derivative of the explicit rational formula
  have hlin : HasDerivAt (fun z : ℝ => z + 1) 1 y := by
    simpa using (hasDerivAt_id y).add_const 1
  have hsq : HasDerivAt (fun z : ℝ => (z + 1) ^ 2) (2 * (y + 1)) y := by
    have h := (hasDerivAt_pow 2 (y + 1)).comp y hlin
    convert h using 1
    · ext z; rfl
    · ring
  have hconst1 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 y :=
    hasDerivAt_const (x := y) (c := (1 : ℝ))
  have hconst2 : HasDerivAt (fun _ : ℝ => (2 : ℝ)) 0 y :=
    hasDerivAt_const (x := y) (c := (2 : ℝ))
  have hq : HasDerivAt (fun z : ℝ => 2 / (z + 1) ^ 2)
      ((0 * (y + 1) ^ 2 - 2 * (2 * (y + 1))) / ((y + 1) ^ 2) ^ 2) y :=
    hconst2.fun_div hsq (pow_ne_zero 2 hy1)
  have h := hconst1.fun_sub hq
  have hder : HasDerivAt (fun z : ℝ => 1 - 2 / (z + 1) ^ 2) (4 / (y + 1) ^ 3) y := by
    refine h.congr_deriv ?_
    field_simp [hy1]
    ring
  exact hder.deriv

private lemma f6_le_unbounded_above (M : ℝ) :
    ∃ y : ℝ, y ≠ -1 ∧ M < f6 y := by
  let y : ℝ := max 0 M + 2
  have hyne : y ≠ -1 := by
    dsimp [y]
    have := le_max_left (0 : ℝ) M
    linarith
  refine ⟨y, hyne, ?_⟩
  rw [f6_split hyne]
  have hpos : 0 < 2 / (y + 1) := by
    have hy1 : 0 < y + 1 := by
      dsimp [y]
      have := le_max_left (0 : ℝ) M
      linarith
    exact div_pos (by norm_num) hy1
  have hyM : M < y - 1 := by
    dsimp [y]
    have := le_max_right (0 : ℝ) M
    linarith
  linarith

private lemma f6_unbounded_below (M : ℝ) :
    ∃ y : ℝ, y ≠ -1 ∧ f6 y < M := by
  let y : ℝ := min (-2) M - 1
  have hyne : y ≠ -1 := by
    dsimp [y]
    have := min_le_left (-2 : ℝ) M
    linarith
  refine ⟨y, hyne, ?_⟩
  rw [f6_split hyne]
  have hneg : 2 / (y + 1) < 0 := by
    have hy1 : y + 1 < 0 := by
      dsimp [y]
      have := min_le_left (-2 : ℝ) M
      linarith
    exact div_neg_of_pos_of_neg (by norm_num) hy1
  have hyM : y - 1 < M := by
    dsimp [y]
    have := min_le_right (-2 : ℝ) M
    linarith
  linarith

theorem p6_1 : p6_1_stmt := by
  unfold p6_1_stmt
  have hs := sqrt2_pos
  refine ⟨f6_at_a, f6_at_b, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- local maximum at `a = -1 - √2`
    have hlt1 : (-1 - Real.sqrt 2) - 1 < -1 - Real.sqrt 2 := by linarith
    have hlt2 : -1 - Real.sqrt 2 < -1 := by linarith [hs]
    have hcont : ContinuousAt f6 (-1 - Real.sqrt 2) :=
      (hasDerivAt_f6_of_ne (by linarith [hs])).continuousAt
    have hd0 : DifferentiableOn ℝ f6 (Set.Ioo ((-1 - Real.sqrt 2) - 1) (-1 - Real.sqrt 2)) :=
      differentiableOn_f6 (fun x hx => by linarith [hx.2, hs])
    have hd1 : DifferentiableOn ℝ f6 (Set.Ioo (-1 - Real.sqrt 2) (-1)) :=
      differentiableOn_f6 (fun x hx => by linarith [hx.2])
    have h0 : ∀ x ∈ Set.Ioo ((-1 - Real.sqrt 2) - 1) (-1 - Real.sqrt 2),
        0 ≤ deriv f6 x := fun x hx => le_of_lt (deriv_f6_pos_of_lt_a hx.2)
    have h1 : ∀ x ∈ Set.Ioo (-1 - Real.sqrt 2) (-1), deriv f6 x ≤ 0 :=
      fun x hx => le_of_lt (deriv_f6_neg_of_between_a_neg1 hx.1 hx.2)
    exact isLocalMax_of_deriv_Ioo hlt1 hlt2 hcont hd0 hd1 h0 h1
  · -- local minimum at `b = -1 + √2`
    have hlt1 : -1 < -1 + Real.sqrt 2 := by linarith [hs]
    have hlt2 : -1 + Real.sqrt 2 < -1 + Real.sqrt 2 + 1 := by linarith
    have hcont : ContinuousAt f6 (-1 + Real.sqrt 2) :=
      (hasDerivAt_f6_of_ne (by linarith [hs])).continuousAt
    have hd0 : DifferentiableOn ℝ f6 (Set.Ioo (-1) (-1 + Real.sqrt 2)) :=
      differentiableOn_f6 (fun x hx => by linarith [hx.1])
    have hd1 : DifferentiableOn ℝ f6 (Set.Ioo (-1 + Real.sqrt 2) (-1 + Real.sqrt 2 + 1)) :=
      differentiableOn_f6 (fun x hx => by linarith [hx.1, hs])
    have h0 : ∀ x ∈ Set.Ioo (-1) (-1 + Real.sqrt 2), deriv f6 x ≤ 0 :=
      fun x hx => le_of_lt (deriv_f6_neg_of_between_neg1_b hx.1 hx.2)
    have h1 : ∀ x ∈ Set.Ioo (-1 + Real.sqrt 2) (-1 + Real.sqrt 2 + 1),
        0 ≤ deriv f6 x := fun x hx => le_of_lt (deriv_f6_pos_of_gt_b hx.1)
    exact isLocalMin_of_deriv_Ioo hlt1 hlt2 hcont hd0 hd1 h0 h1
  · -- all local maxima
    intro x hxne hmax
    have hzero : deriv f6 x = 0 := hmax.deriv_eq_zero
    rw [deriv_f6_of_ne hxne] at hzero
    have hx1 : x + 1 ≠ 0 := by intro h; apply hxne; linarith
    have hden : (x + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hx1
    have hnum : x ^ 2 + 2 * x - 1 = 0 := by
      rcases (div_eq_zero_iff.mp hzero) with h | h
      · exact h
      · exact absurd h hden
    have hsq : (x + 1) ^ 2 = 2 := by
      have h1 : x ^ 2 + 2 * x - 1 = (x + 1) ^ 2 - 2 := by ring
      linarith
    have hsq2 : (x + 1) ^ 2 = Real.sqrt 2 ^ 2 := by rw [hsq, sqrt2_sq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq2 with h | h
    · exfalso
      have hbval : x = -1 + Real.sqrt 2 := by linarith
      rw [hbval] at hmax
      -- derivative is positive on the right of `b`
      have hpos : ∀ y ∈ Set.Ioo (-1 + Real.sqrt 2) (-1 + Real.sqrt 2 + 1),
          0 < deriv f6 y := fun y hy => deriv_f6_pos_of_gt_b hy.1
      have hmono : StrictMonoOn f6
          (Set.Icc (-1 + Real.sqrt 2) (-1 + Real.sqrt 2 + 1)) := by
        apply strictMonoOn_f6_of_deriv_pos
        · intro y hy; linarith [hy.1, hs]
        · intro y hy; exact hpos y hy
      have hstrict : ∀ y ∈ Set.Ioo (-1 + Real.sqrt 2) (-1 + Real.sqrt 2 + 1),
          f6 (-1 + Real.sqrt 2) < f6 y := by
        intro y hy
        have hb_mem : (-1 + Real.sqrt 2) ∈ Set.Icc (-1 + Real.sqrt 2) (-1 + Real.sqrt 2 + 1) := by
          constructor <;> linarith
        have hy_mem : y ∈ Set.Icc (-1 + Real.sqrt 2) (-1 + Real.sqrt 2 + 1) :=
          ⟨le_of_lt hy.1, le_of_lt hy.2⟩
        exact hmono hb_mem hy_mem hy.1
      exact (not_localMax_of_right (by linarith : (-1 + Real.sqrt 2) < -1 + Real.sqrt 2 + 1)
        hstrict) hmax
    · linarith
  · -- all local minima
    intro x hxne hmin
    have hzero : deriv f6 x = 0 := hmin.deriv_eq_zero
    rw [deriv_f6_of_ne hxne] at hzero
    have hx1 : x + 1 ≠ 0 := by intro h; apply hxne; linarith
    have hden : (x + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hx1
    have hnum : x ^ 2 + 2 * x - 1 = 0 := by
      rcases (div_eq_zero_iff.mp hzero) with h | h
      · exact h
      · exact absurd h hden
    have hsq : (x + 1) ^ 2 = 2 := by
      have h1 : x ^ 2 + 2 * x - 1 = (x + 1) ^ 2 - 2 := by ring
      linarith
    have hsq2 : (x + 1) ^ 2 = Real.sqrt 2 ^ 2 := by rw [hsq, sqrt2_sq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq2 with h | h
    · linarith
    · exfalso
      have haval : x = -1 - Real.sqrt 2 := by linarith
      rw [haval] at hmin
      have hpos : ∀ y ∈ Set.Ioo ((-1 - Real.sqrt 2) - 1) (-1 - Real.sqrt 2),
          0 < deriv f6 y := fun y hy => deriv_f6_pos_of_lt_a hy.2
      have hmono : StrictMonoOn f6
          (Set.Icc ((-1 - Real.sqrt 2) - 1) (-1 - Real.sqrt 2)) := by
        apply strictMonoOn_f6_of_deriv_pos
        · intro y hy; linarith [hy.2, hs]
        · intro y hy; exact hpos y hy
      have hstrict : ∀ y ∈ Set.Ioo ((-1 - Real.sqrt 2) - 1) (-1 - Real.sqrt 2),
          f6 y < f6 (-1 - Real.sqrt 2) := by
        intro y hy
        have ha_mem : (-1 - Real.sqrt 2) ∈
            Set.Icc ((-1 - Real.sqrt 2) - 1) (-1 - Real.sqrt 2) := by
          constructor <;> linarith
        have hy_mem : y ∈ Set.Icc ((-1 - Real.sqrt 2) - 1) (-1 - Real.sqrt 2) :=
          ⟨le_of_lt hy.1, le_of_lt hy.2⟩
        exact hmono hy_mem ha_mem hy.2
      exact (not_localMin_of_left (by linarith :
          (-1 - Real.sqrt 2) - 1 < -1 - Real.sqrt 2) hstrict) hmin
  · -- no absolute minimum
    rintro ⟨x, _hxne, hmin⟩
    obtain ⟨y, hyne, hlt⟩ := f6_unbounded_below (f6 x)
    have := hmin y hyne
    linarith
  · -- no absolute maximum
    rintro ⟨x, _hxne, hmax⟩
    obtain ⟨y, hyne, hgt⟩ := f6_le_unbounded_above (f6 x)
    have := hmax y hyne
    linarith
  · -- no inflection points
    intro x hxne hinf
    rcases hinf with ⟨_hdiff, δ, hδpos, hpat⟩
    have hpos_of_gt : ∀ y : ℝ, -1 < y → 0 < deriv (deriv f6) y := by
      intro y hy
      rw [deriv_deriv_f6_of_ne (by linarith)]
      have hcube : 0 < (y + 1) ^ 3 := pow_pos (by linarith) 3
      exact div_pos (by norm_num) hcube
    have hneg_of_lt : ∀ y : ℝ, y < -1 → deriv (deriv f6) y < 0 := by
      intro y hy
      rw [deriv_deriv_f6_of_ne (by linarith)]
      have hcube : (y + 1) ^ 3 < 0 := by
        have h1 : 0 < (-(y + 1)) ^ 3 := pow_pos (by linarith) 3
        have h2 : (-(y + 1)) ^ 3 = -((y + 1) ^ 3) := by ring
        linarith
      exact div_neg_of_pos_of_neg (by norm_num) hcube
    rcases hpat with ⟨hleft, hright⟩ | ⟨hleft, hright⟩
    · -- left < 0 and right > 0
      by_cases hxgt : -1 < x
      · let y : ℝ := x - min (δ / 2) ((x + 1) / 2)
        have hminpos : 0 < min (δ / 2) ((x + 1) / 2) :=
          lt_min (half_pos hδpos) (half_pos (by linarith))
        have hy_lt : y < x := by dsimp [y]; linarith
        have hy_gt_delta : x - δ < y := by
          dsimp [y]
          have := min_le_left (δ / 2) ((x + 1) / 2)
          linarith
        have hy_mem : y ∈ Set.Ioo (x - δ) x := ⟨hy_gt_delta, hy_lt⟩
        have hy_gt_neg1 : -1 < y := by
          dsimp [y]
          have hle2 : min (δ / 2) ((x + 1) / 2) ≤ (x + 1) / 2 := min_le_right _ _
          linarith
        have := hleft y hy_mem
        have hposy := hpos_of_gt y hy_gt_neg1
        linarith
      · have hxlt : x < -1 := lt_of_le_of_ne (le_of_not_gt hxgt) hxne
        let y : ℝ := x + min (δ / 2) ((-1 - x) / 2)
        have hminpos : 0 < min (δ / 2) ((-1 - x) / 2) :=
          lt_min (half_pos hδpos) (half_pos (by linarith))
        have hy_gt : x < y := by dsimp [y]; linarith
        have hy_lt_delta : y < x + δ := by
          dsimp [y]
          have := min_le_left (δ / 2) ((-1 - x) / 2)
          linarith
        have hy_mem : y ∈ Set.Ioo x (x + δ) := ⟨hy_gt, hy_lt_delta⟩
        have hy_lt_neg1 : y < -1 := by
          dsimp [y]
          have := min_le_right (δ / 2) ((-1 - x) / 2)
          linarith
        have := hright y hy_mem
        have hnegy := hneg_of_lt y hy_lt_neg1
        linarith
    · -- left > 0 and right < 0
      by_cases hxgt : -1 < x
      · let y : ℝ := x + δ / 2
        have hy_gt : x < y := by dsimp [y]; linarith
        have hy_lt_delta : y < x + δ := by dsimp [y]; linarith
        have hy_mem : y ∈ Set.Ioo x (x + δ) := ⟨hy_gt, hy_lt_delta⟩
        have hy_gt_neg1 : -1 < y := by linarith
        have := hright y hy_mem
        have hposy := hpos_of_gt y hy_gt_neg1
        linarith
      · have hxlt : x < -1 := lt_of_le_of_ne (le_of_not_gt hxgt) hxne
        let y : ℝ := x - δ / 2
        have hy_lt : y < x := by dsimp [y]; linarith
        have hy_gt_delta : x - δ < y := by dsimp [y]; linarith
        have hy_mem : y ∈ Set.Ioo (x - δ) x := ⟨hy_gt_delta, hy_lt⟩
        have hy_lt_neg1 : y < -1 := by linarith
        have := hleft y hy_mem
        have hnegy := hneg_of_lt y hy_lt_neg1
        linarith

theorem p6_2 : p6_2_stmt := by
  unfold p6_2_stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- vertical asymptote from the left: x → -1⁻ ⇒ f6 x → -∞
    rw [Filter.tendsto_atBot]
    intro M
    let K : ℝ := max 1 (-M - 2)
    have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left 1 (-M - 2))
    have hKM : -M - 2 ≤ K := le_max_right 1 (-M - 2)
    let δ : ℝ := 2 / K
    have hδpos : 0 < δ := div_pos (by norm_num) hKpos
    filter_upwards [Ioo_mem_nhdsLT (by linarith : -1 - δ < -1)] with x hx
    have hxne : x ≠ -1 := ne_of_lt hx.2
    rw [f6_split hxne]
    have hpos : 0 < -(x + 1) := by linarith [hx.2]
    have hlt : -(x + 1) < 2 / K := by
      dsimp [δ] at hx
      linarith [hx.1]
    have hmul : K * -(x + 1) < 2 := by
      have h := mul_lt_mul_of_pos_left hlt hKpos
      rwa [mul_div_cancel₀ _ hKpos.ne'] at h
    have hdiv : 2 / (x + 1) < -K := by
      have h1 : K < 2 / -(x + 1) := (lt_div_iff₀ hpos).mpr (by linarith)
      have h2 : 2 / -(x + 1) = -(2 / (x + 1)) := by rw [div_neg]
      linarith
    linarith [hx.2]
  · -- vertical asymptote from the right: x → -1⁺ ⇒ f6 x → +∞
    rw [Filter.tendsto_atTop]
    intro M
    let K : ℝ := max 1 (M + 2)
    have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left 1 (M + 2))
    have hKM : M + 2 ≤ K := le_max_right 1 (M + 2)
    let δ : ℝ := 2 / K
    have hδpos : 0 < δ := div_pos (by norm_num) hKpos
    filter_upwards [Ioo_mem_nhdsGT (by linarith : (-1 : ℝ) < -1 + δ)] with x hx
    have hxne : x ≠ -1 := ne_of_gt hx.1
    rw [f6_split hxne]
    have hpos : 0 < x + 1 := by linarith [hx.1]
    have hlt : x + 1 < 2 / K := by
      dsimp [δ] at hx
      linarith [hx.2]
    have hmul : K * (x + 1) < 2 := by
      have h := mul_lt_mul_of_pos_left hlt hKpos
      rwa [mul_div_cancel₀ _ hKpos.ne'] at h
    have hdiv : K < 2 / (x + 1) := (lt_div_iff₀ hpos).mpr (by linarith)
    linarith [hx.1]
  · -- oblique asymptote as x → +∞
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨max 0 (2 / ε), fun x hx => ?_⟩
    have hx0 : 0 ≤ x := le_trans (le_max_left 0 (2 / ε)) hx
    have hx2 : 2 / ε ≤ x := le_trans (le_max_right 0 (2 / ε)) hx
    have hxne : x ≠ -1 := by linarith
    have hx1pos : 0 < x + 1 := by linarith
    rw [Real.dist_eq, sub_zero, f6_split hxne]
    have hsub : x - 1 + 2 / (x + 1) - (x - 1) = 2 / (x + 1) := by ring
    rw [hsub, abs_of_pos (div_pos (by norm_num) hx1pos), div_lt_iff₀ hx1pos]
    have hmul : 2 ≤ ε * x := by
      have h := mul_le_mul_of_nonneg_left hx2 hε.le
      rwa [mul_div_cancel₀ _ hε.ne'] at h
    nlinarith
  · -- oblique asymptote as x → -∞
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.eventually_atBot]
    refine ⟨min (-2) (-2 - 2 / ε), fun x hx => ?_⟩
    have hx2 : x ≤ -2 := le_trans hx (min_le_left (-2) (-2 - 2 / ε))
    have hxε : x ≤ -2 - 2 / ε := le_trans hx (min_le_right (-2) (-2 - 2 / ε))
    have hxne : x ≠ -1 := by linarith
    have hnegpos : 0 < -(x + 1) := by linarith
    rw [Real.dist_eq, sub_zero, f6_split hxne]
    have hsub : x - 1 + 2 / (x + 1) - (x - 1) = 2 / (x + 1) := by ring
    have hneg : 2 / (x + 1) < 0 := div_neg_of_pos_of_neg (by norm_num) (by linarith)
    rw [hsub, abs_of_neg hneg]
    have hrew : -(2 / (x + 1)) = 2 / -(x + 1) := by rw [div_neg]
    rw [hrew, div_lt_iff₀ hnegpos]
    have hmul : 2 ≤ ε * (-2 - x) := by
      have h := mul_le_mul_of_nonneg_left (show 2 / ε ≤ -2 - x by linarith) hε.le
      rwa [mul_div_cancel₀ _ hε.ne'] at h
    nlinarith
  · -- y-intercept f6 0 = 1
    unfold f6
    norm_num
  · -- no x-intercept
    intro x hx
    unfold f6
    exact div_ne_zero (by nlinarith [sq_nonneg x]) (by intro h; apply hx; linarith)

theorem p6 : p6_stmt := ⟨p6_1, p6_2⟩

end

end awesome_exams.ma117.final.y2020_fall.p6
