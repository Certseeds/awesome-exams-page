module

public import awesome_exams.ma127.final.y2025_spring.p5.statement
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2025_spring.p5

open Filter
open scoped Topology

public section

private lemma deriv_slice_x (x y : ℝ) :
    deriv (fun t : ℝ => f5 (t, y)) x =
      (1 - x ^ 2) * Real.exp (-(x ^ 2 + y ^ 2) / 2) := by
  have hid : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have harg : HasDerivAt (fun t : ℝ => -(t ^ 2 + y ^ 2) / 2) (-x) x := by
    have hconst : HasDerivAt (fun _ : ℝ => y ^ 2) 0 x := hasDerivAt_const x (y ^ 2)
    have hsum := hsq.fun_add hconst
    have h1 := hsum.div_const (-2)
    have h : HasDerivAt (fun t : ℝ => (t ^ 2 + y ^ 2) / (-2)) (-x) x := h1.congr_deriv (by ring)
    have hfun : (fun t : ℝ => (t ^ 2 + y ^ 2) / (-2)) = fun t : ℝ => -(t ^ 2 + y ^ 2) / 2 := by
      funext t; ring
    rwa [hfun] at h
  have hE := harg.exp
  -- product t * E
  have hfun : (fun t : ℝ => f5 (t, y)) = fun t : ℝ => t * Real.exp (-(t ^ 2 + y ^ 2) / 2) := by
    funext t; rfl
  rw [hfun]
  have hprod := hid.fun_mul hE
  have hd := hprod.deriv
  rw [hd]
  ring

private lemma deriv_slice_y (x y : ℝ) :
    deriv (fun t : ℝ => f5 (x, t)) y =
      -(x * y) * Real.exp (-(x ^ 2 + y ^ 2) / 2) := by
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * y) y := by
    simpa using hasDerivAt_pow 2 y
  have harg : HasDerivAt (fun t : ℝ => -(x ^ 2 + t ^ 2) / 2) (-y) y := by
    have hconst : HasDerivAt (fun _ : ℝ => x ^ 2) 0 y := hasDerivAt_const y (x ^ 2)
    have hsum := hconst.fun_add hsq
    have h1 := hsum.div_const (-2)
    have h : HasDerivAt (fun t : ℝ => (x ^ 2 + t ^ 2) / (-2)) (-y) y := h1.congr_deriv (by ring)
    have hfun : (fun t : ℝ => (x ^ 2 + t ^ 2) / (-2)) = fun t : ℝ => -(x ^ 2 + t ^ 2) / 2 := by
      funext t; ring
    rwa [hfun] at h
  have hE := harg.exp
  have hctx : HasDerivAt (fun _ : ℝ => x) 0 y := hasDerivAt_const y x
  have hfun : (fun t : ℝ => f5 (x, t)) = fun t : ℝ => x * Real.exp (-(x ^ 2 + t ^ 2) / 2) := by
    funext t; rfl
  rw [hfun]
  have hprod := hctx.fun_mul hE
  have hd := hprod.deriv
  rw [hd]
  ring

private lemma isLocalMax_sliceX {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : IsLocalMax f p) :
    IsLocalMax (fun t : ℝ => f (t, p.2)) p.1 := by
  have ht : Tendsto (fun t : ℝ => (t, p.2)) (𝓝 p.1) (𝓝 p) := by
    simpa [Prod.mk.eta] using (tendsto_id (α := ℝ)).prodMk_nhds
      (tendsto_const_nhds (x := p.2))
  unfold IsLocalMax at h ⊢
  exact h.comp_of_tendsto ht

private lemma isLocalMax_sliceY {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : IsLocalMax f p) :
    IsLocalMax (fun t : ℝ => f (p.1, t)) p.2 := by
  have ht : Tendsto (fun t : ℝ => (p.1, t)) (𝓝 p.2) (𝓝 p) := by
    simpa [Prod.mk.eta] using
      (tendsto_const_nhds (x := p.1)).prodMk_nhds (tendsto_id (α := ℝ))
  unfold IsLocalMax at h ⊢
  exact h.comp_of_tendsto ht

private lemma isLocalMin_sliceX {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : IsLocalMin f p) :
    IsLocalMin (fun t : ℝ => f (t, p.2)) p.1 := by
  have ht : Tendsto (fun t : ℝ => (t, p.2)) (𝓝 p.1) (𝓝 p) := by
    simpa [Prod.mk.eta] using (tendsto_id (α := ℝ)).prodMk_nhds
      (tendsto_const_nhds (x := p.2))
  unfold IsLocalMin at h ⊢
  exact h.comp_of_tendsto ht

private lemma isLocalMin_sliceY {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : IsLocalMin f p) :
    IsLocalMin (fun t : ℝ => f (p.1, t)) p.2 := by
  have ht : Tendsto (fun t : ℝ => (p.1, t)) (𝓝 p.2) (𝓝 p) := by
    simpa [Prod.mk.eta] using
      (tendsto_const_nhds (x := p.1)).prodMk_nhds (tendsto_id (α := ℝ))
  unfold IsLocalMin at h ⊢
  exact h.comp_of_tendsto ht

private lemma exp_sq_mul_le (u : ℝ) : u ^ 2 * Real.exp (-(u ^ 2)) ≤ Real.exp (-1) := by
  have h := Real.add_one_le_exp (u ^ 2 - 1)
  have h' : u ^ 2 ≤ Real.exp (u ^ 2 - 1) := by linarith
  have hexp : Real.exp (u ^ 2 - 1) = Real.exp (u ^ 2) * Real.exp (-1) := by
    rw [← Real.exp_add]
    congr 1
  rw [hexp] at h'
  have hmul := mul_le_mul_of_nonneg_right h' (Real.exp_pos (-(u ^ 2))).le
  have hcancel : Real.exp (u ^ 2) * Real.exp (-1) * Real.exp (-(u ^ 2)) = Real.exp (-1) := by
    rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [hcancel] at hmul
  exact hmul

private lemma exp_sq_mul_lt (u : ℝ) (hu : u ^ 2 ≠ 1) :
    u ^ 2 * Real.exp (-(u ^ 2)) < Real.exp (-1) := by
  have hne : u ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hu
  have h := Real.add_one_lt_exp hne
  have h' : u ^ 2 < Real.exp (u ^ 2 - 1) := by linarith
  have hexp : Real.exp (u ^ 2 - 1) = Real.exp (u ^ 2) * Real.exp (-1) := by
    rw [← Real.exp_add]
    congr 1
  rw [hexp] at h'
  have hmul := mul_lt_mul_of_pos_right h' (Real.exp_pos (-(u ^ 2)))
  have hcancel : Real.exp (u ^ 2) * Real.exp (-1) * Real.exp (-(u ^ 2)) = Real.exp (-1) := by
    rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [hcancel] at hmul
  exact hmul

private lemma exp_half_sq (u : ℝ) :
    (Real.exp (-(u ^ 2) / 2)) ^ 2 = Real.exp (-(u ^ 2)) := by
  rw [sq, ← Real.exp_add]
  congr 1
  ring

private lemma abs_mul_exp_le (u : ℝ) :
    |u| * Real.exp (-(u ^ 2) / 2) ≤ Real.exp (-(1 : ℝ) / 2) := by
  have hsq : (|u| * Real.exp (-(u ^ 2) / 2)) ^ 2 ≤ (Real.exp (-(1 : ℝ) / 2)) ^ 2 := by
    rw [mul_pow, sq_abs, exp_half_sq u]
    have hR : (Real.exp (-(1 : ℝ) / 2)) ^ 2 = Real.exp (-(1 : ℝ)) := by
      rw [sq, ← Real.exp_add]
      norm_num
    rw [hR]
    exact exp_sq_mul_le u
  have h1 : 0 ≤ |u| * Real.exp (-(u ^ 2) / 2) := by positivity
  have h2 : 0 ≤ Real.exp (-(1 : ℝ) / 2) := by positivity
  have h := (sq_le_sq.mp hsq)
  rwa [abs_of_nonneg h1, abs_of_nonneg h2] at h

private lemma abs_mul_exp_lt (u : ℝ) (hu : u ^ 2 ≠ 1) :
    |u| * Real.exp (-(u ^ 2) / 2) < Real.exp (-(1 : ℝ) / 2) := by
  have hsq : (|u| * Real.exp (-(u ^ 2) / 2)) ^ 2 < (Real.exp (-(1 : ℝ) / 2)) ^ 2 := by
    rw [mul_pow, sq_abs, exp_half_sq u]
    have hR : (Real.exp (-(1 : ℝ) / 2)) ^ 2 = Real.exp (-(1 : ℝ)) := by
      rw [sq, ← Real.exp_add]
      norm_num
    rw [hR]
    exact exp_sq_mul_lt u hu
  have h1 : 0 ≤ |u| * Real.exp (-(u ^ 2) / 2) := by positivity
  have h2 : 0 ≤ Real.exp (-(1 : ℝ) / 2) := by positivity
  have h := (sq_lt_sq.mp hsq)
  rwa [abs_of_nonneg h1, abs_of_nonneg h2] at h

private lemma exp_pos_const : 0 < Real.exp (-(1 : ℝ) / 2) := Real.exp_pos _

private lemma exp_neg_div_two_le_one (y : ℝ) :
    Real.exp (-(y ^ 2) / 2) ≤ 1 := by
  have h : -(y ^ 2) / 2 ≤ (0 : ℝ) := by nlinarith [sq_nonneg y]
  have hle := Real.exp_le_exp.mpr h
  simpa using hle

private lemma exp_neg_div_two_lt_one (y : ℝ) (hy : y ≠ 0) :
    Real.exp (-(y ^ 2) / 2) < 1 := by
  have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
  have h : -(y ^ 2) / 2 < (0 : ℝ) := by nlinarith
  have hlt := Real.exp_lt_exp.mpr h
  simpa using hlt

private lemma abs_f5_eq (p : ℝ × ℝ) :
    |f5 p| = (|p.1| * Real.exp (-(p.1 ^ 2) / 2)) * Real.exp (-(p.2 ^ 2) / 2) := by
  unfold f5
  have hexp : Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) =
      Real.exp (-(p.1 ^ 2) / 2) * Real.exp (-(p.2 ^ 2) / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [abs_mul, abs_of_pos (Real.exp_pos _), hexp]
  ring

private lemma abs_f5_le (p : ℝ × ℝ) :
    |f5 p| ≤ Real.exp (-(1 : ℝ) / 2) := by
  rw [abs_f5_eq]
  have hx := abs_mul_exp_le p.1
  have hy := exp_neg_div_two_le_one p.2
  have hypos : 0 < Real.exp (-(p.2 ^ 2) / 2) := Real.exp_pos _
  calc (|p.1| * Real.exp (-(p.1 ^ 2) / 2)) * Real.exp (-(p.2 ^ 2) / 2)
      ≤ Real.exp (-(1 : ℝ) / 2) * Real.exp (-(p.2 ^ 2) / 2) :=
        mul_le_mul_of_nonneg_right hx hypos.le
    _ ≤ Real.exp (-(1 : ℝ) / 2) * 1 := by
        exact mul_le_mul_of_nonneg_left hy (le_of_lt exp_pos_const)
    _ = Real.exp (-(1 : ℝ) / 2) := mul_one _

private lemma abs_f5_lt_of_ne (p : ℝ × ℝ)
    (hp1 : p ≠ ((1 : ℝ), (0 : ℝ))) (hpm1 : p ≠ ((-1 : ℝ), (0 : ℝ))) :
    |f5 p| < Real.exp (-(1 : ℝ) / 2) := by
  rw [abs_f5_eq]
  have hxle := abs_mul_exp_le p.1
  have hxnonneg : 0 ≤ |p.1| * Real.exp (-(p.1 ^ 2) / 2) := by positivity
  have hypos : 0 < Real.exp (-(p.2 ^ 2) / 2) := Real.exp_pos _
  have hCpos : 0 < Real.exp (-(1 : ℝ) / 2) := exp_pos_const
  by_cases hy : p.2 = 0
  · have hxne : p.1 ^ 2 ≠ 1 := by
      intro hsq
      rcases sq_eq_one_iff.mp hsq with h | h
      · apply hp1
        ext <;> simp [h, hy]
      · apply hpm1
        ext <;> simp [h, hy]
    have hxlt := abs_mul_exp_lt p.1 hxne
    have hstep : (|p.1| * Real.exp (-(p.1 ^ 2) / 2)) * Real.exp (-(p.2 ^ 2) / 2)
        ≤ (|p.1| * Real.exp (-(p.1 ^ 2) / 2)) * 1 := by
      exact mul_le_mul_of_nonneg_left (by rw [hy]; norm_num) hxnonneg
    calc (|p.1| * Real.exp (-(p.1 ^ 2) / 2)) * Real.exp (-(p.2 ^ 2) / 2)
        ≤ |p.1| * Real.exp (-(p.1 ^ 2) / 2) := by simpa using hstep
      _ < Real.exp (-(1 : ℝ) / 2) := hxlt
  · have hylt := exp_neg_div_two_lt_one p.2 hy
    by_cases hx0 : |p.1| * Real.exp (-(p.1 ^ 2) / 2) = 0
    · rw [hx0, zero_mul]
      exact hCpos
    · have hxpos : 0 < |p.1| * Real.exp (-(p.1 ^ 2) / 2) :=
        lt_of_le_of_ne hxnonneg (Ne.symm hx0)
      calc (|p.1| * Real.exp (-(p.1 ^ 2) / 2)) * Real.exp (-(p.2 ^ 2) / 2)
          < (|p.1| * Real.exp (-(p.1 ^ 2) / 2)) * 1 :=
            mul_lt_mul_of_pos_left hylt hxpos
        _ = |p.1| * Real.exp (-(p.1 ^ 2) / 2) := mul_one _
        _ ≤ Real.exp (-(1 : ℝ) / 2) := hxle

private lemma f5_at_one : f5 ((1 : ℝ), (0 : ℝ)) = Real.exp (-(1 : ℝ) / 2) := by
  unfold f5
  norm_num

private lemma f5_at_neg_one : f5 ((-1 : ℝ), (0 : ℝ)) = -Real.exp (-(1 : ℝ) / 2) := by
  unfold f5
  norm_num

private lemma f5_global_le (q : ℝ × ℝ) :
    f5 q ≤ f5 ((1 : ℝ), (0 : ℝ)) := by
  rw [f5_at_one]
  exact (le_abs_self (f5 q)).trans (abs_f5_le q)

private lemma f5_global_ge (q : ℝ × ℝ) :
    f5 ((-1 : ℝ), (0 : ℝ)) ≤ f5 q := by
  rw [f5_at_neg_one]
  have h := abs_f5_le q
  have h2 : -|f5 q| ≤ f5 q := neg_abs_le (f5 q)
  linarith [h2, h]

private lemma localMax_at_one : IsLocalMax f5 ((1 : ℝ), (0 : ℝ)) := by
  unfold IsLocalMax IsMaxFilter
  exact Filter.Eventually.of_forall f5_global_le

private lemma localMin_at_neg_one : IsLocalMin f5 ((-1 : ℝ), (0 : ℝ)) := by
  unfold IsLocalMin IsMinFilter
  exact Filter.Eventually.of_forall f5_global_ge

private lemma localMax_candidate (p : ℝ × ℝ) (h : IsLocalMax f5 p) :
    p = ((1 : ℝ), (0 : ℝ)) ∨ p = ((-1 : ℝ), (0 : ℝ)) := by
  have hx := isLocalMax_sliceX h
  have hdx := hx.deriv_eq_zero
  rw [deriv_slice_x] at hdx
  have hexp : Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) ≠ 0 := (Real.exp_pos _).ne'
  have hx2 : p.1 ^ 2 = 1 := by
    have hzero : (1 - p.1 ^ 2) = 0 := by
      rcases mul_eq_zero.mp hdx with h1 | h2
      · linarith
      · exact absurd h2 hexp
    linarith
  have hy := isLocalMax_sliceY h
  have hdy := hy.deriv_eq_zero
  rw [deriv_slice_y] at hdy
  have hxy : p.1 * p.2 = 0 := by
    have hzero : -(p.1 * p.2) = 0 := by
      rcases mul_eq_zero.mp hdy with h1 | h2
      · exact h1
      · exact absurd h2 hexp
    linarith
  rcases sq_eq_one_iff.mp hx2 with h1 | h1
  · left
    have hp1ne : p.1 ≠ 0 := by
      rw [h1]
      norm_num
    have hp2 : p.2 = 0 := (mul_eq_zero.mp hxy).resolve_left hp1ne
    exact Prod.ext h1 hp2
  · right
    have hp1ne : p.1 ≠ 0 := by
      rw [h1]
      norm_num
    have hp2 : p.2 = 0 := (mul_eq_zero.mp hxy).resolve_left hp1ne
    exact Prod.ext h1 hp2

private lemma localMin_candidate (p : ℝ × ℝ) (h : IsLocalMin f5 p) :
    p = ((1 : ℝ), (0 : ℝ)) ∨ p = ((-1 : ℝ), (0 : ℝ)) := by
  have hx := isLocalMin_sliceX h
  have hdx := hx.deriv_eq_zero
  rw [deriv_slice_x] at hdx
  have hexp : Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) ≠ 0 := (Real.exp_pos _).ne'
  have hx2 : p.1 ^ 2 = 1 := by
    have hzero : (1 - p.1 ^ 2) = 0 := by
      rcases mul_eq_zero.mp hdx with h1 | h2
      · linarith
      · exact absurd h2 hexp
    linarith
  have hy := isLocalMin_sliceY h
  have hdy := hy.deriv_eq_zero
  rw [deriv_slice_y] at hdy
  have hxy : p.1 * p.2 = 0 := by
    have hzero : -(p.1 * p.2) = 0 := by
      rcases mul_eq_zero.mp hdy with h1 | h2
      · exact h1
      · exact absurd h2 hexp
    linarith
  rcases sq_eq_one_iff.mp hx2 with h1 | h1
  · left
    have hp1ne : p.1 ≠ 0 := by
      rw [h1]
      norm_num
    have hp2 : p.2 = 0 := (mul_eq_zero.mp hxy).resolve_left hp1ne
    exact Prod.ext h1 hp2
  · right
    have hp1ne : p.1 ≠ 0 := by
      rw [h1]
      norm_num
    have hp2 : p.2 = 0 := (mul_eq_zero.mp hxy).resolve_left hp1ne
    exact Prod.ext h1 hp2

private lemma not_localMax_of_seq {f : ℝ × ℝ → ℝ} {p0 : ℝ × ℝ} {q : ℕ → ℝ × ℝ}
    (hq : Tendsto q atTop (𝓝 p0)) (hgt : ∀ n, f p0 < f (q n)) :
    ¬ IsLocalMax f p0 := by
  intro h
  unfold IsLocalMax IsMaxFilter at h
  have hev : ∀ᶠ n in atTop, f (q n) ≤ f p0 := hq.eventually h
  obtain ⟨n, hn⟩ := Filter.Eventually.exists hev
  linarith [hgt n, hn]

private lemma not_localMin_of_seq {f : ℝ × ℝ → ℝ} {p0 : ℝ × ℝ} {q : ℕ → ℝ × ℝ}
    (hq : Tendsto q atTop (𝓝 p0)) (hlt : ∀ n, f (q n) < f p0) :
    ¬ IsLocalMin f p0 := by
  intro h
  unfold IsLocalMin IsMinFilter at h
  have hev : ∀ᶠ n in atTop, f p0 ≤ f (q n) := hq.eventually h
  obtain ⟨n, hn⟩ := Filter.Eventually.exists hev
  linarith [hlt n, hn]

private lemma one_div_add_one_pos (n : ℕ) :
    0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity

private lemma one_div_add_one_le_one (n : ℕ) :
    (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
  rw [div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

private lemma not_localMax_neg_one : ¬ IsLocalMax f5 ((-1 : ℝ), (0 : ℝ)) := by
  let q : ℕ → ℝ × ℝ := fun n => ((-1 : ℝ) + 1 / ((n : ℝ) + 1), (0 : ℝ))
  have hδ : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hx : Tendsto (fun n : ℕ => (-1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (-1 : ℝ)) := by
    have h := hδ.const_add (-1)
    simpa using h
  have hq : Tendsto q atTop (𝓝 ((-1 : ℝ), (0 : ℝ))) := by
    have h := hx.prodMk_nhds (tendsto_const_nhds (x := (0 : ℝ)))
    simpa [q] using h
  refine not_localMax_of_seq (f := f5) (p0 := ((-1 : ℝ), (0 : ℝ))) hq ?_
  intro n
  have hδpos := one_div_add_one_pos n
  have hδle := one_div_add_one_le_one n
  have hδpos' : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by simpa [one_div] using hδpos
  have hδle' : ((n : ℝ) + 1)⁻¹ ≤ 1 := by simpa [one_div] using hδle
  have hne1 : q n ≠ ((1 : ℝ), (0 : ℝ)) := by
    intro h
    have hfst := congrArg Prod.fst h
    simp [q] at hfst
    linarith
  have hne2 : q n ≠ ((-1 : ℝ), (0 : ℝ)) := by
    intro h
    have hfst := congrArg Prod.fst h
    simp [q] at hfst
    linarith
  have hlt := abs_f5_lt_of_ne (q n) hne1 hne2
  have hneg : -Real.exp (-(1 : ℝ) / 2) < f5 (q n) := (abs_lt.mp hlt).1
  rw [f5_at_neg_one]
  exact hneg

private lemma not_localMin_one : ¬ IsLocalMin f5 ((1 : ℝ), (0 : ℝ)) := by
  let q : ℕ → ℝ × ℝ := fun n => ((1 : ℝ) - 1 / ((n : ℝ) + 1), (0 : ℝ))
  have hδ : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hx : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 : ℝ)) := by
    have h' : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 ((1 : ℝ) - 0)) := by
      exact Filter.Tendsto.const_sub (f := fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) 1 hδ
    simpa using h'
  have hq : Tendsto q atTop (𝓝 ((1 : ℝ), (0 : ℝ))) := by
    have h := hx.prodMk_nhds (tendsto_const_nhds (x := (0 : ℝ)))
    simpa [q] using h
  refine not_localMin_of_seq (f := f5) (p0 := ((1 : ℝ), (0 : ℝ))) hq ?_
  intro n
  have hδpos := one_div_add_one_pos n
  have hδle := one_div_add_one_le_one n
  have hδpos' : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by simpa [one_div] using hδpos
  have hδle' : ((n : ℝ) + 1)⁻¹ ≤ 1 := by simpa [one_div] using hδle
  have hne1 : q n ≠ ((1 : ℝ), (0 : ℝ)) := by
    intro h
    have hfst := congrArg Prod.fst h
    simp [q] at hfst
    linarith
  have hne2 : q n ≠ ((-1 : ℝ), (0 : ℝ)) := by
    intro h
    have hfst := congrArg Prod.fst h
    simp [q] at hfst
    linarith
  have hlt := abs_f5_lt_of_ne (q n) hne1 hne2
  have hpos : f5 (q n) < Real.exp (-(1 : ℝ) / 2) := (abs_lt.mp hlt).2
  rw [f5_at_one]
  exact hpos

theorem p5 : p5_stmt := by
  unfold p5_stmt
  refine ⟨?_, ?_, f5_at_one, f5_at_neg_one⟩
  · intro p
    constructor
    · intro h
      rcases localMax_candidate p h with hp | hp
      · exact hp
      · exfalso
        exact not_localMax_neg_one (hp ▸ h)
    · intro hp
      rw [hp]
      exact localMax_at_one
  · intro p
    constructor
    · intro h
      rcases localMin_candidate p h with hp | hp
      · exfalso
        exact not_localMin_one (hp ▸ h)
      · exact hp
    · intro hp
      rw [hp]
      exact localMin_at_neg_one

end

end awesome_exams.ma127.final.y2025_spring.p5
