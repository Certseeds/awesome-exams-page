module

public import awesome_exams.ma127.midterm.y2025_spring.p8.statement
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2025_spring.p8

@[expose] public section

open Filter
open scoped Topology
private lemma tendsto_half_arg :
    Tendsto (fun t : ℝ => t / 2) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have h : Tendsto (fun t : ℝ => t / 2) (𝓝 (0 : ℝ)) (𝓝 (0 / 2)) :=
      (tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ))).div_const 2
    simpa using h.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := ({(0 : ℝ)}ᶜ)))
  · filter_upwards [self_mem_nhdsWithin (s := ({(0 : ℝ)}ᶜ))] with t ht
    have htne : t ≠ 0 := by simpa using ht
    exact div_ne_zero htne (by norm_num)

private lemma tendsto_sq_nhdsNE :
    Tendsto (fun x : ℝ => x ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have h : Tendsto (fun x : ℝ => x ^ 2) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ 2)) :=
      ((tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)))).pow 2
    simpa using h.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := ({(0 : ℝ)}ᶜ)))
  · filter_upwards [self_mem_nhdsWithin (s := ({(0 : ℝ)}ᶜ))] with x hx
    have hxne : x ≠ 0 := by simpa using hx
    exact pow_ne_zero 2 hxne

private lemma tendsto_one_sub_cos_div_sq :
    Tendsto (fun t : ℝ => (1 - Real.cos t) / t ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 (1 / 2)) := by
  have hsin := Real.tendsto_sin_div_nhdsNE_zero.comp tendsto_half_arg
  have hsq : Tendsto (fun t : ℝ => (1 / 2 : ℝ) * (Real.sin (t / 2) / (t / 2)) ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (1 / 2)) := by
    have := (hsin.pow 2).const_mul (1 / 2 : ℝ)
    simpa using this
  refine Filter.Tendsto.congr' ?_ hsq
  refine Filter.Eventually.of_forall fun t => ?_
  dsimp only
  have hcos : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
    have h := Real.cos_two_mul (t / 2)
    have h2 : 2 * (t / 2) = t := by ring
    rw [h2] at h
    have hs := Real.sin_sq (t / 2)
    nlinarith
  rw [hcos]
  field_simp [sq]

private lemma tendsto_log_one_add_div :
    Tendsto (fun t : ℝ => Real.log (1 + t) / t) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
  have hd : HasDerivAt (fun t : ℝ => Real.log (1 + t)) 1 0 := by
    have hlog : HasDerivAt Real.log 1 (1 + 0) := by
      simpa using Real.hasDerivAt_log (x := (1 : ℝ)) one_ne_zero
    have hinner : HasDerivAt (fun t : ℝ => 1 + t) 1 0 :=
      (hasDerivAt_id' (0 : ℝ)).const_add 1
    have h := hlog.comp 0 hinner
    simpa [Function.comp_def, one_mul] using h
  have h := hd.tendsto_slope_zero
  simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using h

private lemma tendsto_exp_sub_one_div :
    Tendsto (fun t : ℝ => (Real.exp t - 1) / t) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
  have hd : HasDerivAt (fun t : ℝ => Real.exp t) 1 0 := by
    simpa using Real.hasDerivAt_exp 0
  have h := hd.tendsto_slope_zero
  simpa [smul_eq_mul, div_eq_mul_inv, mul_comm, Real.exp_zero] using h

private noncomputable def tA (x : ℝ) : ℝ := x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4
private noncomputable def tB (x : ℝ) : ℝ := -x - x ^ 2 / 2 - x ^ 3 / 3 - x ^ 4 / 4
private noncomputable def tC (x : ℝ) : ℝ := -x ^ 2 - x ^ 4 / 2

private lemma taylor_abs_le_one {x : ℝ} (hx : |x| ≤ 1 / 3) :
    |tA x| ≤ 1 ∧ |tB x| ≤ 1 := by
  have hxle1 : |x| ≤ 1 := by linarith
  have hpow_le : ∀ k : ℕ, 1 ≤ k → |x| ^ k ≤ |x| := by
    intro k hk
    exact pow_le_of_le_one (abs_nonneg x) hxle1 (by omega)
  constructor
  · have h1 : |tA x| ≤ |x| + |x| ^ 2 / 2 + |x| ^ 3 / 3 + |x| ^ 4 / 4 := by
      dsimp [tA]
      have e1 : x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 =
          (x - x ^ 2 / 2) + (x ^ 3 / 3 - x ^ 4 / 4) := by ring
      rw [e1]
      calc |(x - x ^ 2 / 2) + (x ^ 3 / 3 - x ^ 4 / 4)|
          ≤ |x - x ^ 2 / 2| + |x ^ 3 / 3 - x ^ 4 / 4| := abs_add_le _ _
        _ ≤ (|x| + |x ^ 2 / 2|) + (|x ^ 3 / 3| + |x ^ 4 / 4|) :=
              add_le_add (abs_sub _ _) (abs_sub _ _)
        _ = |x| + |x| ^ 2 / 2 + |x| ^ 3 / 3 + |x| ^ 4 / 4 := by
              rw [abs_div, abs_pow, abs_div, abs_pow, abs_div, abs_pow]
              norm_num
              ring
    have hp2 : |x| ^ 2 ≤ |x| := hpow_le 2 (by norm_num)
    have hp3 : |x| ^ 3 ≤ |x| := hpow_le 3 (by norm_num)
    have hp4 : |x| ^ 4 ≤ |x| := hpow_le 4 (by norm_num)
    calc |tA x| ≤ |x| + |x| ^ 2 / 2 + |x| ^ 3 / 3 + |x| ^ 4 / 4 := h1
      _ ≤ 1 := by nlinarith [abs_nonneg x]
  · have h1 : |tB x| ≤ |x| + |x| ^ 2 / 2 + |x| ^ 3 / 3 + |x| ^ 4 / 4 := by
      dsimp [tB]
      have eB : -x - x ^ 2 / 2 - x ^ 3 / 3 - x ^ 4 / 4 =
          -((x + x ^ 2 / 2) + (x ^ 3 / 3 + x ^ 4 / 4)) := by ring
      rw [eB, abs_neg]
      calc |(x + x ^ 2 / 2) + (x ^ 3 / 3 + x ^ 4 / 4)|
          ≤ |x + x ^ 2 / 2| + |x ^ 3 / 3 + x ^ 4 / 4| := abs_add_le _ _
        _ ≤ (|x| + |x ^ 2 / 2|) + (|x ^ 3 / 3| + |x ^ 4 / 4|) :=
              add_le_add (abs_add_le _ _) (abs_add_le _ _)
        _ = |x| + |x| ^ 2 / 2 + |x| ^ 3 / 3 + |x| ^ 4 / 4 := by
              rw [abs_div, abs_pow, abs_div, abs_pow, abs_div, abs_pow]
              norm_num
              ring
    have hp2 : |x| ^ 2 ≤ |x| := hpow_le 2 (by norm_num)
    have hp3 : |x| ^ 3 ≤ |x| := hpow_le 3 (by norm_num)
    have hp4 : |x| ^ 4 ≤ |x| := hpow_le 4 (by norm_num)
    calc |tB x| ≤ |x| + |x| ^ 2 / 2 + |x| ^ 3 / 3 + |x| ^ 4 / 4 := h1
      _ ≤ 1 := by nlinarith [abs_nonneg x]

private lemma log_taylor_bounds {x : ℝ} (hx : |x| ≤ 1 / 3) :
    |Real.log (1 - x) - tB x| ≤ 4 * |x| ^ 5 ∧
    |Real.log (1 + x) - tA x| ≤ 4 * |x| ^ 5 ∧
    |Real.log (1 - x ^ 2) - tC x| ≤ |x| ^ 4 := by
  have hxabslt : |x| < 1 := by linarith
  have hEm_raw := Real.abs_log_sub_add_sum_range_le (x := x) hxabslt 4
  have hEm : |Real.log (1 - x) - tB x| ≤ 4 * |x| ^ 5 := by
    have hsum : (∑ i ∈ Finset.range 4, x ^ (i + 1) / ((i : ℝ) + 1)) = -tB x := by
      dsimp [tB]
      simp [Finset.sum_range_succ]
      ring
    have hrewrite : (∑ i ∈ Finset.range 4, x ^ (i + 1) / ((i : ℝ) + 1)) + Real.log (1 - x) =
        Real.log (1 - x) - tB x := by
      rw [hsum]
      ring
    rw [hrewrite] at hEm_raw
    have hden : (0 : ℝ) < 1 - |x| := by linarith
    calc |Real.log (1 - x) - tB x| ≤ |x| ^ 5 / (1 - |x|) := hEm_raw
      _ ≤ 4 * |x| ^ 5 := by
        rw [div_le_iff₀ hden]
        have hx5 : (0 : ℝ) ≤ |x| ^ 5 := pow_nonneg (abs_nonneg x) 5
        nlinarith
  have hEp_raw := Real.abs_log_sub_add_sum_range_le (x := -x) (by simpa using hxabslt) 4
  have hEp : |Real.log (1 + x) - tA x| ≤ 4 * |x| ^ 5 := by
    have hsum : (∑ i ∈ Finset.range 4, (-x) ^ (i + 1) / ((i : ℝ) + 1)) = -tA x := by
      dsimp [tA]
      simp [Finset.sum_range_succ]
      ring
    have hrewrite : (∑ i ∈ Finset.range 4, (-x) ^ (i + 1) / ((i : ℝ) + 1)) + Real.log (1 - -x) =
        Real.log (1 + x) - tA x := by
      rw [hsum]
      ring_nf
    rw [hrewrite] at hEp_raw
    have hEp_raw' : |Real.log (1 + x) - tA x| ≤ |x| ^ 5 / (1 - |x|) := by
      simpa [abs_neg] using hEp_raw
    have hden : (0 : ℝ) < 1 - |x| := by linarith
    calc |Real.log (1 + x) - tA x| ≤ |x| ^ 5 / (1 - |x|) := hEp_raw'
      _ ≤ 4 * |x| ^ 5 := by
        rw [div_le_iff₀ hden]
        have hx5 : (0 : ℝ) ≤ |x| ^ 5 := pow_nonneg (abs_nonneg x) 5
        nlinarith
  have hx2lt : |x ^ 2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg x)]
    have hx2le : |x| ^ 2 ≤ (1 / 3) ^ 2 := by nlinarith [abs_nonneg x]
    have hxeq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    rw [hxeq]
    nlinarith
  have hE3_raw := Real.abs_log_sub_add_sum_range_le (x := x ^ 2) hx2lt 2
  have hE3 : |Real.log (1 - x ^ 2) - tC x| ≤ |x| ^ 4 := by
    have hsum : (∑ i ∈ Finset.range 2, (x ^ 2) ^ (i + 1) / ((i : ℝ) + 1)) = -tC x := by
      dsimp [tC]
      simp [Finset.sum_range_succ]
      ring
    have hrewrite : (∑ i ∈ Finset.range 2, (x ^ 2) ^ (i + 1) / ((i : ℝ) + 1)) +
        Real.log (1 - x ^ 2) = Real.log (1 - x ^ 2) - tC x := by
      rw [hsum]
      ring
    rw [hrewrite] at hE3_raw
    have hx2le : |x| ^ 2 ≤ 1 / 9 := by
      have hxnonneg : (0 : ℝ) ≤ |x| := abs_nonneg x
      nlinarith
    have hx6 : (x ^ 2) ^ 3 = |x| ^ 6 := by
      rw [show x ^ 2 = |x| ^ 2 by rw [sq_abs]]
      rw [← pow_mul]
    have hE3_raw' : |Real.log (1 - x ^ 2) - tC x| ≤ |x| ^ 6 / (1 - |x| ^ 2) := by
      simpa [hx6, sq_abs x] using hE3_raw
    calc |Real.log (1 - x ^ 2) - tC x| ≤ |x| ^ 6 / (1 - |x| ^ 2) := hE3_raw'
      _ ≤ |x| ^ 4 := by
        have hdenpos : (0 : ℝ) < 1 - |x| ^ 2 := by nlinarith [abs_nonneg x]
        rw [div_le_iff₀ hdenpos]
        have hx4nonneg : (0 : ℝ) ≤ |x| ^ 4 := by positivity
        have hpow : |x| ^ 6 = |x| ^ 4 * |x| ^ 2 := by ring
        rw [hpow]
        nlinarith [mul_le_mul_of_nonneg_left hx2le hx4nonneg]
  exact ⟨hEm, hEp, hE3⟩

private lemma poly_head_bound {x : ℝ} (hx : |x| ≤ 1 / 3) :
    |x ^ 4 / 12 + (5 / 36) * x ^ 6 + (1 / 16) * x ^ 8| ≤ |x| ^ 4 := by
  have hx2le : |x| ^ 2 ≤ 1 / 9 := by
    have hxnonneg : (0 : ℝ) ≤ |x| := abs_nonneg x
    nlinarith
  have h4nonneg : (0 : ℝ) ≤ |x| ^ 4 := by positivity
  have hx6abs : x ^ 6 = |x| ^ 6 := by
    rw [← abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ x ^ 6)]
  have hx8abs : x ^ 8 = |x| ^ 8 := by
    rw [← abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ x ^ 8)]
  have hx4abs : x ^ 4 = |x| ^ 4 := by
    rw [← abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ x ^ 4)]
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ x ^ 4 / 12 + (5 / 36) * x ^ 6 + (1 / 16) * x ^ 8)]
  rw [hx4abs, hx6abs, hx8abs]
  have h6 : |x| ^ 6 ≤ (1 / 9) * |x| ^ 4 := by
    have he : |x| ^ 6 = |x| ^ 4 * |x| ^ 2 := by ring
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_left hx2le h4nonneg]
  have h8 : |x| ^ 8 ≤ (1 / 81) * |x| ^ 4 := by
    have hx2sq : (|x| ^ 2) ^ 2 ≤ (1 / 9) ^ 2 := by
      nlinarith [abs_nonneg x, sq_nonneg (|x| ^ 2)]
    have he : |x| ^ 8 = |x| ^ 4 * (|x| ^ 2) ^ 2 := by ring
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_left hx2sq h4nonneg]
  nlinarith [pow_nonneg (abs_nonneg x) 4]

private lemma tail_bound (x A B ep em e3 : ℝ) (hx : |x| ≤ 1 / 3)
    (hB_abs : |B| ≤ 1) (hA_abs : |A| ≤ 1)
    (hEp : |ep| ≤ 4 * |x| ^ 5) (hEm : |em| ≤ 4 * |x| ^ 5)
    (hE3 : |e3| ≤ |x| ^ 4) :
    |B * ep + A * em + ep * em - e3| ≤ 25 * |x| ^ 4 := by
  have hxle1 : |x| ≤ 1 := by linarith
  have h4nonneg : (0 : ℝ) ≤ |x| ^ 4 := by positivity
  have hp45 : |x| ^ 5 ≤ |x| ^ 4 :=
    pow_le_pow_of_le_one (abs_nonneg x) hxle1 (by norm_num : 4 ≤ 5)
  have hp104 : |x| ^ 10 ≤ |x| ^ 4 :=
    pow_le_pow_of_le_one (abs_nonneg x) hxle1 (by norm_num : 4 ≤ 10)
  have hBep : |B * ep| ≤ 4 * |x| ^ 4 := by
    rw [abs_mul]
    have h := mul_le_mul hB_abs hEp (abs_nonneg ep) (by norm_num : (0 : ℝ) ≤ 1)
    calc |B| * |ep| ≤ 1 * (4 * |x| ^ 5) := h
      _ = 4 * |x| ^ 5 := by ring
      _ ≤ 4 * |x| ^ 4 := mul_le_mul_of_nonneg_left hp45 (by norm_num : (0 : ℝ) ≤ 4)
  have hAem : |A * em| ≤ 4 * |x| ^ 4 := by
    rw [abs_mul]
    have h := mul_le_mul hA_abs hEm (abs_nonneg em) (by norm_num : (0 : ℝ) ≤ 1)
    calc |A| * |em| ≤ 1 * (4 * |x| ^ 5) := h
      _ = 4 * |x| ^ 5 := by ring
      _ ≤ 4 * |x| ^ 4 := mul_le_mul_of_nonneg_left hp45 (by norm_num : (0 : ℝ) ≤ 4)
  have hEpem : |ep * em| ≤ 16 * |x| ^ 4 := by
    rw [abs_mul]
    have h := mul_le_mul hEp hEm (abs_nonneg em) (by positivity : (0 : ℝ) ≤ 4 * |x| ^ 5)
    calc |ep| * |em| ≤ (4 * |x| ^ 5) * (4 * |x| ^ 5) := h
      _ = 16 * |x| ^ 10 := by ring
      _ ≤ 16 * |x| ^ 4 := mul_le_mul_of_nonneg_left hp104 (by norm_num : (0 : ℝ) ≤ 16)
  have htri : |B * ep + A * em + ep * em - e3| ≤
      |B * ep| + |A * em| + |ep * em| + |e3| := by
    have e1 : B * ep + A * em + ep * em - e3 =
        (B * ep + A * em) + (ep * em + -e3) := by ring
    rw [e1]
    calc |(B * ep + A * em) + (ep * em + -e3)|
        ≤ |B * ep + A * em| + |ep * em + -e3| := abs_add_le _ _
      _ ≤ (|B * ep| + |A * em|) + (|ep * em| + |e3|) := by
            have h1 : |B * ep + A * em| ≤ |B * ep| + |A * em| := abs_add_le _ _
            have h2 : |ep * em + -e3| ≤ |ep * em| + |e3| := by
              simpa [abs_neg] using abs_add_le (ep * em) (-e3)
            exact add_le_add h1 h2
      _ = |B * ep| + |A * em| + |ep * em| + |e3| := by ring
  calc |B * ep + A * em + ep * em - e3|
      ≤ |B * ep| + |A * em| + |ep * em| + |e3| := htri
    _ ≤ 4 * |x| ^ 4 + 4 * |x| ^ 4 + 16 * |x| ^ 4 + |x| ^ 4 :=
          add_le_add (add_le_add (add_le_add hBep hAem) hEpem) hE3
    _ = 25 * |x| ^ 4 := by ring

private lemma numerator_bound {x : ℝ} (hx : |x| ≤ 1 / 3) :
    |Real.log (1 + x) * Real.log (1 - x) - Real.log (1 - x ^ 2)| ≤ 100 * |x| ^ 4 := by
  have hA := (taylor_abs_le_one hx).1
  have hB := (taylor_abs_le_one hx).2
  have htb := log_taylor_bounds hx
  have hpoly := poly_head_bound hx
  have hN_eq : Real.log (1 + x) * Real.log (1 - x) - Real.log (1 - x ^ 2) =
      (x ^ 4 / 12 + (5 / 36) * x ^ 6 + (1 / 16) * x ^ 8) +
        (tB x * (Real.log (1 + x) - tA x) + tA x * (Real.log (1 - x) - tB x) +
          (Real.log (1 + x) - tA x) * (Real.log (1 - x) - tB x) -
          (Real.log (1 - x ^ 2) - tC x)) := by
    dsimp [tA, tB, tC]
    ring
  have hres := tail_bound x (tA x) (tB x) (Real.log (1 + x) - tA x)
    (Real.log (1 - x) - tB x) (Real.log (1 - x ^ 2) - tC x) hx
    hB hA htb.2.1 htb.1 htb.2.2
  rw [hN_eq]
  calc |(x ^ 4 / 12 + (5 / 36) * x ^ 6 + (1 / 16) * x ^ 8) +
        (tB x * (Real.log (1 + x) - tA x) + tA x * (Real.log (1 - x) - tB x) +
          (Real.log (1 + x) - tA x) * (Real.log (1 - x) - tB x) -
          (Real.log (1 - x ^ 2) - tC x))|
      ≤ |x ^ 4 / 12 + (5 / 36) * x ^ 6 + (1 / 16) * x ^ 8| +
          |tB x * (Real.log (1 + x) - tA x) + tA x * (Real.log (1 - x) - tB x) +
            (Real.log (1 + x) - tA x) * (Real.log (1 - x) - tB x) -
            (Real.log (1 - x ^ 2) - tC x)| := abs_add_le _ _
    _ ≤ |x| ^ 4 + 25 * |x| ^ 4 := add_le_add hpoly hres
    _ ≤ 100 * |x| ^ 4 := by
      calc |x| ^ 4 + 25 * |x| ^ 4 = 26 * |x| ^ 4 := by ring
        _ ≤ 100 * |x| ^ 4 :=
              mul_le_mul_of_nonneg_right (by norm_num : (26 : ℝ) ≤ 100)
                (by positivity)

private lemma log_one_sub_cos_ge {x : ℝ} (hx : 0 < |x|) (hxle : |x| ≤ 1 / 3) :
    Real.log (1 / |x|) ≤ |Real.log (1 - Real.cos x)| := by
  set r : ℝ := |x| with hrdef
  have hrpos : 0 < r := by simpa [hrdef] using hx
  have hrle : r ≤ 1 / 3 := by simpa [hrdef] using hxle
  have hxr : x ^ 2 = r ^ 2 := by
    rw [hrdef, sq_abs]
  have hcos_le : Real.cos x ≤ 1 - 2 / Real.pi ^ 2 * x ^ 2 := by
    apply Real.cos_le_one_sub_mul_cos_sq
    have hxlepi : |x| ≤ Real.pi := by nlinarith [Real.pi_gt_three]
    simpa [hrdef] using hxlepi
  have hpos : 0 < 1 - Real.cos x := by
    have hcoef : (0 : ℝ) < 2 / Real.pi ^ 2 := by positivity
    have hx2pos : 0 < x ^ 2 := by rw [hxr]; positivity
    have hprod : 0 < 2 / Real.pi ^ 2 * x ^ 2 := mul_pos hcoef hx2pos
    linarith [hcos_le]
  have hupper : 1 - Real.cos x ≤ x ^ 2 / 2 := by
    have h := Real.one_sub_sq_div_two_le_cos (x := x)
    linarith
  have hlog_le : Real.log (1 - Real.cos x) ≤ Real.log (x ^ 2 / 2) :=
    Real.log_le_log hpos hupper
  have hlog_inv_gt : (1 : ℝ) < 1 / r := by
    rw [lt_div_iff₀ hrpos]
    linarith
  have hlog_inv_pos : 0 < Real.log (1 / r) := Real.log_pos hlog_inv_gt
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_calc : Real.log (x ^ 2 / 2) = -(2 * Real.log (1 / r) + Real.log 2) := by
    have hx2pos : (0 : ℝ) < x ^ 2 := by rw [hxr]; positivity
    rw [Real.log_div hx2pos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
    rw [hxr, Real.log_pow]
    have hlogr : Real.log r = - Real.log (1 / r) := by
      have hinv : (1 / r) = r⁻¹ := by rw [one_div]
      rw [hinv, Real.log_inv]
      ring
    rw [hlogr]
    ring
  have hneg : Real.log (1 - Real.cos x) ≤ - Real.log (1 / r) := by
    calc Real.log (1 - Real.cos x) ≤ Real.log (x ^ 2 / 2) := hlog_le
      _ = -(2 * Real.log (1 / r) + Real.log 2) := hlog_calc
      _ ≤ - Real.log (1 / r) := by linarith
  have hneglog : Real.log (1 - Real.cos x) < 0 := by linarith
  rw [abs_of_neg hneglog]
  linarith

private lemma denom_lower {x : ℝ} (hx : 0 < |x|) (hxle : |x| ≤ 1 / 3) :
    |x| ^ 2 * Real.log (1 / |x|) ≤ |x ^ 2 * Real.log (1 - Real.cos x)| := by
  rw [sq_abs, abs_mul, abs_of_nonneg (sq_nonneg x)]
  exact mul_le_mul_of_nonneg_left (log_one_sub_cos_ge hx hxle) (sq_nonneg x)

theorem p8_1 : p8_1_stmt := by
  have hsq0 : Tendsto (fun x : ℝ => x ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => x ^ 2) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ 2)) :=
      (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ))).pow 2
    simpa using h.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := ({(0 : ℝ)}ᶜ)))
  have hlim_bound : Tendsto (fun x : ℝ => (100 / Real.log 3) * x ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have := hsq0.const_mul (100 / Real.log 3)
    simpa using this
  have hlog3pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hbound : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ),
      ‖(Real.log (1 + x) * Real.log (1 - x) - Real.log (1 - x ^ 2)) /
        (x ^ 2 * Real.log (1 - Real.cos x))‖ ≤ (100 / Real.log 3) * x ^ 2 := by
    have hballmem : Metric.ball (0 : ℝ) (1 / 3) ∈ 𝓝[≠] (0 : ℝ) :=
      nhdsWithin_le_nhds (a := (0 : ℝ)) (s := ({(0 : ℝ)}ᶜ))
        (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 3))
    filter_upwards [self_mem_nhdsWithin (s := ({(0 : ℝ)}ᶜ)), hballmem] with x hxne hball
    have hxne' : x ≠ 0 := by simpa using hxne
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hball
    have hxle : |x| ≤ 1 / 3 := le_of_lt hball
    have hxabs : 0 < |x| := abs_pos.mpr hxne'
    have hN := numerator_bound hxle
    have hD := denom_lower hxabs hxle
    have hrpos : 0 < |x| := hxabs
    have hr2pos : 0 < |x| ^ 2 := by positivity
    have hlog3_le : Real.log 3 ≤ Real.log (1 / |x|) := by
      apply Real.log_le_log (by norm_num : (0 : ℝ) < 3)
      rw [le_div_iff₀ hrpos]
      linarith
    have hDge : |x| ^ 2 * Real.log 3 ≤ |x ^ 2 * Real.log (1 - Real.cos x)| := by
      calc |x| ^ 2 * Real.log 3 ≤ |x| ^ 2 * Real.log (1 / |x|) :=
            mul_le_mul_of_nonneg_left hlog3_le (sq_nonneg |x|)
        _ ≤ |x ^ 2 * Real.log (1 - Real.cos x)| := hD
    have hDpos : 0 < |x ^ 2 * Real.log (1 - Real.cos x)| :=
      lt_of_lt_of_le (mul_pos hr2pos hlog3pos) hDge
    rw [Real.norm_eq_abs, abs_div]
    have hquot : |Real.log (1 + x) * Real.log (1 - x) - Real.log (1 - x ^ 2)| /
        |x ^ 2 * Real.log (1 - Real.cos x)| ≤
        (100 * |x| ^ 4) / (|x| ^ 2 * Real.log 3) := by
      calc |Real.log (1 + x) * Real.log (1 - x) - Real.log (1 - x ^ 2)| /
          |x ^ 2 * Real.log (1 - Real.cos x)|
          ≤ (100 * |x| ^ 4) / |x ^ 2 * Real.log (1 - Real.cos x)| := by
            gcongr
        _ ≤ (100 * |x| ^ 4) / (|x| ^ 2 * Real.log 3) := by
            gcongr
    have hsimpl : (100 * |x| ^ 4) / (|x| ^ 2 * Real.log 3) = (100 / Real.log 3) * x ^ 2 := by
      have hx2eq : |x| ^ 2 = x ^ 2 := sq_abs x
      have hx4eq : |x| ^ 4 = x ^ 4 := by
        rw [← abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ x ^ 4)]
      rw [hx2eq, hx4eq]
      have hx2ne : x ^ 2 ≠ 0 := pow_ne_zero 2 hxne'
      field_simp [hx2ne, hlog3pos.ne']
    rw [hsimpl] at hquot
    exact hquot
  exact squeeze_zero_norm' hbound hlim_bound

theorem p8_2 : p8_2_stmt := by
  have hsq0 : Tendsto (fun x : ℝ => x ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    tendsto_sq_nhdsNE.mono_right (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := ({(0 : ℝ)}ᶜ)))
  have hu : Tendsto (fun x : ℝ => Real.log (1 + x ^ 2) / x ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    simpa [Function.comp_def] using tendsto_log_one_add_div.comp tendsto_sq_nhdsNE
  have hu0 : Tendsto (fun x : ℝ => Real.log (1 + x ^ 2)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hprod : Tendsto (fun x : ℝ => (Real.log (1 + x ^ 2) / x ^ 2) * x ^ 2)
        (𝓝[≠] (0 : ℝ)) (𝓝 (1 * 0)) := hu.mul hsq0
    have hprod' : Tendsto (fun x : ℝ => (Real.log (1 + x ^ 2) / x ^ 2) * x ^ 2)
        (𝓝[≠] (0 : ℝ)) (𝓝 0) := by simpa using hprod
    refine Filter.Tendsto.congr' ?_ hprod'
    filter_upwards [self_mem_nhdsWithin (s := ({(0 : ℝ)}ᶜ))] with x hx
    have hxne : x ≠ 0 := by simpa using hx
    have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hxne
    field_simp [hx2]
  have hpos : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ),
      (1 / 2 : ℝ) < Real.log (1 + x ^ 2) / x ^ 2 := by
    have h := (Metric.tendsto_nhds.mp hu) (1 / 2) (by norm_num)
    filter_upwards [h] with x hx
    rw [Real.dist_eq] at hx
    have hlt := abs_lt.mp hx
    linarith
  have huev : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), Real.log (1 + x ^ 2) ≠ 0 := by
    filter_upwards [hpos, self_mem_nhdsWithin (s := ({(0 : ℝ)}ᶜ))] with x hxpos hx
    intro hu0
    have hxne : x ≠ 0 := by simpa using hx
    have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hxne
    rw [hu0, zero_div] at hxpos
    norm_num at hxpos
  have huN : Tendsto (fun x : ℝ => Real.log (1 + x ^ 2)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu0, huev⟩
  have hA1 : Tendsto (fun x : ℝ =>
      (1 - Real.cos (Real.log (1 + x ^ 2))) / (Real.log (1 + x ^ 2)) ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (1 / 2)) :=
    tendsto_one_sub_cos_div_sq.comp huN
  have hA2 : Tendsto (fun x : ℝ => (Real.log (1 + x ^ 2) / x ^ 2) ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    simpa using hu.pow 2
  have hA_lim : Tendsto (fun x : ℝ =>
      ((1 - Real.cos (Real.log (1 + x ^ 2))) / (Real.log (1 + x ^ 2)) ^ 2) *
        (Real.log (1 + x ^ 2) / x ^ 2) ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (1 / 2)) := by
    have h := hA1.mul hA2
    simpa using h
  have hS : Tendsto (fun x : ℝ => Real.sin (x ^ 2) / x ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    simpa [Function.comp_def] using Real.tendsto_sin_div_nhdsNE_zero.comp tendsto_sq_nhdsNE
  have hexp : Tendsto (fun x : ℝ => (Real.exp (x ^ 2) - 1) / x ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    simpa [Function.comp_def] using tendsto_exp_sub_one_div.comp tendsto_sq_nhdsNE
  have hB_lim : Tendsto (fun x : ℝ =>
      (Real.exp (x ^ 2) - 1) / x ^ 2 + (1 - Real.cos x) / x ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (1 + 1 / 2)) := hexp.add tendsto_one_sub_cos_div_sq
  have hSB_lim : Tendsto (fun x : ℝ =>
      (Real.sin (x ^ 2) / x ^ 2) *
        ((Real.exp (x ^ 2) - 1) / x ^ 2 + (1 - Real.cos x) / x ^ 2))
      (𝓝[≠] (0 : ℝ)) (𝓝 (3 / 2)) := by
    have h := hS.mul hB_lim
    convert h using 1
    norm_num
  have hSB_ev : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ),
      (Real.sin (x ^ 2) / x ^ 2) *
        ((Real.exp (x ^ 2) - 1) / x ^ 2 + (1 - Real.cos x) / x ^ 2) ≠ 0 := by
    have h := (Metric.tendsto_nhds.mp hSB_lim) (3 / 2) (by norm_num)
    filter_upwards [h] with x hx
    rw [Real.dist_eq] at hx
    have hlt := abs_lt.mp hx
    linarith
  have hquot : Tendsto (fun x : ℝ =>
      (((1 - Real.cos (Real.log (1 + x ^ 2))) / (Real.log (1 + x ^ 2)) ^ 2) *
        (Real.log (1 + x ^ 2) / x ^ 2) ^ 2) /
      ((Real.sin (x ^ 2) / x ^ 2) *
        ((Real.exp (x ^ 2) - 1) / x ^ 2 + (1 - Real.cos x) / x ^ 2)))
      (𝓝[≠] (0 : ℝ)) (𝓝 (1 / 3)) := by
    have h := hA_lim.div hSB_lim (by norm_num : (3 / 2 : ℝ) ≠ 0)
    convert h using 1
    norm_num
  have hfg : (fun x : ℝ => (1 - Real.cos (Real.log (1 + x ^ 2))) /
      (Real.sin (x ^ 2) * (Real.exp (x ^ 2) - Real.cos x))) =ᶠ[𝓝[≠] (0 : ℝ)]
      (fun x : ℝ =>
        (((1 - Real.cos (Real.log (1 + x ^ 2))) / (Real.log (1 + x ^ 2)) ^ 2) *
          (Real.log (1 + x ^ 2) / x ^ 2) ^ 2) /
        ((Real.sin (x ^ 2) / x ^ 2) *
          ((Real.exp (x ^ 2) - 1) / x ^ 2 + (1 - Real.cos x) / x ^ 2))) := by
    filter_upwards [self_mem_nhdsWithin (s := ({(0 : ℝ)}ᶜ)), huev, hSB_ev] with x hx hue hsb
    have hxne : x ≠ 0 := by simpa using hx
    have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hxne
    have hu2 : Real.log (1 + x ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hue
    field_simp [hx2, hu2, hue, hsb]
    ring
  exact Filter.Tendsto.congr' hfg.symm hquot

end

end awesome_exams.ma127.midterm.y2025_spring.p8
