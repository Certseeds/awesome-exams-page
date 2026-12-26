module

public import awesome_exams.ma117.midterm.y2024_fall.p1_4.statement
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.GDelta.MetrizableSpace

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2024_fall.p1_4

open Filter Topology

public section


noncomputable def g14 (x : ℝ) : ℝ :=
  2 * x * Real.sin (1 / x) - Real.cos (1 / x)

noncomputable def g14' (x : ℝ) : ℝ :=
  2 * Real.sin (1 / x) - 2 / x * Real.cos (1 / x) - Real.sin (1 / x) / x ^ 2

lemma f14_of_ne {x : ℝ} (hx : x ≠ 0) :
    f14 x = x ^ 2 * Real.sin (1 / x) := by
  simp [f14, hx]

private lemma neg_one_pow_even (k : ℕ) : (-1 : ℝ) ^ (2 * k) = 1 := by
  rw [pow_mul, neg_one_sq, one_pow]

private lemma neg_one_pow_odd (k : ℕ) : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
  rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]

lemma hasDerivAt_f14_ne {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt f14 (g14 x) x := by
  have hpow : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hinv : HasDerivAt (fun y : ℝ => 1 / y) (-(x ^ 2)⁻¹) x := by
    simpa [one_div] using hasDerivAt_inv hx
  have hsin : HasDerivAt (fun y : ℝ => Real.sin (1 / y))
      (Real.cos (1 / x) * (-(x ^ 2)⁻¹)) x := by
    have h0 := (Real.hasDerivAt_sin (1 / x)).comp x hinv
    simpa [Function.comp_def] using h0
  have hprod0 := hpow.mul hsin
  have hprod : HasDerivAt (fun y : ℝ => y ^ 2 * Real.sin (1 / y))
      (2 * x * Real.sin (1 / x) + x ^ 2 * (Real.cos (1 / x) * (-(x ^ 2)⁻¹))) x := by
    convert hprod0 using 1
  have hval : 2 * x * Real.sin (1 / x) +
      x ^ 2 * (Real.cos (1 / x) * (-(x ^ 2)⁻¹)) = g14 x := by
    unfold g14
    have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
    field_simp [hx2]
    ring
  have hprod' : HasDerivAt (fun y : ℝ => y ^ 2 * Real.sin (1 / y)) (g14 x) x := by
    rw [← hval]
    exact hprod
  have hloc : f14 =ᶠ[𝓝 x] fun y : ℝ => y ^ 2 * Real.sin (1 / y) := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact f14_of_ne hy
  exact hprod'.congr_of_eventuallyEq hloc

lemma hasDerivAt_f14_zero : HasDerivAt f14 0 0 := by
  have hf0 : f14 (0 : ℝ) = 0 := by simp [f14]
  have hbound : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ),
      ‖t⁻¹ • (f14 (0 + t) - f14 0)‖ ≤ |t| := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htne : t ≠ 0 := by
      simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using ht
    have hsimp : t⁻¹ • (f14 (0 + t) - f14 0) = t * Real.sin (1 / t) := by
      rw [hf0, zero_add, f14_of_ne htne, sub_zero, smul_eq_mul]
      field_simp [htne]
    rw [hsimp, Real.norm_eq_abs, abs_mul]
    have hsin : |Real.sin (1 / t)| ≤ 1 := Real.abs_sin_le_one (1 / t)
    exact mul_le_of_le_one_right (abs_nonneg t) hsin
  have ha : Tendsto (fun t : ℝ => |t|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hx : Tendsto (fun t : ℝ => t) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_right nhdsWithin_le_nhds
    simpa using hx.abs
  exact hasDerivAt_iff_tendsto_slope_zero.mpr (squeeze_zero_norm' hbound ha)

lemma deriv_f14_of_ne {x : ℝ} (hx : x ≠ 0) : deriv f14 x = g14 x :=
  (hasDerivAt_f14_ne hx).deriv

lemma deriv_f14_zero : deriv f14 (0 : ℝ) = 0 :=
  hasDerivAt_f14_zero.deriv

lemma hasDerivAt_g14 {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt g14 (g14' x) x := by
  have hinv : HasDerivAt (fun y : ℝ => 1 / y) (-(x ^ 2)⁻¹) x := by
    simpa [one_div] using hasDerivAt_inv hx
  have hsin : HasDerivAt (fun y : ℝ => Real.sin (1 / y))
      (Real.cos (1 / x) * (-(x ^ 2)⁻¹)) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (1 / x)).comp x hinv
  have hcos : HasDerivAt (fun y : ℝ => Real.cos (1 / y))
      (-Real.sin (1 / x) * (-(x ^ 2)⁻¹)) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (1 / x)).comp x hinv
  have hmul0 := (hasDerivAt_id x).mul hsin
  have hmul : HasDerivAt (fun y : ℝ => y * Real.sin (1 / y))
      (1 * Real.sin (1 / x) + x * (Real.cos (1 / x) * (-(x ^ 2)⁻¹))) x := by
    convert hmul0 using 1
    · funext y
      simp
    · simp
  have h2mul := hmul.const_mul (2 : ℝ)
  have hsub0 := h2mul.sub hcos
  have hderiv : HasDerivAt g14
      (2 * (1 * Real.sin (1 / x) + x * (Real.cos (1 / x) * (-(x ^ 2)⁻¹))) -
        (-Real.sin (1 / x) * (-(x ^ 2)⁻¹))) x := by
    have hfun : g14 = fun y : ℝ => 2 * (y * Real.sin (1 / y)) - Real.cos (1 / y) := by
      funext y
      unfold g14
      ring
    rw [hfun]
    exact hsub0
  have hval : 2 * (1 * Real.sin (1 / x) + x * (Real.cos (1 / x) * (-(x ^ 2)⁻¹))) -
      (-Real.sin (1 / x) * (-(x ^ 2)⁻¹)) = g14' x := by
    unfold g14'
    have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
    field_simp [hx2]
    ring
  rwa [hval] at hderiv

lemma hasDerivAt_deriv_f14 {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (deriv f14) (g14' x) x := by
  have hev : deriv f14 =ᶠ[𝓝 x] g14 := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact deriv_f14_of_ne hy
  exact (hasDerivAt_g14 hx).congr_of_eventuallyEq hev

lemma deriv_deriv_f14_of_ne {x : ℝ} (hx : x ≠ 0) :
    deriv (deriv f14) x = g14' x :=
  (hasDerivAt_deriv_f14 hx).deriv

lemma g14'_eq_inv (x u : ℝ) (hx : x ≠ 0) (hu : 1 / x = u) :
    g14' x = 2 * Real.sin u - 2 * u * Real.cos u - u ^ 2 * Real.sin u := by
  unfold g14'
  have h2x : (2 : ℝ) / x = 2 * u := by
    rw [← mul_one_div, hu]
  have hx2 : (1 : ℝ) / x ^ 2 = u ^ 2 := by
    have h1 : (1 : ℝ) / x ^ 2 = (1 / x) ^ 2 := by
      field_simp [hx]
    rw [h1, hu]
  rw [hu, h2x]
  rw [div_eq_mul_one_div, hx2]
  ring

lemma g14'_inv_nat_mul_pi (m : ℕ) (hm : 0 < m) :
    g14' (1 / ((m : ℝ) * Real.pi)) =
      -2 * (m : ℝ) * Real.pi * (-1 : ℝ) ^ m := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hden : (m : ℝ) * Real.pi ≠ 0 := mul_ne_zero hm0 Real.pi_ne_zero
  have hx : (1 : ℝ) / ((m : ℝ) * Real.pi) ≠ 0 := one_div_ne_zero hden
  have hinv : (1 : ℝ) / (1 / ((m : ℝ) * Real.pi)) = (m : ℝ) * Real.pi := by
    field_simp [hden]
  rw [g14'_eq_inv _ _ hx hinv, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
  ring

lemma g14'_neg_inv_nat_mul_pi (m : ℕ) (hm : 0 < m) :
    g14' (-(1 / ((m : ℝ) * Real.pi))) =
      2 * (m : ℝ) * Real.pi * (-1 : ℝ) ^ m := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hden : (m : ℝ) * Real.pi ≠ 0 := mul_ne_zero hm0 Real.pi_ne_zero
  have hx : -(1 / ((m : ℝ) * Real.pi)) ≠ 0 := by
    exact neg_ne_zero.mpr (one_div_ne_zero hden)
  have hinv : (1 : ℝ) / (-(1 / ((m : ℝ) * Real.pi))) = -((m : ℝ) * Real.pi) := by
    field_simp [hden]
  rw [g14'_eq_inv _ _ hx hinv, Real.sin_neg, Real.cos_neg,
    Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
  ring

lemma not_differentiableAt_deriv_f14_zero :
    ¬ DifferentiableAt ℝ (deriv f14) (0 : ℝ) := by
  intro hdiff
  have hcont : ContinuousAt (deriv f14) (0 : ℝ) := hdiff.continuousAt
  let v : ℕ → ℝ := fun n => 1 / (((2 * n + 1 : ℕ) : ℝ) * Real.pi)
  have hnat : Tendsto (fun n : ℕ => ((2 * n + 1 : ℕ) : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ => 2 * (n : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
        tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ => 2 * (n : ℝ) + 1) atTop atTop :=
      h1.atTop_add tendsto_const_nhds
    have hfun : (fun n : ℕ => ((2 * n + 1 : ℕ) : ℝ)) =
        fun n : ℕ => 2 * (n : ℝ) + 1 := by
      funext n
      push_cast
      ring
    rwa [hfun]
  have hlin : Tendsto (fun n : ℕ => ((2 * n + 1 : ℕ) : ℝ) * Real.pi) atTop atTop :=
    hnat.atTop_mul_const Real.pi_pos
  have hv : Tendsto v atTop (𝓝 (0 : ℝ)) := by
    have h := tendsto_inv_atTop_zero.comp hlin
    simpa only [Function.comp_def, v, one_div] using h
  have hcomp : Tendsto (fun n : ℕ => deriv f14 (v n)) atTop (𝓝 (0 : ℝ)) := by
    have h := hcont.tendsto.comp hv
    rwa [deriv_f14_zero] at h
  have hconst : Tendsto (fun n : ℕ => deriv f14 (v n)) atTop (𝓝 (1 : ℝ)) := by
    have heq : (fun n : ℕ => deriv f14 (v n)) = fun _ => (1 : ℝ) := by
      funext n
      have hpos : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) * Real.pi := by
        have hnatpos : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by positivity
        exact mul_pos hnatpos Real.pi_pos
      have hvne : v n ≠ 0 := by
        unfold v
        exact one_div_ne_zero hpos.ne'
      have hinv : (1 : ℝ) / v n = ((2 * n + 1 : ℕ) : ℝ) * Real.pi := by
        unfold v
        field_simp [hpos.ne']
      rw [deriv_f14_of_ne hvne]
      unfold g14
      rw [hinv, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, neg_one_pow_odd n]
      ring
    rw [heq]
    exact tendsto_const_nhds
  have huniq : (0 : ℝ) = 1 := tendsto_nhds_unique hcomp hconst
  norm_num at huniq

theorem p1_4 : p1_4_stmt := by
  refine ⟨not_differentiableAt_deriv_f14_zero, ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (ε * Real.pi))
  have hdenpos : 0 < ε * Real.pi := mul_pos hε Real.pi_pos
  let no : ℕ := 2 * N + 1
  have hno_pos : 0 < no := by omega
  have hN_lt_no : N < no := by omega
  have hNlt_no : (N : ℝ) < (no : ℝ) := by exact_mod_cast hN_lt_no
  have hgt_o : 1 / (ε * Real.pi) < (no : ℝ) := lt_trans hN hNlt_no
  have hno_real_pos : (0 : ℝ) < (no : ℝ) := by exact_mod_cast hno_pos
  have hmul_o : 1 < (no : ℝ) * (ε * Real.pi) := by
    rwa [div_lt_iff₀ hdenpos] at hgt_o
  have hprod_o : 1 < ε * ((no : ℝ) * Real.pi) := by
    calc (1 : ℝ) < (no : ℝ) * (ε * Real.pi) := hmul_o
      _ = ε * ((no : ℝ) * Real.pi) := by ring
  have hxo_lt : 1 / ((no : ℝ) * Real.pi) < ε := by
    rw [div_lt_iff₀ (mul_pos hno_real_pos Real.pi_pos)]
    exact hprod_o
  have hxo_pos : 0 < 1 / ((no : ℝ) * Real.pi) :=
    div_pos one_pos (mul_pos hno_real_pos Real.pi_pos)
  let ne : ℕ := 2 * N + 2
  have hne_pos : 0 < ne := by omega
  have hN_lt_ne : N < ne := by omega
  have hNlt_ne : (N : ℝ) < (ne : ℝ) := by exact_mod_cast hN_lt_ne
  have hgt_e : 1 / (ε * Real.pi) < (ne : ℝ) := lt_trans hN hNlt_ne
  have hne_real_pos : (0 : ℝ) < (ne : ℝ) := by exact_mod_cast hne_pos
  have hmul_e : 1 < (ne : ℝ) * (ε * Real.pi) := by
    rwa [div_lt_iff₀ hdenpos] at hgt_e
  have hprod_e : 1 < ε * ((ne : ℝ) * Real.pi) := by
    calc (1 : ℝ) < (ne : ℝ) * (ε * Real.pi) := hmul_e
      _ = ε * ((ne : ℝ) * Real.pi) := by ring
  have hxe_lt : 1 / ((ne : ℝ) * Real.pi) < ε := by
    rw [div_lt_iff₀ (mul_pos hne_real_pos Real.pi_pos)]
    exact hprod_e
  have hxe_pos : 0 < 1 / ((ne : ℝ) * Real.pi) :=
    div_pos one_pos (mul_pos hne_real_pos Real.pi_pos)
  have hpos_o : 0 < deriv (deriv f14) (1 / ((no : ℝ) * Real.pi)) := by
    have hxne : (1 : ℝ) / ((no : ℝ) * Real.pi) ≠ 0 := hxo_pos.ne'
    rw [deriv_deriv_f14_of_ne hxne, g14'_inv_nat_mul_pi no hno_pos,
      show no = 2 * N + 1 from rfl, neg_one_pow_odd N]
    have hprod : 0 < (no : ℝ) * Real.pi := mul_pos hno_real_pos Real.pi_pos
    nlinarith [hprod]
  have hneg_e : deriv (deriv f14) (1 / ((ne : ℝ) * Real.pi)) < 0 := by
    have hxne : (1 : ℝ) / ((ne : ℝ) * Real.pi) ≠ 0 := hxe_pos.ne'
    rw [deriv_deriv_f14_of_ne hxne, g14'_inv_nat_mul_pi ne hne_pos,
      show ne = 2 * N + 2 from rfl, show (-1 : ℝ) ^ (2 * N + 2) = 1 from by
        rw [show 2 * N + 2 = 2 * (N + 1) by ring]; exact neg_one_pow_even (N + 1)]
    have hprod : 0 < (ne : ℝ) * Real.pi := mul_pos hne_real_pos Real.pi_pos
    nlinarith [hprod]
  have hnegside_e : 0 < deriv (deriv f14) (-(1 / ((ne : ℝ) * Real.pi))) := by
    have hxne : -(1 / ((ne : ℝ) * Real.pi)) ≠ 0 := by
      exact neg_ne_zero.mpr (one_div_ne_zero (mul_pos hne_real_pos Real.pi_pos).ne')
    rw [deriv_deriv_f14_of_ne hxne, g14'_neg_inv_nat_mul_pi ne hne_pos,
      show ne = 2 * N + 2 from rfl, show (-1 : ℝ) ^ (2 * N + 2) = 1 from by
        rw [show 2 * N + 2 = 2 * (N + 1) by ring]; exact neg_one_pow_even (N + 1)]
    have hprod : 0 < (ne : ℝ) * Real.pi := mul_pos hne_real_pos Real.pi_pos
    nlinarith [hprod]
  have hnegside_o : deriv (deriv f14) (-(1 / ((no : ℝ) * Real.pi))) < 0 := by
    have hxne : -(1 / ((no : ℝ) * Real.pi)) ≠ 0 := by
      exact neg_ne_zero.mpr (one_div_ne_zero (mul_pos hno_real_pos Real.pi_pos).ne')
    rw [deriv_deriv_f14_of_ne hxne, g14'_neg_inv_nat_mul_pi no hno_pos,
      show no = 2 * N + 1 from rfl, neg_one_pow_odd N]
    have hprod : 0 < (no : ℝ) * Real.pi := mul_pos hno_real_pos Real.pi_pos
    nlinarith [hprod]
  refine ⟨⟨1 / ((no : ℝ) * Real.pi), ⟨hxo_pos, hxo_lt⟩, hpos_o⟩, ?_⟩
  refine ⟨⟨1 / ((ne : ℝ) * Real.pi), ⟨hxe_pos, hxe_lt⟩, hneg_e⟩, ?_⟩
  refine ⟨⟨-(1 / ((ne : ℝ) * Real.pi)),
    ⟨by linarith [hxe_lt], by linarith [hxe_pos]⟩, hnegside_e⟩, ?_⟩
  exact ⟨-(1 / ((no : ℝ) * Real.pi)),
    ⟨by linarith [hxo_lt], by linarith [hxo_pos]⟩, hnegside_o⟩

end

end awesome_exams.ma117.midterm.y2024_fall.p1_4
