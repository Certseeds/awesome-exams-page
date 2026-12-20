module

public import awesome_exams.ma117.final.y2019_fall.p1_5.statement
import Mathlib.Tactic.Lemma
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2019_fall.p1_5

open Filter
open scoped Topology

public section

private noncomputable abbrev g15 (x : ℝ) : ℝ := x

private noncomputable abbrev f15 (x : ℝ) : ℝ :=
  if x = 0 then 0 else x ^ 2 * Real.sin x⁻¹

private noncomputable abbrev phi15 (x : ℝ) : ℝ :=
  2 * x * Real.sin x⁻¹ - Real.cos x⁻¹

private lemma tendsto_self_sin_inv :
    Tendsto (fun t : ℝ => t * Real.sin t⁻¹) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have hupper : Tendsto (fun t : ℝ => |t|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => |t|) := continuous_abs
    have hc0 := hc.continuousAt (x := (0 : ℝ))
    simpa using hc0.tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ) (a := (0 : ℝ)))
  have hbound : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), |t * Real.sin t⁻¹| ≤ |t| := by
    filter_upwards with t
    rw [abs_mul]
    have hsin : |Real.sin t⁻¹| ≤ 1 := Real.abs_sin_le_one _
    calc |t| * |Real.sin t⁻¹| ≤ |t| * 1 := by gcongr
      _ = |t| := by ring
  exact squeeze_zero' (Eventually.of_forall fun t => abs_nonneg _) hbound hupper

private lemma hasDerivAt_f15_ne (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt f15 (2 * x * Real.sin x⁻¹ - Real.cos x⁻¹) x := by
  have hpow : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    have h := hasDerivAt_pow 2 x
    convert h using 1
    ring
  have hinv : HasDerivAt (fun y : ℝ => y⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx
  have hsin : HasDerivAt (fun y : ℝ => Real.sin y⁻¹)
      (Real.cos x⁻¹ * (-(x ^ 2)⁻¹)) x :=
    (Real.hasDerivAt_sin x⁻¹).comp x hinv
  have hprod := hpow.mul hsin
  have hdeq : 2 * x * Real.sin x⁻¹ + x ^ 2 * (Real.cos x⁻¹ * (-(x ^ 2)⁻¹)) =
      2 * x * Real.sin x⁻¹ - Real.cos x⁻¹ := by
    have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
    field_simp [hx2]
    ring
  have hprod' := hprod.congr_deriv hdeq
  have hfuneq : f15 = fun y : ℝ => y ^ 2 * Real.sin y⁻¹ := by
    funext y
    by_cases hy : y = 0
    · simp [f15, hy]
    · simp [f15, hy]
  have hloc : f15 =ᶠ[𝓝 x] fun y : ℝ => y ^ 2 * Real.sin y⁻¹ := by
    filter_upwards with y
    exact congrFun hfuneq y
  exact hprod'.congr_of_eventuallyEq hloc

private lemma hasDerivAt_f15_zero : HasDerivAt f15 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hcongr : (fun t : ℝ => t⁻¹ • (f15 (0 + t) - f15 0)) =ᶠ[𝓝[≠] (0 : ℝ)]
      fun t : ℝ => t * Real.sin t⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    have hf0 : f15 0 = 0 := by simp [f15]
    have hft : f15 t = t ^ 2 * Real.sin t⁻¹ := by simp [f15, ht0]
    rw [zero_add, hft, hf0, smul_eq_mul, sub_zero]
    field_simp [ht0]
  exact tendsto_self_sin_inv.congr' hcongr.symm

private lemma deriv_g15_eq_one (x : ℝ) : deriv g15 x = 1 := by
  have h : HasDerivAt (fun y : ℝ => y) (1 : ℝ) x := hasDerivAt_id x
  have hg : g15 = fun y : ℝ => y := rfl
  rw [hg]
  exact h.deriv

private lemma not_tendsto_phi15 :
    ¬ ∃ L : ℝ, Tendsto phi15 (𝓝[≠] (0 : ℝ)) (𝓝 L) := by
  intro hL
  rcases hL with ⟨L, hLtend⟩
  let du : ℕ → ℝ := fun n => 2 * ((n : ℝ) + 1) * Real.pi
  let dv : ℕ → ℝ := fun n => 2 * ((n : ℝ) + 1) * Real.pi + Real.pi
  let u : ℕ → ℝ := fun n => (du n)⁻¹
  let v : ℕ → ℝ := fun n => (dv n)⁻¹
  have hbase : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  have hdu : Tendsto du atTop atTop := by
    have h := hbase.const_mul_atTop (by positivity : (0 : ℝ) < 2 * Real.pi)
    simpa [du, mul_assoc, mul_comm, mul_left_comm] using h
  have hdv : Tendsto dv atTop atTop := by
    have h := tendsto_atTop_add_const_right atTop Real.pi hdu
    simpa [dv] using h
  have hdu_pos : ∀ n : ℕ, 0 < du n := by
    intro n
    dsimp [du]
    positivity
  have hdv_pos : ∀ n : ℕ, 0 < dv n := by
    intro n
    dsimp [dv, du]
    positivity
  have hu_tend : Tendsto u atTop (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hinv : Tendsto (fun n : ℕ => (du n)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hdu
      simpa [u] using hinv
    · filter_upwards with n
      simpa [u] using inv_ne_zero (ne_of_gt (hdu_pos n))
  have hv_tend : Tendsto v atTop (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hinv : Tendsto (fun n : ℕ => (dv n)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hdv
      simpa [v] using hinv
    · filter_upwards with n
      simpa [v] using inv_ne_zero (ne_of_gt (hdv_pos n))
  have hcos_u : ∀ n : ℕ, Real.cos (du n) = 1 := by
    intro n
    have h : du n = ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      dsimp [du]
      push_cast
      ring
    rw [h, Real.cos_nat_mul_two_pi]
  have hsin_u : ∀ n : ℕ, Real.sin (du n) = 0 := by
    intro n
    have h : du n = ((2 * (n + 1) : ℕ) : ℝ) * Real.pi := by
      dsimp [du]
      push_cast
      ring
    rw [h, Real.sin_nat_mul_pi]
  have hcos_v : ∀ n : ℕ, Real.cos (dv n) = -1 := by
    intro n
    have h : dv n = ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) + Real.pi := by
      dsimp [dv, du]
      push_cast
      ring
    rw [h, Real.cos_nat_mul_two_pi_add_pi]
  have hsin_v : ∀ n : ℕ, Real.sin (dv n) = 0 := by
    intro n
    have h : dv n = ((2 * (n + 1) + 1 : ℕ) : ℝ) * Real.pi := by
      dsimp [dv, du]
      push_cast
      ring
    rw [h, Real.sin_nat_mul_pi]
  have hphi_u : ∀ n : ℕ, phi15 (u n) = -1 := by
    intro n
    dsimp [phi15, u]
    rw [inv_inv, hcos_u n, hsin_u n]
    ring
  have hphi_v : ∀ n : ℕ, phi15 (v n) = 1 := by
    intro n
    dsimp [phi15, v]
    rw [inv_inv, hcos_v n, hsin_v n]
    ring
  have hu_lim : Tendsto (fun n : ℕ => phi15 (u n)) atTop (𝓝 L) :=
    hLtend.comp hu_tend
  have hv_lim : Tendsto (fun n : ℕ => phi15 (v n)) atTop (𝓝 L) :=
    hLtend.comp hv_tend
  have hconst_u : Tendsto (fun n : ℕ => phi15 (u n)) atTop (𝓝 (-1 : ℝ)) := by
    have hfun : (fun n : ℕ => phi15 (u n)) = fun _ : ℕ => (-1 : ℝ) := by
      funext n
      exact hphi_u n
    rw [hfun]
    exact tendsto_const_nhds
  have hconst_v : Tendsto (fun n : ℕ => phi15 (v n)) atTop (𝓝 (1 : ℝ)) := by
    have hfun : (fun n : ℕ => phi15 (v n)) = fun _ : ℕ => (1 : ℝ) := by
      funext n
      exact hphi_v n
    rw [hfun]
    exact tendsto_const_nhds
  have hL1 : L = -1 := tendsto_nhds_unique hu_lim hconst_u
  have hL2 : L = 1 := tendsto_nhds_unique hv_lim hconst_v
  linarith

theorem p1_5 : p1_5_stmt := by
  intro H
  have hf_diff : DifferentiableOn ℝ f15 Set.univ := by
    intro x _
    by_cases hx : x = 0
    · subst x
      exact hasDerivAt_f15_zero.differentiableAt.differentiableWithinAt
    · exact (hasDerivAt_f15_ne x hx).differentiableAt.differentiableWithinAt
  have hg_diff : DifferentiableOn ℝ g15 Set.univ := by
    intro x _
    exact (hasDerivAt_id x).differentiableAt.differentiableWithinAt
  have hno_deriv : ¬ ∃ L : ℝ,
      Tendsto (fun x : ℝ => deriv f15 x / deriv g15 x) (𝓝[≠] (0 : ℝ)) (𝓝 L) := by
    intro hL
    apply not_tendsto_phi15
    rcases hL with ⟨L, hLtend⟩
    refine ⟨L, ?_⟩
    have heq : (fun x : ℝ => deriv f15 x / deriv g15 x) =ᶠ[𝓝[≠] (0 : ℝ)] phi15 := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx0 : x ≠ 0 := hx
      rw [(hasDerivAt_f15_ne x hx0).deriv, deriv_g15_eq_one x]
      dsimp [phi15]
      ring
    exact hLtend.congr' heq
  have hexists : ∃ L : ℝ, Tendsto (fun x : ℝ => f15 x / g15 x) (𝓝[≠] (0 : ℝ)) (𝓝 L) := by
    refine ⟨0, ?_⟩
    have heq : (fun x : ℝ => f15 x / g15 x) =ᶠ[𝓝[≠] (0 : ℝ)]
        fun x : ℝ => x * Real.sin x⁻¹ := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx0 : x ≠ 0 := hx
      simp [f15, g15, hx0]
      field_simp [hx0]
    exact tendsto_self_sin_inv.congr' heq.symm
  have hg'_ne : ∀ x ∈ (Set.univ : Set ℝ), x ≠ 0 → deriv g15 x ≠ 0 := by
    intro x _ hx
    rw [deriv_g15_eq_one x]
    norm_num
  have hno := H Set.univ 0 f15 g15 isOpen_univ convex_univ (Set.mem_univ 0)
    (by simp [f15]) (by simp [g15]) hf_diff hg_diff hg'_ne hno_deriv
  exact hno hexists

end

end awesome_exams.ma117.final.y2019_fall.p1_5
