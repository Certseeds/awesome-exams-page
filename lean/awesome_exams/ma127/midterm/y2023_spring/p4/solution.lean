module

public import awesome_exams.ma127.midterm.y2023_spring.p4.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2023_spring.p4

open Filter
open scoped Topology

@[expose] public section

private lemma tendsto_path0 :
    Tendsto (fun t : ℝ => (t, (0 : ℝ))) (𝓝[≠] (0 : ℝ)) (𝓝[≠] ((0 : ℝ), (0 : ℝ))) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have hcont : Continuous (fun t : ℝ => (t, (0 : ℝ))) := by fun_prop
    exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  · refine eventually_nhdsWithin_of_forall (fun t ht => ?_)
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht ⊢
    rintro h
    exact ht (congrArg Prod.fst h)

private lemma tendsto_path1 :
    Tendsto (fun t : ℝ => (t, t)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] ((0 : ℝ), (0 : ℝ))) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have hcont : Continuous (fun t : ℝ => (t, t)) := by fun_prop
    exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  · refine eventually_nhdsWithin_of_forall (fun t ht => ?_)
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht ⊢
    rintro h
    exact ht (congrArg Prod.fst h)

theorem p4_1 : p4_1_stmt := by
  unfold p4_1_stmt
  intro h
  rcases h with ⟨L, hL⟩
  let f : ℝ × ℝ → ℝ := fun p => p.2 ^ 2 * Real.sin p.1 ^ 2 / (p.1 ^ 4 + p.2 ^ 4)
  have hL' : Tendsto f (𝓝[≠] ((0 : ℝ), (0 : ℝ))) (𝓝 L) := hL
  have hcomp0 : Tendsto (fun t : ℝ => f (t, 0)) (𝓝[≠] (0 : ℝ)) (𝓝 L) :=
    hL'.comp tendsto_path0
  have hzero_fun : (fun t : ℝ => f (t, 0)) = fun _ : ℝ => (0 : ℝ) := by
    funext t
    dsimp [f]
    simp
  have hzero : Tendsto (fun t : ℝ => f (t, 0)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    rw [hzero_fun]
    exact tendsto_const_nhds
  have hL0 : L = 0 := tendsto_nhds_unique hcomp0 hzero
  have hcomp1 : Tendsto (fun t : ℝ => f (t, t)) (𝓝[≠] (0 : ℝ)) (𝓝 L) :=
    hL'.comp tendsto_path1
  have hseq : Tendsto (fun t : ℝ => (Real.sin t / t) * (Real.sin t / t) / 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 ((1 : ℝ) / 2)) := by
    have h1 : Tendsto (fun t : ℝ => Real.sin t / t) (𝓝[≠] (0 : ℝ)) (𝓝 1) :=
      Real.tendsto_sin_div_nhdsNE_zero
    have h2 := (h1.mul h1).div_const 2
    simpa using h2
  have hfun1 : (fun t : ℝ => f (t, t)) =ᶠ[𝓝[≠] (0 : ℝ)]
      fun t : ℝ => (Real.sin t / t) * (Real.sin t / t) / 2 := by
    filter_upwards [self_mem_nhdsWithin (s := {(0 : ℝ)}ᶜ)] with t ht
    have ht' : t ≠ 0 := ht
    dsimp [f]
    field_simp [ht']
    ring
  have hhalf : Tendsto (fun t : ℝ => f (t, t)) (𝓝[≠] (0 : ℝ)) (𝓝 ((1 : ℝ) / 2)) :=
    hseq.congr' hfun1.symm
  have hLhalf : L = 1 / 2 := tendsto_nhds_unique hcomp1 hhalf
  linarith

theorem p4_2 : p4_2_stmt := by
  unfold p4_2_stmt
  have hbound : ∀ p : ℝ × ℝ,
      |2 * p.1 * p.2 / Real.sqrt (p.1 ^ 2 + 2 * p.2 ^ 2)| ≤ 2 * |p.2| := by
    intro p
    by_cases hz : p.1 ^ 2 + 2 * p.2 ^ 2 = 0
    · have hx : p.1 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      have hy : p.2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      simp [hx, hy]
    · have hnonneg : 0 ≤ p.1 ^ 2 + 2 * p.2 ^ 2 := by positivity
      have hpos : 0 < p.1 ^ 2 + 2 * p.2 ^ 2 := lt_of_le_of_ne hnonneg (Ne.symm hz)
      have hden : 0 < Real.sqrt (p.1 ^ 2 + 2 * p.2 ^ 2) := Real.sqrt_pos.mpr hpos
      have hxle : |p.1| ≤ Real.sqrt (p.1 ^ 2 + 2 * p.2 ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs p.1]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg p.2])
      have h2 : |(2 : ℝ) * p.1 * p.2| = 2 * |p.1| * |p.2| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      rw [abs_div, abs_of_pos hden, h2, div_le_iff₀ hden]
      have hmul := mul_le_mul_of_nonneg_left hxle (by positivity : (0 : ℝ) ≤ 2 * |p.2|)
      nlinarith [hmul]
  have hzero : Tendsto (fun p : ℝ × ℝ => 2 * |p.2|)
      (𝓝[≠] ((0 : ℝ), (0 : ℝ))) (𝓝 0) := by
    have hcont : Continuous (fun p : ℝ × ℝ => 2 * |p.2|) := by fun_prop
    have h := (hcont.tendsto ((0 : ℝ), (0 : ℝ))).mono_left
      (nhdsWithin_le_nhds (s := {((0 : ℝ), (0 : ℝ))}ᶜ))
    simpa using h
  have habs : Tendsto
      (fun p : ℝ × ℝ => |2 * p.1 * p.2 / Real.sqrt (p.1 ^ 2 + 2 * p.2 ^ 2)|)
      (𝓝[≠] ((0 : ℝ), (0 : ℝ))) (𝓝 0) :=
    squeeze_zero (fun p => abs_nonneg _) hbound hzero
  exact (tendsto_zero_iff_abs_tendsto_zero
    (fun p : ℝ × ℝ => 2 * p.1 * p.2 / Real.sqrt (p.1 ^ 2 + 2 * p.2 ^ 2))).mpr habs

end

end awesome_exams.ma127.midterm.y2023_spring.p4
