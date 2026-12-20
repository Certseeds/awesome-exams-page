module

public import awesome_exams.ma117.final.y2022_fall.p3.statement
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.EuclideanDomain.Field
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2022_fall.p3

open Filter
open scoped Topology

public section

private lemma hasDerivAt_sq (x : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
  simpa using hasDerivAt_pow 2 x

private lemma hasDerivAt_sol3 (C x : ℝ) (hx : 0 < x) :
    HasDerivAt (sol3 C) (x / 2 - 2 * C / x ^ 3) x := by
  unfold sol3
  have hxneq : x ≠ 0 := hx.ne'
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hxneq
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 4) (x / 2) x := by
    have h := (hasDerivAt_sq x).div_const 4
    convert h using 1
    ring
  have h2 : HasDerivAt (fun _ : ℝ => (1 : ℝ) / 2) 0 x := hasDerivAt_const x _
  have h3 : HasDerivAt (fun t : ℝ => C / t ^ 2) (-2 * C / x ^ 3) x := by
    have h := (hasDerivAt_const x C).div (hasDerivAt_sq x) hx2
    convert h using 1
    field_simp [hxneq]
    ring
  have hsum := (h1.add h2).add h3
  convert hsum using 1
  ring

private lemma hasDerivAt_h (y : ℝ → ℝ) {x : ℝ}
    (hy : DifferentiableAt ℝ y x)
    (heq : x * deriv y x + 2 * y x = x ^ 2 + 1) :
    HasDerivAt (fun t : ℝ => t ^ 2 * y t - t ^ 4 / 4 - t ^ 2 / 2) 0 x := by
  have hyh : HasDerivAt y (deriv y x) x := hy.hasDerivAt
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 * y t)
      (2 * x * y x + x ^ 2 * deriv y x) x :=
    (hasDerivAt_sq x).mul hyh
  have h2 : HasDerivAt (fun t : ℝ => t ^ 4 / 4) (x ^ 3) x := by
    have h := (hasDerivAt_pow 4 x).div_const 4
    convert h using 1
    norm_num
  have h3 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
    have h := (hasDerivAt_sq x).div_const 2
    convert h using 1
    ring
  have hH := (h1.sub h2).sub h3
  convert hH using 1
  have hmul : x * (x * deriv y x + 2 * y x) = x * (x ^ 2 + 1) := by rw [heq]
  ring_nf at hmul ⊢
  linarith [hmul]

theorem p3 : p3_stmt := by
  unfold p3_stmt
  intro y
  constructor
  · intro hy
    let h : ℝ → ℝ := fun t => t ^ 2 * y t - t ^ 4 / 4 - t ^ 2 / 2
    have hdiff : DifferentiableOn ℝ h (Set.Ioi (0 : ℝ)) := by
      intro x hx
      have hx0 : 0 < x := hx
      dsimp only [h]
      have hyx : DifferentiableAt ℝ y x := (hy x hx0).1
      have h1 : DifferentiableAt ℝ (fun t : ℝ => t ^ 2 * y t) x :=
        (differentiableAt_pow 2).mul hyx
      have h2 : DifferentiableAt ℝ (fun t : ℝ => t ^ 4 / 4) x := by fun_prop
      have h3 : DifferentiableAt ℝ (fun t : ℝ => t ^ 2 / 2) x := by fun_prop
      exact ((h1.sub h2).sub h3).differentiableWithinAt
    have hderiv0 : Set.EqOn (deriv h) 0 (Set.Ioi (0 : ℝ)) := by
      intro x hx
      have hx0 : 0 < x := hx
      have hyx : DifferentiableAt ℝ y x := (hy x hx0).1
      have heq : x * deriv y x + 2 * y x = x ^ 2 + 1 := (hy x hx0).2
      exact (hasDerivAt_h y hyx heq).deriv
    have hconst : ∀ a ∈ Set.Ioi (0 : ℝ), ∀ b ∈ Set.Ioi (0 : ℝ), h a = h b := by
      intro a ha b hb
      exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi hdiff hderiv0 ha hb
    refine ⟨h 1, ?_⟩
    intro x hx0
    have hxmem : x ∈ Set.Ioi (0 : ℝ) := hx0
    have h1mem : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
    have hh : h x = h 1 := hconst x hxmem 1 h1mem
    have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0.ne'
    have hmul : x ^ 2 * y x = x ^ 4 / 4 + x ^ 2 / 2 + h 1 := by
      change x ^ 2 * y x - x ^ 4 / 4 - x ^ 2 / 2 = h 1 at hh
      linarith [hh]
    unfold sol3
    field_simp [hx2]
    have hmul' : y x * x ^ 2 = x ^ 4 / 4 + x ^ 2 / 2 + h 1 := by
      rw [mul_comm]; exact hmul
    rw [hmul']
    ring
  · rintro ⟨C, hC⟩
    intro x hx0
    have hlocal : y =ᶠ[𝓝 x] sol3 C := by
      filter_upwards [Ioi_mem_nhds hx0] with t ht
      exact hC t ht
    have hder := hasDerivAt_sol3 C x hx0
    have hder' : HasDerivAt y (x / 2 - 2 * C / x ^ 3) x :=
      hder.congr_of_eventuallyEq hlocal
    refine ⟨hder'.differentiableAt, ?_⟩
    rw [hder'.deriv, hC x hx0]
    have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0.ne'
    unfold sol3
    field_simp [hx2]
    ring

end

end awesome_exams.ma117.final.y2022_fall.p3
