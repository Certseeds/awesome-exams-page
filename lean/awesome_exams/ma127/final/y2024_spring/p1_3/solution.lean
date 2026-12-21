module

public import awesome_exams.ma127.final.y2024_spring.p1_3.statement

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2024_spring.p1_3

public section

private lemma dirDeriv_eq_fderiv (f : ℝ × ℝ → ℝ) (p v : ℝ × ℝ)
    (hf : DifferentiableAt ℝ f p) :
    dirDeriv13 f p v = fderiv ℝ f p (v.1, v.2) := by
  unfold dirDeriv13
  have h1 : HasDerivAt (fun t : ℝ => p.1 + t * v.1) v.1 0 := by
    have h := (hasDerivAt_id' (0 : ℝ)).mul_const v.1
    simpa using h.const_add p.1
  have h2 : HasDerivAt (fun t : ℝ => p.2 + t * v.2) v.2 0 := by
    have h := (hasDerivAt_id' (0 : ℝ)).mul_const v.2
    simpa using h.const_add p.2
  have hcurve : HasDerivAt (fun t : ℝ => (p.1 + t * v.1, p.2 + t * v.2))
      (v.1, v.2) 0 := h1.prodMk h2
  have hF : HasFDerivAt f (fderiv ℝ f p) (p.1 + 0 * v.1, p.2 + 0 * v.2) := by
    simpa using hf.hasFDerivAt
  have hcomp := hF.comp_hasDerivAt 0 hcurve
  simpa [Function.comp_def] using hcomp.deriv

private lemma partialX_eq_dir (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialX13 f p = dirDeriv13 f p ((1 : ℝ), (0 : ℝ)) := by
  unfold partialX13 dirDeriv13
  have h := deriv_comp_const_add (fun x : ℝ => f (x, p.2)) p.1 0
  simpa using h.symm

private lemma partialY_eq_dir (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialY13 f p = dirDeriv13 f p ((0 : ℝ), (1 : ℝ)) := by
  unfold partialY13 dirDeriv13
  have h := deriv_comp_const_add (fun y : ℝ => f (p.1, y)) p.2 0
  simpa using h.symm

private lemma dirDeriv_eq_linear (f : ℝ × ℝ → ℝ) (p v : ℝ × ℝ)
    (hf : DifferentiableAt ℝ f p) :
    dirDeriv13 f p v = v.1 * partialX13 f p + v.2 * partialY13 f p := by
  rw [dirDeriv_eq_fderiv f p v hf]
  have hsplit : (v.1, v.2) = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hsplit, map_add, map_smul, map_smul]
  have hx : fderiv ℝ f p ((1 : ℝ), (0 : ℝ)) = partialX13 f p := by
    rw [← dirDeriv_eq_fderiv f p ((1 : ℝ), (0 : ℝ)) hf, partialX_eq_dir]
  have hy : fderiv ℝ f p ((0 : ℝ), (1 : ℝ)) = partialY13 f p := by
    rw [← dirDeriv_eq_fderiv f p ((0 : ℝ), (1 : ℝ)) hf, partialY_eq_dir]
  rw [hx, hy]
  simp

private noncomputable def affine13 (p : ℝ × ℝ) : ℝ := 2 * p.1 + p.2

private lemma affine13_diff : DifferentiableAt ℝ affine13 ((0 : ℝ), (0 : ℝ)) := by
  unfold affine13
  fun_prop

private lemma affine13_partialX : partialX13 affine13 ((0 : ℝ), (0 : ℝ)) = 2 := by
  unfold partialX13 affine13
  have hfun : (fun x : ℝ => 2 * x + (0 : ℝ)) = fun x : ℝ => 2 * x := by
    funext x; ring
  rw [hfun]
  have h := (hasDerivAt_id' (0 : ℝ)).const_mul (2 : ℝ)
  rw [mul_one] at h
  exact h.deriv

private lemma affine13_partialY : partialY13 affine13 ((0 : ℝ), (0 : ℝ)) = 1 := by
  unfold partialY13 affine13
  have hfun : (fun y : ℝ => 2 * (0 : ℝ) + y) = fun y : ℝ => y := by
    funext y; ring
  rw [hfun]
  have h := (hasDerivAt_id' (0 : ℝ)).deriv
  simpa only [one_mul] using h

private lemma affine13_dirDeriv (u : ℝ × ℝ) :
    dirDeriv13 affine13 ((0 : ℝ), (0 : ℝ)) u = 2 * u.1 + u.2 := by
  unfold dirDeriv13 affine13
  have hfun : (fun t : ℝ => 2 * (0 + t * u.1) + (0 + t * u.2)) =
      fun t : ℝ => (2 * u.1 + u.2) * t := by
    funext t; ring
  rw [hfun]
  have h := (hasDerivAt_id' (0 : ℝ)).const_mul (2 * u.1 + u.2)
  rw [mul_one] at h
  exact h.deriv

private lemma possible_of_sq_le (c : ℝ) (hc : c ^ 2 ≤ 5) :
    IsPossibleValue13 c := by
  let t : ℝ := Real.sqrt (5 - c ^ 2)
  let u : ℝ × ℝ := ((2 * c + t) / 5, (c - 2 * t) / 5)
  have ht0 : 0 ≤ 5 - c ^ 2 := by linarith
  have htsq : t ^ 2 = 5 - c ^ 2 := by
    dsimp [t]
    exact Real.sq_sqrt ht0
  have hunit : IsUnitDir13 u := by
    unfold IsUnitDir13
    dsimp [u]
    field_simp
    nlinarith [htsq]
  refine ⟨affine13, u, affine13_diff, affine13_partialX, affine13_partialY, hunit, ?_⟩
  rw [affine13_dirDeriv]
  dsimp [u]
  ring

theorem p1_3 : p1_3_stmt := by
  unfold p1_3_stmt
  have hbound : ∀ c : ℝ, IsPossibleValue13 c → c ^ 2 ≤ 5 := by
    intro c hc
    unfold IsPossibleValue13 at hc
    obtain ⟨f, u, hf, hx, hy, hu, hdir⟩ := hc
    have hlin := dirDeriv_eq_linear f ((0 : ℝ), (0 : ℝ)) u hf
    rw [hdir, hx, hy] at hlin
    unfold IsUnitDir13 at hu
    have hcval : c = 2 * u.1 + u.2 := by linarith
    rw [hcval]
    nlinarith [hu, sq_nonneg (u.1 - 2 * u.2)]
  have hs : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  refine ⟨possible_of_sq_le _ ?_, possible_of_sq_le _ ?_, possible_of_sq_le _ ?_, ?_⟩
  · linarith
  · linarith
  · have hge : (1 : ℝ) ≤ Real.sqrt 5 := by
      rw [Real.one_le_sqrt]
      norm_num
    nlinarith
  · intro hc
    have hsq := hbound (-Real.sqrt 5 - 1) hc
    have hnonneg : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    nlinarith

end

end awesome_exams.ma127.final.y2024_spring.p1_3
