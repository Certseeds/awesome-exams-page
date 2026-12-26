module

public import awesome_exams.ma117.midterm.y2022_fall.p8.statement
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2022_fall.p8

open Filter Topology MeasureTheory

public section

theorem p8 : p8_stmt := by
  unfold p8_stmt
  intro y y' hy1 hderiv heq
  let L : ℝ → ℝ := fun x =>
    2 * (y x) ^ 3 - (y x) ^ 2 + 3 * x * (y x) - 2 * x ^ 2 - 2
  have hLeq : L =ᶠ[𝓝 (1 : ℝ)] fun _ : ℝ => (0 : ℝ) := by
    have hmem : Set.Ioo (0 : ℝ) 2 ∈ 𝓝 (1 : ℝ) :=
      Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [hmem] with x hx
    exact heq x hx
  have hpow3 : HasDerivAt (fun x : ℝ => (y x) ^ 3) (3 * (y 1) ^ 2 * y') 1 := by
    have h := hderiv.pow 3
    have hfun : (y ^ 3 : ℝ → ℝ) = fun x : ℝ => (y x) ^ 3 := by
      funext x
      rw [Pi.pow_apply]
    rw [hfun] at h
    exact h
  have hsq : HasDerivAt (fun x : ℝ => (y x) ^ 2) (2 * (y 1) * y') 1 := by
    have h := hderiv.pow 2
    have hfun : (y ^ 2 : ℝ → ℝ) = fun x : ℝ => (y x) ^ 2 := by
      funext x
      rw [Pi.pow_apply]
    rw [hfun] at h
    simpa using h
  have h1 : HasDerivAt (fun x : ℝ => 2 * (y x) ^ 3) (2 * (3 * (y 1) ^ 2 * y')) 1 :=
    hpow3.const_mul 2
  have h2 : HasDerivAt (fun x : ℝ => -((y x) ^ 2)) (-(2 * (y 1) * y')) 1 := by
    have h := hsq.const_mul (-1 : ℝ)
    convert h using 1
    · ext x
      ring
    · ring
  have hx3 : HasDerivAt (fun x : ℝ => 3 * x) 3 1 := by
    have h := (hasDerivAt_id' (1 : ℝ)).const_mul 3
    simpa using h
  have h3 : HasDerivAt (fun x : ℝ => 3 * x * (y x)) (3 * (y 1) + 3 * 1 * y') 1 := by
    have h := hx3.mul hderiv
    have hfun : ((fun x : ℝ => 3 * x) * y) = fun x : ℝ => 3 * x * (y x) := by
      funext x
      rw [Pi.mul_apply]
    rw [hfun] at h
    exact h
  have hpow2x : HasDerivAt (fun x : ℝ => x ^ 2) (2 * (1 : ℝ)) 1 := by
    simpa using hasDerivAt_pow 2 (1 : ℝ)
  have h4 : HasDerivAt (fun x : ℝ => -(2 * x ^ 2) - 2) (-4) 1 := by
    have h := (hpow2x.const_mul (-2 : ℝ)).add_const (-2)
    convert h using 1
    · ext x
      ring
    · norm_num
  have hsum : HasDerivAt (fun x : ℝ => (2 * (y x) ^ 3) + (-((y x) ^ 2)) +
      (3 * x * (y x)) + (-(2 * x ^ 2) - 2))
      ((2 * (3 * (y 1) ^ 2 * y')) + (-(2 * (y 1) * y')) +
        (3 * (y 1) + 3 * 1 * y') + (-4)) 1 :=
    ((h1.add h2).add h3).add h4
  have hLderiv : HasDerivAt L (7 * y' - 1) 1 := by
    convert hsum using 1
    · funext x
      unfold L
      ring
    · rw [hy1]
      ring
  have hL0 : HasDerivAt L (0 : ℝ) 1 :=
    (hasDerivAt_const (1 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hLeq
  have hzero : 7 * y' - 1 = 0 := hLderiv.unique hL0
  linarith

end

end awesome_exams.ma117.midterm.y2022_fall.p8
