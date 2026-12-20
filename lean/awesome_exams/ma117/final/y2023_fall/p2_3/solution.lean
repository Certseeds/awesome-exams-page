module

public import awesome_exams.ma117.final.y2023_fall.p2_3.statement
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2023_fall.p2_3

public section

theorem p2_3 : p2_3_stmt := by
  intro a ha ha1 m
  have hloga_ne : Real.log a ≠ 0 := by
    intro h
    apply ha1
    have h1 : Real.exp (Real.log a) = Real.exp 0 := by rw [h]
    simpa [Real.exp_log ha] using h1
  have hderiv_curve : ∀ x : ℝ, HasDerivAt (curve2_3 a) (curve2_3 a x * Real.log a) x := by
    intro x
    have h := (Real.hasStrictDerivAt_const_rpow ha x).hasDerivAt
    convert h using 1
    · funext y
      exact Real.rpow_eq_pow a y
    · simp [curve2_3, Real.rpow_eq_pow]
  have hrpow_x0 : curve2_3 a (1 / Real.log a) = Real.exp 1 := by
    have hpow : a ^ (1 / Real.log a) = Real.exp 1 := by
      rw [Real.rpow_def_of_pos ha]
      congr 1
      field_simp
    calc curve2_3 a (1 / Real.log a) = Real.rpow a (1 / Real.log a) := rfl
      _ = a ^ (1 / Real.log a) := Real.rpow_eq_pow a (1 / Real.log a)
      _ = Real.exp 1 := hpow
  constructor
  · intro hm
    obtain ⟨x₀, hder, hval⟩ := hm
    have hm_eq : m = curve2_3 a x₀ * Real.log a := hder.unique (hderiv_curve x₀)
    have hcpos : 0 < curve2_3 a x₀ := Real.rpow_pos_of_pos ha x₀
    have hmul : Real.log a * x₀ = 1 := by
      have h : curve2_3 a x₀ = (curve2_3 a x₀ * Real.log a) * x₀ := by
        rw [hm_eq] at hval
        exact hval
      field_simp [hcpos.ne'] at h
      linarith
    have hx0 : x₀ = 1 / Real.log a := by
      rw [eq_div_iff hloga_ne]
      simpa [mul_comm] using hmul
    have hrpow : curve2_3 a x₀ = Real.exp 1 := by
      rw [hx0]
      exact hrpow_x0
    rw [hm_eq, hrpow]
  · intro hm
    refine ⟨1 / Real.log a, ?_, ?_⟩
    · have hder := hderiv_curve (1 / Real.log a)
      rw [hrpow_x0] at hder
      have hval : Real.exp 1 * Real.log a = m := hm.symm
      rw [hval] at hder
      exact hder
    · rw [hrpow_x0, hm]
      field_simp

end

end awesome_exams.ma117.final.y2023_fall.p2_3
