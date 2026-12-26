module

public import awesome_exams.ma103.final.y2021_fall.p1_b.statement
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2021_fall.p1_b

public section

private lemma p1_b_of_exists_root {K : Type*} [Field K]
    (hroot : ∀ p : Polynomial K, p.natDegree = 5 → ∃ μ : K, p.IsRoot μ) :
    p1_b_over K := by
  intro V _ _ _ hdim T
  have hdeg : T.dualMap.charpoly.natDegree = 5 := by
    rw [LinearMap.charpoly_natDegree, Subspace.dual_finrank_eq, hdim]
  obtain ⟨μ, hμroot⟩ := hroot T.dualMap.charpoly hdeg
  have hμ : Module.End.HasEigenvalue T.dualMap μ :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly T.dualMap μ).mpr hμroot
  have hμne : Module.End.eigenspace T.dualMap μ ≠ ⊥ := Module.End.hasEigenvalue_iff.mp hμ
  obtain ⟨φ, hφmem, hφne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμne
  have hφeq : T.dualMap φ = μ • φ := Module.End.mem_eigenspace_iff.mp hφmem
  refine ⟨LinearMap.ker φ, ?_, ?_⟩
  · have hk := Module.Dual.finrank_ker_add_one_of_ne_zero (f := φ) hφne
    omega
  · intro x hx
    rw [LinearMap.mem_ker]
    have hx' : φ x = 0 := hx
    have h := congrArg (fun f : Module.Dual K V => f x) hφeq
    simpa [hx'] using h

theorem p1_b_real : p1_b_over ℝ :=
  p1_b_of_exists_root fun p hp =>
    IsRealClosed.exists_isRoot_of_odd_natDegree (by rw [hp]; exact ⟨2, rfl⟩)

theorem p1_b_complex : p1_b_over ℂ :=
  p1_b_of_exists_root fun p hp => by
    have hp0 : p ≠ 0 := by intro h; simp [h] at hp
    have hdeg : p.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hp0, hp]
      decide
    exact IsAlgClosed.exists_root p hdeg

theorem p1_b : p1_b_stmt := ⟨p1_b_real, p1_b_complex⟩

end

end awesome_exams.ma103.final.y2021_fall.p1_b
