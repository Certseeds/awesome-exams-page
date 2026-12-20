module

public import awesome_exams.ma103.final.y2022_fall.p2_3.statement
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.TotallySplit

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2022_fall.p2_3

open scoped Matrix

public section

theorem p2_3 : p2_3_stmt := by
  intro A a b hchar
  unfold HasEigenvaluesMinusOneZeroOne at hchar
  have hCH : A ^ 3 - A = 0 := by
    have h := Matrix.aeval_self_charpoly A
    rw [hchar] at h
    simpa using h
  have hroot1 : Polynomial.IsRoot (Polynomial.X ^ 3 - Polynomial.X) (1 : ℝ) := by
    norm_num [Polynomial.IsRoot]
  have hrootm : Polynomial.IsRoot (Polynomial.X ^ 3 - Polynomial.X) (-1 : ℝ) := by
    norm_num [Polynomial.IsRoot]
  have heig1 : Module.End.HasEigenvalue A.toLin' (1 : ℝ) := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin', hchar]
    exact hroot1
  have heigm : Module.End.HasEigenvalue A.toLin' (-1 : ℝ) := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin', hchar]
    exact hrootm
  obtain ⟨v1, hv1⟩ := heig1.exists_hasEigenvector
  obtain ⟨vm, hvm⟩ := heigm.exists_hasEigenvector
  have hA1 : A *ᵥ v1 = v1 := by
    have h := hv1.apply_eq_smul
    rw [Matrix.toLin'_apply] at h
    simpa using h
  have hAm : A *ᵥ vm = (-1 : ℝ) • vm := by
    have h := hvm.apply_eq_smul
    rw [Matrix.toLin'_apply] at h
    exact h
  constructor
  · intro hQ
    have hv1ne : v1 ≠ 0 := hv1.2
    have hvmne : vm ≠ 0 := hvm.2
    -- eigenvalue 1 gives (1 - b) * (1 + a) = 0
    have hplus1 : (A + a • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ v1 = (1 + a) • v1 := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hA1]
      rw [add_smul, one_smul]
    have hsub1 : (A - b • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ v1 = (1 - b) • v1 := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hA1]
      rw [sub_smul, one_smul]
    have hQv1 : ((A + a • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * A *
        (A - b • (1 : Matrix (Fin 3) (Fin 3) ℝ))) *ᵥ v1 = 0 := by
      rw [hQ, Matrix.zero_mulVec]
    have hc1v : ((1 - b) * (1 + a)) • v1 = 0 := by
      have hcalc : ((A + a • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * A *
          (A - b • (1 : Matrix (Fin 3) (Fin 3) ℝ))) *ᵥ v1 =
          ((1 - b) * (1 + a)) • v1 := by
        calc ((A + a • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * A *
              (A - b • (1 : Matrix (Fin 3) (Fin 3) ℝ))) *ᵥ v1
            = ((A + a • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * A) *ᵥ
                ((A - b • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ v1) := by
                rw [← Matrix.mulVec_mulVec]
          _ = (A + a • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ
                (A *ᵥ ((A - b • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ v1)) := by
                rw [← Matrix.mulVec_mulVec]
          _ = (A + a • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ
                (A *ᵥ ((1 - b) • v1)) := by rw [hsub1]
          _ = (A + a • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ
                ((1 - b) • (A *ᵥ v1)) := by rw [Matrix.mulVec_smul]
          _ = (A + a • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ ((1 - b) • v1) := by
                rw [hA1]
          _ = (1 - b) • ((A + a • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ v1) := by
                rw [Matrix.mulVec_smul]
          _ = (1 - b) • ((1 + a) • v1) := by rw [hplus1]
          _ = ((1 - b) * (1 + a)) • v1 := by rw [smul_smul]
      rw [← hcalc]
      exact hQv1
    have hc1 : (1 - b) * (1 + a) = 0 := by
      rcases smul_eq_zero.mp hc1v with hc | hv
      · exact hc
      · exact absurd hv hv1ne
    -- eigenvalue -1 gives ((-1 - b) * (-1)) * (-1 + a) = 0
    have hplusm : (A + a • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ vm =
        ((-1 : ℝ) + a) • vm := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAm]
      rw [add_smul]
    have hsubm : (A - b • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ vm =
        ((-1 : ℝ) - b) • vm := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAm]
      rw [sub_smul]
    have hQvm : ((A + a • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * A *
        (A - b • (1 : Matrix (Fin 3) (Fin 3) ℝ))) *ᵥ vm = 0 := by
      rw [hQ, Matrix.zero_mulVec]
    have hcmv : (((-1 : ℝ) - b) * (-1 : ℝ) * ((-1 : ℝ) + a)) • vm = 0 := by
      have hcalc : ((A + a • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * A *
          (A - b • (1 : Matrix (Fin 3) (Fin 3) ℝ))) *ᵥ vm =
          (((-1 : ℝ) - b) * (-1 : ℝ) * ((-1 : ℝ) + a)) • vm := by
        calc ((A + a • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * A *
              (A - b • (1 : Matrix (Fin 3) (Fin 3) ℝ))) *ᵥ vm
            = ((A + a • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * A) *ᵥ
                ((A - b • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ vm) := by
                rw [← Matrix.mulVec_mulVec]
          _ = (A + a • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ
                (A *ᵥ ((A - b • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ vm)) := by
                rw [← Matrix.mulVec_mulVec]
          _ = (A + a • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ
                (A *ᵥ (((-1 : ℝ) - b) • vm)) := by rw [hsubm]
          _ = (A + a • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ
                (((-1 : ℝ) - b) • (A *ᵥ vm)) := by rw [Matrix.mulVec_smul]
          _ = (A + a • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ
                (((-1 : ℝ) - b) • ((-1 : ℝ) • vm)) := by rw [hAm]
          _ = (A + a • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ
                ((((-1 : ℝ) - b) * (-1 : ℝ)) • vm) := by rw [smul_smul]
          _ = (((-1 : ℝ) - b) * (-1 : ℝ)) •
                ((A + a • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ vm) := by
                rw [Matrix.mulVec_smul]
          _ = (((-1 : ℝ) - b) * (-1 : ℝ)) • (((-1 : ℝ) + a) • vm) := by
                rw [hplusm]
          _ = (((-1 : ℝ) - b) * (-1 : ℝ) * ((-1 : ℝ) + a)) • vm := by
                rw [smul_smul]
      rw [← hcalc]
      exact hQvm
    have hcm : (((-1 : ℝ) - b) * (-1 : ℝ) * ((-1 : ℝ) + a)) = 0 := by
      rcases smul_eq_zero.mp hcmv with hc | hv
      · exact hc
      · exact absurd hv hvmne
    have hm : (1 + b) * (a - 1) = 0 := by
      have : (((-1 : ℝ) - b) * (-1 : ℝ) * ((-1 : ℝ) + a)) = (1 + b) * (a - 1) := by
        ring
      rwa [this] at hcm
    -- solve the scalar equations
    have h1' : a - b - a * b = -1 := by nlinarith [hc1]
    have hm' : a - b + a * b = 1 := by nlinarith [hm]
    have hab : a = b := by nlinarith [hc1, hm]
    subst hab
    have hsq : a ^ 2 = 1 := by nlinarith [hc1]
    have ha : a = 1 ∨ a = -1 := sq_eq_one_iff.mp hsq
    rcases ha with ha | ha
    · exact Or.inl ⟨ha, ha⟩
    · exact Or.inr ⟨ha, ha⟩
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · rw [ha, hb]
      have hexp : (A + (1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * A *
          (A - (1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = A ^ 3 - A := by
        have h1m : (1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
          ext i j
          simp
        rw [h1m]
        noncomm_ring
      rw [hexp, hCH]
    · rw [ha, hb]
      have hexp : (A + (-1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * A *
          (A - (-1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = A ^ 3 - A := by
        have h1m : (-1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = -1 := by
          ext i j
          simp
        rw [h1m]
        noncomm_ring
      rw [hexp, hCH]

end

end awesome_exams.ma103.final.y2022_fall.p2_3
