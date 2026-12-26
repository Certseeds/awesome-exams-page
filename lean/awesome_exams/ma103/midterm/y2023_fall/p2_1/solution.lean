module

public import awesome_exams.ma103.midterm.y2023_fall.p2_1.statement

import Mathlib.LinearAlgebra.Dimension.Constructions

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2023_fall.p2_1

open scoped Matrix

private abbrev ι := {p : Fin 7 × Fin 7 // p.1 < p.2}

private def f : W →ₗ[ℝ] (ι → ℝ) where
  toFun A := fun p => (A : Matrix (Fin 7) (Fin 7) ℝ) p.1.1 p.1.2
  map_add' A B := by ext p; rfl
  map_smul' c A := by ext p; rfl

private theorem f_bijective : Function.Bijective f := by
  constructor
  · intro A B h
    apply Subtype.ext
    ext i j
    rcases lt_trichotomy i j with hij | hij | hij
    · exact congrFun h ⟨(i, j), hij⟩
    · subst hij
      have hA : (A : Matrix (Fin 7) (Fin 7) ℝ) i i = -(A : Matrix (Fin 7) (Fin 7) ℝ) i i := by
        have := congrFun (congrFun A.2 i) i
        simpa using this
      have hB : (B : Matrix (Fin 7) (Fin 7) ℝ) i i = -(B : Matrix (Fin 7) (Fin 7) ℝ) i i := by
        have := congrFun (congrFun B.2 i) i
        simpa using this
      linarith
    · have hAB : (A : Matrix (Fin 7) (Fin 7) ℝ) j i = (B : Matrix (Fin 7) (Fin 7) ℝ) j i :=
        congrFun h ⟨(j, i), hij⟩
      have hA : (A : Matrix (Fin 7) (Fin 7) ℝ) i j = -(A : Matrix (Fin 7) (Fin 7) ℝ) j i := by
        have := congrFun (congrFun A.2 j) i
        simpa using this
      have hB : (B : Matrix (Fin 7) (Fin 7) ℝ) i j = -(B : Matrix (Fin 7) (Fin 7) ℝ) j i := by
        have := congrFun (congrFun B.2 j) i
        simpa using this
      linarith
  · intro g
    let M : Matrix (Fin 7) (Fin 7) ℝ := fun i j =>
      if h : i < j then g ⟨(i, j), h⟩
      else if h' : i = j then 0
      else -g ⟨(j, i), lt_of_le_of_ne (le_of_not_gt h) (Ne.symm h')⟩
    have hM : Mᵀ = -M := by
      ext i j
      simp only [Matrix.transpose_apply, Matrix.neg_apply]
      rcases lt_trichotomy i j with hij | hij | hij
      · have hji : ¬ j < i := by omega
        have hji' : j ≠ i := by omega
        simp [M, hij, hji, hji']
      · subst hij
        simp [M]
      · have hji' : ¬ i < j := by omega
        have hij' : i ≠ j := by omega
        simp [M, hij, hji', hij']
    refine ⟨⟨M, hM⟩, ?_⟩
    ext p
    simp [f, M, p.2]

@[expose] public section

theorem p2_1 : p2_1_stmt := by
  change Module.finrank ℝ W = 21
  have he : W ≃ₗ[ℝ] (ι → ℝ) := LinearEquiv.ofBijective f f_bijective
  rw [he.finrank_eq, Module.finrank_pi]
  decide

end

end awesome_exams.ma103.midterm.y2023_fall.p2_1
