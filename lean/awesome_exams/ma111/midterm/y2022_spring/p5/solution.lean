module

public import awesome_exams.ma111.midterm.y2022_spring.p5.statement

import Mathlib.LinearAlgebra.BilinearForm.Properties

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma111.midterm.y2022_spring.p5

public section

universe u v

/-- 第 5 题 (5-1)：对非退化双线性函数 `f`，任意双线性函数 `φ` 都存在唯一的线性变换
`A : V →ₗ[K] V` 满足 `f(A u, v) = φ(u, v)`。 -/
theorem p5_1 : p5_1_stmt.{u, v} := by
  intro K _ V _ _ _ f hf φ
  let e := f.toDual hf
  let A : Module.End K V := (e.symm : Module.Dual K V →ₗ[K] V).comp φ
  have hA : IsAphi f φ A := by
    intro u v
    have h := LinearMap.BilinForm.apply_toDual_symm_apply (B := f) (hB := hf) (φ u) v
    simpa [A, e] using h
  refine ⟨A, hA, ?_⟩
  intro A' hA'
  apply LinearMap.ext
  intro u
  have hzero : A' u - A u = 0 := by
    apply hf.1
    intro w
    rw [map_sub, LinearMap.sub_apply, hA' u w, hA u w, sub_self]
  exact sub_eq_zero.mp hzero

/-- 第 5 题 (5-2)：映射 `σ : φ ↦ A_φ` 是双线性函数空间到线性变换空间的线性同构。 -/
theorem p5_2 : p5_2_stmt.{u, v} := by
  intro K _ V _ _ _ f hf
  let e := f.toDual hf
  let σ : LinearMap.BilinForm K V →ₗ[K] Module.End K V :=
    { toFun := fun φ => (e.symm : Module.Dual K V →ₗ[K] V).comp φ
      map_add' := by
        intro φ ψ
        ext u
        simp
      map_smul' := by
        intro a φ
        ext u
        simp }
  refine ⟨σ, ?_, ?_⟩
  · intro φ u v
    have h := LinearMap.BilinForm.apply_toDual_symm_apply (B := f) (hB := hf) (φ u) v
    simpa [σ, e] using h
  · constructor
    · intro φ ψ h
      apply LinearMap.ext
      intro u
      have h' : e ((σ φ) u) = e ((σ ψ) u) := by rw [h]
      simpa [σ, e] using h'
    · intro A
      refine ⟨(e.toLinearMap).comp A, ?_⟩
      apply LinearMap.ext
      intro u
      simp [σ, e]

/-- 第 5 题：5-1 与 5-2 的合取。 -/
theorem p5 : p5_stmt.{u, v} := ⟨p5_1, p5_2⟩

end

end awesome_exams.ma111.midterm.y2022_spring.p5
