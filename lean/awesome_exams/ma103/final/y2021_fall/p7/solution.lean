module

public import awesome_exams.ma103.final.y2021_fall.p7.statement
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2021_fall.p7

open scoped InnerProductSpace

public section

theorem p7 : p7_stmt := by
  intro V _ _ _ f hf
  let f0 : V → V := fun x => f x - f 0
  have hf0_sub : ∀ x y : V, f0 x - f0 y = f x - f y := by
    intro x y
    dsimp [f0]
    abel
  have hdist0 : ∀ x y : V, ‖f0 x - f0 y‖ = ‖x - y‖ := by
    intro x y
    rw [hf0_sub x y]
    exact hf x y
  have hnorm0 : ∀ x : V, ‖f0 x‖ = ‖x‖ := by
    intro x
    have h := hdist0 x 0
    have h0 : f0 0 = 0 := by
      dsimp [f0]
      exact sub_self _
    simpa [h0] using h
  have hinner0 : ∀ x y : V, ⟪f0 x, f0 y⟫_ℝ = ⟪x, y⟫_ℝ := by
    intro x y
    have hd := hdist0 x y
    have hsq : ‖f0 x - f0 y‖ ^ 2 = ‖x - y‖ ^ 2 := by rw [hd]
    rw [norm_sub_sq_real (f0 x) (f0 y), norm_sub_sq_real x y, hnorm0 x, hnorm0 y] at hsq
    linarith
  have hadd : ∀ x y : V, f0 (x + y) = f0 x + f0 y := by
    intro x y
    have hzero : ‖f0 (x + y) - (f0 x + f0 y)‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real (f0 (x + y)) (f0 x + f0 y), hnorm0 (x + y),
        inner_add_right, hinner0 (x + y) x, hinner0 (x + y) y,
        norm_add_sq_real (f0 x) (f0 y), hnorm0 x, hnorm0 y, hinner0 x y]
      rw [inner_add_left, inner_add_left, real_inner_comm x y,
        real_inner_self_eq_norm_sq x, real_inner_self_eq_norm_sq y, norm_add_sq_real x y]
      ring
    have hnormzero : ‖f0 (x + y) - (f0 x + f0 y)‖ = 0 := sq_eq_zero_iff.mp hzero
    exact sub_eq_zero.mp (norm_eq_zero.mp hnormzero)
  have hsmul : ∀ (c : ℝ) (x : V), f0 (c • x) = c • f0 x := by
    intro c x
    have hzero : ‖f0 (c • x) - c • f0 x‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real (f0 (c • x)) (c • f0 x), hnorm0 (c • x),
        norm_smul c x, inner_smul_right, hinner0 (c • x) x,
        inner_smul_left, norm_smul c (f0 x), hnorm0 x]
      simp only [starRingEnd_apply, star_trivial]
      rw [real_inner_self_eq_norm_sq x]
      ring_nf
      rw [Real.norm_eq_abs, sq_abs]
      ring
    have hnormzero : ‖f0 (c • x) - c • f0 x‖ = 0 := sq_eq_zero_iff.mp hzero
    exact sub_eq_zero.mp (norm_eq_zero.mp hnormzero)
  let Tlin : V →ₗ[ℝ] V :=
    { toFun := f0
      map_add' := hadd
      map_smul' := hsmul }
  have hTlin_apply : ∀ x : V, Tlin x = f0 x := fun x => rfl
  have hTnorm : ∀ x : V, ‖Tlin x‖ = ‖x‖ := hnorm0
  have hTinj : Function.Injective Tlin := by
    intro x y hxy
    have hsub : Tlin (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    have hnorm : ‖Tlin (x - y)‖ = ‖x - y‖ := hTnorm (x - y)
    rw [hsub, norm_zero] at hnorm
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm.symm)
  have hTsurj : Function.Surjective Tlin := LinearMap.surjective_of_injective hTinj
  have hTinner : ∀ x y : V, ⟪Tlin x, Tlin y⟫_ℝ = ⟪x, y⟫_ℝ := hinner0
  have hTiso_surj : Function.Surjective (Tlin.isometryOfInner hTinner) := by
    simpa [LinearMap.coe_isometryOfInner] using hTsurj
  let Tiso : V ≃ₗᵢ[ℝ] V :=
    LinearIsometryEquiv.ofSurjective (Tlin.isometryOfInner hTinner) hTiso_surj
  have hTiso_apply : ∀ x : V, Tiso x = f0 x := by
    intro x
    simp [Tiso, LinearMap.coe_isometryOfInner, Tlin]
  let g : V → V := fun y => y + f 0
  have htrans : IsTranslation g := ⟨f 0, fun v => rfl⟩
  have hfcomp : f = g ∘ Tiso := by
    funext x
    change f x = Tiso x + f 0
    rw [hTiso_apply x]
    dsimp [f0]
    abel
  refine ⟨Tiso, g, htrans, hfcomp, ?_⟩
  intro T' g' htrans' hfcomp'
  obtain ⟨v0', hv0'⟩ := htrans'
  have hv0_eq : v0' = f 0 := by
    have h0 := congrFun hfcomp' 0
    change f 0 = g' (T' 0) at h0
    rw [T'.map_zero, hv0' 0] at h0
    simpa using h0.symm
  have hT'eq : T' = Tiso := by
    apply LinearIsometryEquiv.ext
    intro x
    have hx := congrFun hfcomp' x
    change f x = g' (T' x) at hx
    rw [hv0' (T' x), hv0_eq] at hx
    have hTval : T' x = f x - f 0 := by
      rw [hx]
      abel
    calc
      T' x = f x - f 0 := hTval
      _ = f0 x := rfl
      _ = Tiso x := (hTiso_apply x).symm
  have hg'eq : g' = g := by
    funext v
    rw [hv0' v, hv0_eq]
  exact ⟨hT'eq, hg'eq⟩

end

end awesome_exams.ma103.final.y2021_fall.p7
