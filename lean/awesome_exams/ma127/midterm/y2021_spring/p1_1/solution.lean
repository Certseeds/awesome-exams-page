module

public import awesome_exams.ma127.midterm.y2021_spring.p1_1.statement
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2021_spring.p1_1

@[expose] public section

theorem p1_1 : p1_1_stmt := by
  intro f a b z x y hzero hdiff hne
  let Lz : ℝ × ℝ →L[ℝ] ℝ := fderiv ℝ z (x, y)
  let Lf : ℝ × ℝ →L[ℝ] ℝ := fderiv ℝ f (x - a * z (x, y), y - b * z (x, y))
  let φ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1 - a * z q, q.2 - b * z q)
  have hz : DifferentiableAt ℝ z (x, y) := (hdiff x y).2
  have hf : DifferentiableAt ℝ f (x - a * z (x, y), y - b * z (x, y)) := (hdiff x y).1
  have hφ1 : HasFDerivAt (fun q : ℝ × ℝ => q.1 - a * z q)
      (ContinuousLinearMap.fst ℝ ℝ ℝ - a • Lz) (x, y) := by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (x, y) :=
      hasFDerivAt_fst
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => a * z q) (a • Lz) (x, y) := by
      have h := hz.hasFDerivAt.const_smul a
      convert h using 1
    convert h1.sub h2 using 1
  have hφ2 : HasFDerivAt (fun q : ℝ × ℝ => q.2 - b * z q)
      (ContinuousLinearMap.snd ℝ ℝ ℝ - b • Lz) (x, y) := by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) :=
      hasFDerivAt_snd
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => b * z q) (b • Lz) (x, y) := by
      have h := hz.hasFDerivAt.const_smul b
      convert h using 1
    convert h1.sub h2 using 1
  let Lφ : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ - a • Lz).prod (ContinuousLinearMap.snd ℝ ℝ ℝ - b • Lz)
  have hφ : HasFDerivAt φ Lφ (x, y) := by
    have h := hφ1.prodMk hφ2
    simpa [φ, Lφ] using h
  have hcomp : HasFDerivAt (fun q : ℝ × ℝ => f (φ q)) (Lf.comp Lφ) (x, y) := by
    have h := hf.hasFDerivAt.comp (x, y) hφ
    convert h using 1
    rfl
  have hconst : (fun q : ℝ × ℝ => f (φ q)) = fun _ : ℝ × ℝ => (0 : ℝ) := by
    funext q
    exact hzero q.1 q.2
  have hzeroF : HasFDerivAt (fun q : ℝ × ℝ => f (φ q)) (0 : ℝ × ℝ →L[ℝ] ℝ) (x, y) := by
    rw [hconst]
    exact hasFDerivAt_const (0 : ℝ) (x, y)
  have hEq : Lf.comp Lφ = 0 := hcomp.unique hzeroF
  let fu : ℝ := Lf (1, 0)
  let fv : ℝ := Lf (0, 1)
  let zx : ℝ := Lz (1, 0)
  let zy : ℝ := Lz (0, 1)
  have hdecomp : ∀ u v : ℝ, Lf (u, v) = u * fu + v * fv := by
    intro u v
    have hpair : (u, v) = u • ((1, 0) : ℝ × ℝ) + v • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    rw [hpair, map_add, map_smul, map_smul]
    simp [fu, fv, smul_eq_mul]
  have hLφ1 : Lφ (1, 0) = (1 - a * zx, -b * zx) := by
    simp [Lφ, Lz, zx, ContinuousLinearMap.prod_apply]
  have hLφ2 : Lφ (0, 1) = (-a * zy, 1 - b * zy) := by
    simp [Lφ, Lz, zy, ContinuousLinearMap.prod_apply]
  have hx0 : Lf (Lφ (1, 0)) = 0 := by
    have h := congrArg (fun T : ℝ × ℝ →L[ℝ] ℝ => T (1, 0)) hEq
    simpa [ContinuousLinearMap.comp_apply] using h
  have hy0 : Lf (Lφ (0, 1)) = 0 := by
    have h := congrArg (fun T : ℝ × ℝ →L[ℝ] ℝ => T (0, 1)) hEq
    simpa [ContinuousLinearMap.comp_apply] using h
  rw [hLφ1, hdecomp] at hx0
  rw [hLφ2, hdecomp] at hy0
  have hfu : fu = (a * fu + b * fv) * zx := by
    ring_nf at hx0 ⊢
    linarith
  have hfv : fv = (a * fu + b * fv) * zy := by
    ring_nf at hy0 ⊢
    linarith
  have hneS : a * fu + b * fv ≠ 0 := by
    simpa [fu, fv, Lf] using hne
  have hsum : (a * fu + b * fv) * (a * zx + b * zy) = a * fu + b * fv := by
    linear_combination -(a * hx0 + b * hy0)
  have hone : a * zx + b * zy = 1 := by
    exact mul_left_cancel₀ hneS (by simpa using hsum)
  simpa [zx, zy, Lz] using hone

end

end awesome_exams.ma127.midterm.y2021_spring.p1_1
