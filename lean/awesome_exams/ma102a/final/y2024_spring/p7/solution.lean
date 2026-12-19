module

public import awesome_exams.ma102a.final.y2024_spring.p7.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.final.y2024_spring.p7

open Filter Set
open scoped Topology

public section

/-- 7-1：由强单调下界推出 $f$ 在每点的 Fréchet 导数可逆，从而
Jacobi 行列式非零。 -/
theorem p7_1 : p7_1_stmt := by
  intro n f α hsm hf x
  obtain ⟨hα, hineq⟩ := hsm
  let E := EuclideanSpace ℝ (Fin n)
  let L : E →L[ℝ] E := fderiv ℝ f x
  have hfderiv : HasFDerivAt f L x := (hf x).hasFDerivAt
  -- 沿过 $x$ 的直线求方向导数，得到 $\langle L v, v\rangle\ge\alpha\|v\|^2$。
  have hpos : ∀ v : E, α * ‖v‖ ^ 2 ≤ inner ℝ (L v) v := by
    intro v
    let H : ℝ → ℝ := fun t => inner ℝ (f (x + t • v) - f x) v
    have hH0 : H 0 = 0 := by
      simp [H]
    have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      simpa using h
    have hfderiv0 : HasFDerivAt f L (x + (0 : ℝ) • v) := by
      simpa using hfderiv
    have hfcomp : HasDerivAt (fun t : ℝ => f (x + t • v)) (L v) 0 :=
      hfderiv0.comp_hasDerivAt 0 hline
    have hG : HasDerivAt (fun t : ℝ => inner ℝ (f (x + t • v)) v)
        (inner ℝ (L v) v) 0 := by
      have hconst : HasDerivAt (fun _ : ℝ => v) 0 0 := hasDerivAt_const (0 : ℝ) v
      have h := hfcomp.inner ℝ hconst
      simpa using h
    have hHderiv : HasDerivAt H (inner ℝ (L v) v) 0 := by
      have hfun : H = fun t : ℝ =>
          inner ℝ (f (x + t • v)) v - inner ℝ (f x) v := by
        ext t
        simp [H, inner_sub_left]
      rw [hfun]
      exact hG.sub_const (inner ℝ (f x) v)
    have hHlim : Tendsto (fun t : ℝ => H t / t) (𝓝[>] (0 : ℝ))
        (𝓝 (inner ℝ (L v) v)) := by
      have h := hHderiv.tendsto_slope_zero_right
      refine h.congr' ?_
      filter_upwards with t
      simp [H, div_eq_mul_inv, hH0, mul_comm]
    have hevent : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), α * ‖v‖ ^ 2 ≤ H t / t := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have htpos : 0 < t := ht
      have hineq_t := hineq (x + t • v) x
      have hsub : x + t • v - x = t • v := by abel
      rw [hsub] at hineq_t
      have hnorm : ‖t • v‖ ^ 2 = (t * ‖v‖) ^ 2 := by
        rw [norm_smul_of_nonneg htpos.le]
      have hinner : inner ℝ (f (x + t • v) - f x) (t • v) = t * H t := by
        rw [real_inner_smul_right]
      rw [hnorm, hinner] at hineq_t
      rw [le_div_iff₀ htpos]
      nlinarith [hineq_t]
    have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot 0
    exact ge_of_tendsto hHlim hevent
  -- 由 $\langle L v,v\rangle\ge\alpha\|v\|^2$ 得 $L$ 单射。
  have hinj : Function.Injective (L : E → E) := by
    intro v w hvw
    have hzero : L (v - w) = 0 := by
      rw [map_sub, hvw, sub_self]
    have hle := hpos (v - w)
    rw [hzero, inner_zero_left] at hle
    have hsq : ‖v - w‖ ^ 2 = 0 := by
      nlinarith [hα, sq_nonneg ‖v - w‖]
    have hnorm : ‖v - w‖ = 0 := by
      nlinarith [norm_nonneg (v - w)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  change LinearMap.det (L : E →ₗ[ℝ] E) ≠ 0
  rw [Ne, LinearMap.det_eq_zero_iff_ker_ne_bot]
  intro hker
  have hkerbot : LinearMap.ker (L : E →ₗ[ℝ] E) = ⊥ :=
    LinearMap.ker_eq_bot.mpr hinj
  exact hker hkerbot

/-- 7-2：满足强单调下界的可微映射 $f:\mathbb{R}^n\to\mathbb{R}^n$ 是满射。 -/
theorem p7_2 : p7_2_stmt := by
  intro n f α hsm hf y
  obtain ⟨hα, hineq⟩ := hsm
  let E := EuclideanSpace ℝ (Fin n)
  let g : E → ℝ := fun x => ‖f x - y‖ ^ 2
  have hfcont : Continuous f := hf.continuous
  have hgcont : Continuous g := by
    have h1 : Continuous (fun x : E => f x - y) := hfcont.sub continuous_const
    exact (h1.norm.pow 2)
  let c : ℝ := ‖f 0 - y‖
  have hc : 0 ≤ c := norm_nonneg _
  let R : ℝ := (2 * c + 1) / α
  have hRpos : 0 < R := by
    have hnum : 0 < 2 * c + 1 := by linarith
    positivity
  -- 强制性估计：$\alpha\|z\| - c \le \|f(z)-y\|$。
  have hcoer : ∀ z : E, α * ‖z‖ - c ≤ ‖f z - y‖ := by
    intro z
    have hineq0 := hineq z 0
    simp only [sub_zero] at hineq0
    have hcs : inner ℝ (f z - f 0) z ≤ ‖f z - f 0‖ * ‖z‖ := by
      exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    have htri : ‖f z - f 0‖ ≤ ‖f z - y‖ + c := by
      have h := norm_add_le (f z - y) (y - f 0)
      have heq : (f z - y) + (y - f 0) = f z - f 0 := by abel
      rw [heq] at h
      simpa [c, norm_sub_rev] using h
    by_cases hz : z = 0
    · subst z
      simp only [norm_zero, mul_zero, zero_sub]
      have : 0 ≤ ‖f 0 - y‖ := norm_nonneg _
      linarith
    · have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hfz0 : α * ‖z‖ ≤ ‖f z - f 0‖ := by
        nlinarith [hineq0, hcs, hzpos]
      linarith
  -- $g$ 在闭球 $K=\overline{B}(0,R)$ 上取到最小值，且该最小值也是全局最小值。
  let K : Set E := Metric.closedBall (0 : E) R
  have hKcompact : IsCompact K := ProperSpace.isCompact_closedBall (0 : E) R
  have hKnonempty : K.Nonempty := by
    refine ⟨0, ?_⟩
    simp [K, Metric.mem_closedBall, hRpos.le]
  obtain ⟨x0, hx0K, hminK⟩ :=
    hKcompact.exists_isMinOn hKnonempty hgcont.continuousOn
  have houtside : ∀ z : E, z ∉ K → g 0 < g z := by
    intro z hzK
    have hzR : R < ‖z‖ := by
      have h := hzK
      simp only [K, Metric.mem_closedBall, dist_zero_right, not_le] at h
      exact h
    have hbound := hcoer z
    have hαR : α * R = 2 * c + 1 := by
      dsimp [R]
      field_simp [hα.ne']
    have hnorm_gt : c < ‖f z - y‖ := by
      nlinarith
    have hsq : c ^ 2 < ‖f z - y‖ ^ 2 := by
      nlinarith [norm_nonneg (f z - y)]
    simpa [g, c, pow_two] using hsq
  have hglobal : IsMinOn g univ x0 := by
    intro z _
    by_cases hzK : z ∈ K
    · exact hminK hzK
    · have h0K : (0 : E) ∈ K := by
        simp [K, Metric.mem_closedBall, hRpos.le]
      have hxle : g x0 ≤ g 0 := hminK h0K
      have h0lt : g 0 < g z := houtside z hzK
      exact le_of_lt (lt_of_le_of_lt hxle h0lt)
  have hloc : IsLocalMin g x0 :=
    IsMinOn.isLocalMin hglobal (by simp)
  have hfdg : fderiv ℝ g x0 = 0 := hloc.fderiv_eq_zero
  -- 计算 $g$ 的 Fréchet 导数。
  let u : E → E := fun x => f x - y
  have hud : HasFDerivAt u (fderiv ℝ f x0) x0 :=
    (hf x0).hasFDerivAt.sub_const y
  have hgd : HasFDerivAt g
      (2 • (innerSL ℝ (u x0) ∘SL fderiv ℝ f x0)) x0 := by
    simpa [g, u] using hud.norm_sq
  have hzero_clm : (2 • (innerSL ℝ (u x0) ∘SL fderiv ℝ f x0) : E →L[ℝ] ℝ) = 0 := by
    rw [← hgd.fderiv, hfdg]
  have hinner0 : ∀ v : E, inner ℝ (f x0 - y) (fderiv ℝ f x0 v) = 0 := by
    intro v
    have h := congrArg (fun T : E →L[ℝ] ℝ => T v) hzero_clm
    have h' : inner ℝ (f x0) (fderiv ℝ f x0 v) -
        inner ℝ y (fderiv ℝ f x0 v) = 0 := by
      simpa [u, smul_apply, ContinuousLinearMap.comp_apply] using h
    rw [inner_sub_left]
    exact h'
  -- 由 7-1 知 $f'(x_0)$ 可逆，故可取 $v$ 使 $f'(x_0)v=f(x_0)-y$。
  have hdet : (fderiv ℝ f x0).det ≠ 0 :=
    p7_1 n f α ⟨hα, hineq⟩ hf x0
  let e := ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero
    (fderiv ℝ f x0) hdet
  have hcoe : (e : E →L[ℝ] E) = fderiv ℝ f x0 :=
    ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero (fderiv ℝ f x0) hdet
  let w : E := f x0 - y
  let v : E := e.symm w
  have hfw : fderiv ℝ f x0 v = w := by
    have hv : e v = w := by
      simp [v]
    have h2 : (e : E →L[ℝ] E) v = w := hv
    rw [hcoe] at h2
    exact h2
  have hww : inner ℝ w w = 0 := by
    have h := hinner0 v
    rwa [hfw] at h
  have hw0 : w = 0 := by
    have hsq : ‖w‖ ^ 2 = 0 := by
      rwa [real_inner_self_eq_norm_sq] at hww
    have hnorm : ‖w‖ = 0 := by
      nlinarith [norm_nonneg w]
    exact norm_eq_zero.mp hnorm
  exact ⟨x0, sub_eq_zero.mp hw0⟩

theorem p7 : p7_stmt := ⟨p7_1, p7_2⟩

end

end awesome_exams.ma102a.final.y2024_spring.p7
