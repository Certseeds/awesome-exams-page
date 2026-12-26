module

public import awesome_exams.ma117.midterm.y2025_fall.p5.statement
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

open Filter Topology

namespace awesome_exams.ma117.midterm.y2025_fall.p5

public section

private noncomputable abbrev S5 (x : ℝ) : ℝ :=
  x ^ 2 + 4 - 4 * Real.sin x

private noncomputable abbrev Phi5 (x : ℝ) : ℝ :=
  (-x + Real.sqrt (S5 x)) / 2

private noncomputable abbrev Psi5 (x : ℝ) : ℝ :=
  (-x - Real.sqrt (S5 x)) / 2

private noncomputable abbrev Phi5' (x : ℝ) : ℝ :=
  (-1 + (2 * x - 4 * Real.cos x) / (2 * Real.sqrt (S5 x))) / 2

private lemma S5_zero : S5 0 = 4 := by
  norm_num [S5]

private lemma sqrt_four : Real.sqrt (4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

private lemma hasDerivAt_S5 (x : ℝ) :
    HasDerivAt S5 (2 * x - 4 * Real.cos x) x := by
  have h1 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have h2 : HasDerivAt (fun y : ℝ => y ^ 2 + 4) (2 * x) x := by
    have h := h1.add_const 4
    simpa using h
  have h3 : HasDerivAt (fun y : ℝ => 4 * Real.sin y) (4 * Real.cos x) x := by
    have h := (Real.hasDerivAt_sin x).const_mul 4
    simpa using h
  have h4 := h2.sub h3
  have hfun : ((fun y : ℝ => y ^ 2 + 4) - fun y : ℝ => 4 * Real.sin y) =
      fun y : ℝ => y ^ 2 + 4 - 4 * Real.sin y := by
    funext y
    simp [Pi.sub_apply]
  rw [hfun] at h4
  simpa [S5] using h4

private lemma hasDerivAt_S5' (x : ℝ) :
    HasDerivAt (fun y : ℝ => 2 * y - 4 * Real.cos y) (2 + 4 * Real.sin x) x := by
  have h1 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
    simpa using (hasDerivAt_id x).const_mul 2
  have h2 : HasDerivAt (fun y : ℝ => 4 * Real.cos y) (-(4 * Real.sin x)) x := by
    have h := (Real.hasDerivAt_cos x).const_mul 4
    simpa using h
  have h3 := h1.sub h2
  have hfun : ((fun y : ℝ => 2 * y) - fun y : ℝ => 4 * Real.cos y) =
      fun y : ℝ => 2 * y - 4 * Real.cos y := by
    funext y
    simp [Pi.sub_apply]
  rw [hfun] at h3
  convert h3 using 1
  ring

private lemma hasDerivAt_Phi5 {x : ℝ} (hsx : 0 < S5 x) :
    HasDerivAt Phi5 (Phi5' x) x := by
  have hneg : HasDerivAt (fun y : ℝ => -y) (-1) x := (hasDerivAt_id x).neg
  have hsqrt : HasDerivAt (fun y : ℝ => Real.sqrt (S5 y))
      ((2 * x - 4 * Real.cos x) / (2 * Real.sqrt (S5 x))) x :=
    (hasDerivAt_S5 x).sqrt (ne_of_gt hsx)
  have hsum := hneg.add hsqrt
  have hfun : ((fun y : ℝ => -y) + fun y : ℝ => Real.sqrt (S5 y)) =
      fun y : ℝ => -y + Real.sqrt (S5 y) := by
    funext y
    simp [Pi.add_apply]
  rw [hfun] at hsum
  have hdiv := hsum.div_const 2
  simpa [Phi5, Phi5'] using hdiv

private lemma hasDerivAt_Phi5' : HasDerivAt Phi5' 0 0 := by
  have hS0 : 0 < S5 0 := by
    rw [S5_zero]
    norm_num
  have hsqrtS0 : Real.sqrt (S5 0) = 2 := by
    rw [S5_zero]
    exact sqrt_four
  have hsqrt : HasDerivAt (fun y : ℝ => Real.sqrt (S5 y))
      ((2 * (0 : ℝ) - 4 * Real.cos 0) / (2 * Real.sqrt (S5 0))) 0 :=
    (hasDerivAt_S5 0).sqrt (ne_of_gt hS0)
  have hA := hasDerivAt_S5' 0
  have hC := hsqrt.const_mul 2
  have hBne : 2 * Real.sqrt (S5 0) ≠ 0 := by
    rw [hsqrtS0]
    norm_num
  have hQ := hA.div hC hBne
  have hN := hQ.const_add (-1)
  have hP := hN.div_const 2
  have hP' : HasDerivAt Phi5'
      (((2 + 4 * Real.sin 0) * (2 * Real.sqrt (S5 0)) -
          (2 * 0 - 4 * Real.cos 0) *
            (2 * ((2 * 0 - 4 * Real.cos 0) / (2 * Real.sqrt (S5 0))))) /
        (2 * Real.sqrt (S5 0)) ^ 2 / 2) 0 := by
    simpa [Phi5'] using hP
  convert hP' using 1
  rw [hsqrtS0]
  norm_num [Real.sin_zero, Real.cos_zero]

theorem p5 : p5_stmt := by
  intro y hy0 hy_diff hy2_diff hEq
  have hScont : ContinuousAt S5 0 := (hasDerivAt_S5 0).continuousAt
  have hSpos : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < S5 x := by
    have hcontT : Tendsto S5 (𝓝 (0 : ℝ)) (𝓝 (S5 0)) := hScont
    have hmem : Set.Ioi (0 : ℝ) ∈ 𝓝 (S5 0) := by
      rw [S5_zero]
      exact Ioi_mem_nhds (by norm_num : (0 : ℝ) < 4)
    have h := hcontT.eventually hmem
    filter_upwards [h] with x hx
    exact hx
  have hy_cont : ContinuousAt y 0 := hy_diff.continuousAt
  have hyT : Tendsto y (𝓝 (0 : ℝ)) (𝓝 1) := by
    have h : Tendsto y (𝓝 0) (𝓝 (y 0)) := hy_cont
    simpa [hy0] using h
  have hy_gt : ∀ᶠ x in 𝓝 (0 : ℝ), (1 / 2 : ℝ) < y x := by
    have hmem : Set.Ioi (1 / 2 : ℝ) ∈ 𝓝 (1 : ℝ) :=
      Ioi_mem_nhds (by norm_num)
    exact hyT.eventually hmem
  have hPsi_cont : ContinuousAt Psi5 0 := by
    have h1 : ContinuousAt (fun x : ℝ => -x) 0 := by fun_prop
    have h2 : ContinuousAt (fun x : ℝ => Real.sqrt (S5 x)) 0 := hScont.sqrt
    have hsub := h1.sub h2
    have hfun : ((fun x : ℝ => -x) - fun x : ℝ => Real.sqrt (S5 x)) =
        fun x : ℝ => -x - Real.sqrt (S5 x) := by
      funext x
      simp [Pi.sub_apply]
    rw [hfun] at hsub
    have hdiv := hsub.div_const 2
    simpa [Psi5] using hdiv
  have hPsi_zero : Psi5 0 = -1 := by
    unfold Psi5
    rw [S5_zero, sqrt_four]
    norm_num
  have hPsi_neg : ∀ᶠ x in 𝓝 (0 : ℝ), Psi5 x < 0 := by
    have hcontT : Tendsto Psi5 (𝓝 (0 : ℝ)) (𝓝 (Psi5 0)) := hPsi_cont
    have hmem : Set.Iio (0 : ℝ) ∈ 𝓝 (Psi5 0) := by
      rw [hPsi_zero]
      exact Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0)
    have h := hcontT.eventually hmem
    filter_upwards [h] with x hx
    exact hx
  have hxIoo : ∀ᶠ x in 𝓝 (0 : ℝ), x ∈ Set.Ioo (-1 : ℝ) 1 :=
    Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)
  have hy_phi : y =ᶠ[𝓝 (0 : ℝ)] Phi5 := by
    filter_upwards [hSpos, hxIoo, hy_gt, hPsi_neg] with x hsx hxI hxg hpsineg
    have hEqx : Real.sin x + x * y x + (y x) ^ 2 = 1 := hEq x hxI
    have hquad : (y x) ^ 2 + x * y x + (Real.sin x - 1) = 0 := by linarith
    have hprod : (y x - Phi5 x) * (y x - Psi5 x) = 0 := by
      set r : ℝ := Real.sqrt (S5 x) with hrdef
      have hrsq : r ^ 2 = S5 x := by
        rw [hrdef]
        exact Real.sq_sqrt (le_of_lt hsx)
      have h1 : y x - Phi5 x = (2 * y x + x - r) / 2 := by
        unfold Phi5
        rw [← hrdef]
        ring
      have h2 : y x - Psi5 x = (2 * y x + x + r) / 2 := by
        unfold Psi5
        rw [← hrdef]
        ring
      have hnum : (2 * y x + x - r) * (2 * y x + x + r) = 0 := by
        have hSdef : S5 x = x ^ 2 + 4 - 4 * Real.sin x := rfl
        calc (2 * y x + x - r) * (2 * y x + x + r)
            = (2 * y x + x) ^ 2 - r ^ 2 := by ring
          _ = 4 * ((y x) ^ 2 + x * y x + (Real.sin x - 1)) := by
            rw [hrsq, hSdef]
            ring
          _ = 0 := by
            rw [hquad]
            ring
      rw [h1, h2]
      have h4 : ((2 * y x + x - r) / 2) * ((2 * y x + x + r) / 2)
          = ((2 * y x + x - r) * (2 * y x + x + r)) / 4 := by ring
      rw [h4, hnum]
      norm_num
    rcases mul_eq_zero.mp hprod with h | h
    · linarith
    · exfalso
      linarith
  have hderiv_y : deriv y =ᶠ[𝓝 (0 : ℝ)] deriv Phi5 := hy_phi.deriv
  have hPhi_deriv : deriv Phi5 =ᶠ[𝓝 (0 : ℝ)] Phi5' := by
    filter_upwards [hSpos] with x hsx
    exact (hasDerivAt_Phi5 hsx).deriv
  have h2eq : deriv (deriv y) 0 = deriv (deriv Phi5) 0 := hderiv_y.deriv_eq
  have h3eq : deriv (deriv Phi5) 0 = deriv Phi5' 0 := hPhi_deriv.deriv_eq
  have h4eq : deriv Phi5' 0 = 0 := hasDerivAt_Phi5'.deriv
  rw [h2eq, h3eq, h4eq]

end

end awesome_exams.ma117.midterm.y2025_fall.p5
