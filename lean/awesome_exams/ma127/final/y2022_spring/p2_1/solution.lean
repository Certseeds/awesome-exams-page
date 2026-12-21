module

public import awesome_exams.ma127.final.y2022_spring.p2_1.statement
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2022_spring.p2_1

open Filter
open scoped Topology

public section

private noncomputable def zExplicit21 (x y : ℝ) : ℝ :=
  -1 + Real.sqrt (6 - x ^ 2 + 2 * y ^ 2 + 4 * x)

private lemma exists_implicit21 : ∃ z : ℝ → ℝ → ℝ, SatisfiesImplicit21 z := by
  refine ⟨zExplicit21, ?_, ?_, ?_⟩
  · unfold zExplicit21
    have h9 : (6 : ℝ) - 5 ^ 2 + 2 * 2 ^ 2 + 4 * 5 = 3 ^ 2 := by norm_num
    rw [h9, Real.sqrt_sq (by norm_num)]
    norm_num
  · have hcont : Continuous fun p : ℝ × ℝ => 6 - p.1 ^ 2 + 2 * p.2 ^ 2 + 4 * p.1 := by
      fun_prop
    have hpos : ∀ᶠ p : ℝ × ℝ in 𝓝 ((5 : ℝ), (2 : ℝ)),
        0 < 6 - p.1 ^ 2 + 2 * p.2 ^ 2 + 4 * p.1 := by
      have ht := hcont.tendsto ((5 : ℝ), (2 : ℝ))
      have hmem : Set.Ioi (0 : ℝ) ∈ 𝓝 ((6 : ℝ) - 5 ^ 2 + 2 * 2 ^ 2 + 4 * 5) :=
        Ioi_mem_nhds (by norm_num)
      exact ht.eventually hmem
    filter_upwards [hpos] with p hp
    unfold F21 zExplicit21
    have hsq : Real.sqrt (6 - p.1 ^ 2 + 2 * p.2 ^ 2 + 4 * p.1) ^ 2 =
        6 - p.1 ^ 2 + 2 * p.2 ^ 2 + 4 * p.1 := Real.sq_sqrt hp.le
    nlinarith [hsq]
  · unfold zExplicit21
    have hg : HasDerivAt (fun y : ℝ => (6 : ℝ) - 5 ^ 2 + 2 * y ^ 2 + 4 * 5) 8 2 := by
      have h1 : HasDerivAt (fun y : ℝ => 2 * y ^ 2) 8 2 := by
        have h := (hasDerivAt_pow 2 (2 : ℝ)).const_mul 2
        convert h using 1
        norm_num
      have h2 := (h1.const_add ((6 : ℝ) - 5 ^ 2)).add_const (4 * 5 : ℝ)
      convert h2 using 1
    have hsqrt : HasDerivAt
        (fun y : ℝ => Real.sqrt ((6 : ℝ) - 5 ^ 2 + 2 * y ^ 2 + 4 * 5))
        (8 / (2 * Real.sqrt ((6 : ℝ) - 5 ^ 2 + 2 * 2 ^ 2 + 4 * 5))) 2 :=
      hg.sqrt (by norm_num)
    exact (hsqrt.const_add (-1 : ℝ)).differentiableAt

theorem p2_1 : p2_1_stmt := by
  refine ⟨exists_implicit21, ?_⟩
  intro z hz
  unfold SatisfiesImplicit21 at hz
  rcases hz with ⟨hz5, hev, hdiff⟩
  have hd : HasDerivAt (fun y : ℝ => z 5 y) (deriv (fun y : ℝ => z 5 y) 2) 2 :=
    hdiff.hasDerivAt
  have hpoly : HasDerivAt (fun y : ℝ => -2 * y ^ 2) (-8) 2 := by
    have h := (hasDerivAt_pow 2 (2 : ℝ)).const_mul (-2)
    convert h using 1
    norm_num
  have hsq : HasDerivAt (fun y : ℝ => (z 5 y) ^ 2)
      (4 * deriv (fun y : ℝ => z 5 y) 2) 2 := by
    have h := hd.mul hd
    convert h using 1
    · funext y
      simp only [Pi.mul_apply]
      ring
    · rw [hz5]
      ring
  have hlin : HasDerivAt (fun y : ℝ => 2 * z 5 y)
      (2 * deriv (fun y : ℝ => z 5 y) 2) 2 :=
    hd.const_mul 2
  have hsum : HasDerivAt
      (fun y : ℝ => F21 5 y (z 5 y))
      (-8 + 6 * deriv (fun y : ℝ => z 5 y) 2) 2 := by
    have h := hpoly.add (hsq.add hlin)
    convert h using 1
    · funext y
      simp only [F21, Pi.add_apply]
      ring
    · ring
  have hmap : Tendsto (fun y : ℝ => ((5 : ℝ), y)) (𝓝 (2 : ℝ)) (𝓝 ((5 : ℝ), (2 : ℝ))) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hev_y : ∀ᶠ y : ℝ in 𝓝 (2 : ℝ), F21 5 y (z 5 y) = 0 :=
    hmap.eventually hev
  have heq : (fun y : ℝ => F21 5 y (z 5 y)) =ᶠ[𝓝 (2 : ℝ)] fun _ : ℝ => 0 := hev_y
  have hzero : deriv (fun y : ℝ => F21 5 y (z 5 y)) 2 = 0 := by
    rw [heq.deriv_eq]
    exact deriv_const 2 0
  have hval : deriv (fun y : ℝ => F21 5 y (z 5 y)) 2 =
      -8 + 6 * deriv (fun y : ℝ => z 5 y) 2 := hsum.deriv
  linarith

end

end awesome_exams.ma127.final.y2022_spring.p2_1
