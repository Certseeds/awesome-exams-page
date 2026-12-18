module

public import awesome_exams.ma101a.midterm.y2020_fall.p7.statement
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.midterm.y2020_fall.p7

open Filter
open scoped Topology

public section

/-! ### 证明路线

令 `F t = f t + t⁻¹`、`G t = f t - t⁻¹`。在 `(0, +∞)` 上 `F` 可导且
`F'(t) = f'(t) - 1/t² < 0`，故 `F` 严格递减；`G` 可导且
`G'(t) = f'(t) + 1/t² > 0`，故 `G` 严格递增。于是对 `0 < x < y` 有

  `f x - 1/x < f y - 1/y < f y + 1/y < f x + 1/x`，

即 `|f y - f x| < 1/x - 1/y < 1/x`。因此 `f` 沿 `atTop` 满足 Cauchy 准则，
由 `ℝ` 的完备性（`CompleteSpace.complete`）得到极限存在。 -/

/-- 关键估计：对 `0 < x < y`，有 `|f y - f x| < 1/x - 1/y`。
由 `F t = f t + t⁻¹` 严格递减与 `G t = f t - t⁻¹` 严格递增得到（MVT 的导数符号形式）。 -/
private lemma abs_sub_lt {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f (Set.Ioi 0))
    (hbd : ∀ x : ℝ, 0 < x → |deriv f x| < 1 / x ^ 2)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    |f y - f x| < 1 / x - 1 / y := by
  have hy : 0 < y := lt_trans hx hxy
  let F : ℝ → ℝ := fun t => f t + t⁻¹
  let G : ℝ → ℝ := fun t => f t - t⁻¹
  have hFdiff : DifferentiableOn ℝ F (Set.Ioi 0) := by
    intro t ht
    have hft : DifferentiableAt ℝ f t := hf.differentiableAt (Ioi_mem_nhds ht)
    have hinv : DifferentiableAt ℝ (fun t : ℝ => t⁻¹) t :=
      (differentiableAt_id.inv (ne_of_gt ht))
    exact (hft.add hinv).differentiableWithinAt
  have hGdiff : DifferentiableOn ℝ G (Set.Ioi 0) := by
    intro t ht
    have hft : DifferentiableAt ℝ f t := hf.differentiableAt (Ioi_mem_nhds ht)
    have hinv : DifferentiableAt ℝ (fun t : ℝ => t⁻¹) t :=
      (differentiableAt_id.inv (ne_of_gt ht))
    exact (hft.sub hinv).differentiableWithinAt
  have hFanti : StrictAntiOn F (Set.Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0) hFdiff.continuousOn ?_
    intro t ht
    rw [interior_Ioi] at ht
    have hderiv : deriv F t = deriv f t - (t ^ 2)⁻¹ := by
      have hh : HasDerivAt F (deriv f t + -(t ^ 2)⁻¹) t :=
        ((hf.differentiableAt (Ioi_mem_nhds ht)).hasDerivAt).add (hasDerivAt_inv (ne_of_gt ht))
      rw [hh.deriv]
      ring
    rw [hderiv]
    have hlt : deriv f t < 1 / t ^ 2 := (abs_lt.mp (hbd t ht)).2
    have hsq : (t ^ 2)⁻¹ = 1 / t ^ 2 := by rw [one_div]
    rw [hsq]
    linarith
  have hGmono : StrictMonoOn G (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hGdiff.continuousOn ?_
    intro t ht
    rw [interior_Ioi] at ht
    have hderiv : deriv G t = deriv f t + (t ^ 2)⁻¹ := by
      have hh : HasDerivAt G (deriv f t - -(t ^ 2)⁻¹) t :=
        ((hf.differentiableAt (Ioi_mem_nhds ht)).hasDerivAt).sub (hasDerivAt_inv (ne_of_gt ht))
      rw [hh.deriv]
      ring
    rw [hderiv]
    have hgt : -(1 / t ^ 2) < deriv f t := (abs_lt.mp (hbd t ht)).1
    have hsq : (t ^ 2)⁻¹ = 1 / t ^ 2 := by rw [one_div]
    rw [hsq]
    linarith
  have hFyx : F y < F x := hFanti hx hy hxy
  have hGxy : G x < G y := hGmono hx hy hxy
  have h1 : f y - f x < 1 / x - 1 / y := by
    dsimp only [F] at hFyx
    rw [inv_eq_one_div, inv_eq_one_div] at hFyx
    linarith
  have h2 : -(1 / x - 1 / y) < f y - f x := by
    dsimp only [G] at hGxy
    rw [inv_eq_one_div, inv_eq_one_div] at hGxy
    linarith
  exact abs_lt.mpr ⟨h2, h1⟩

theorem p7 : p7_stmt := by
  intro f hf hbd
  have key : ∀ {x y : ℝ}, 0 < x → x < y → |f y - f x| < 1 / x - 1 / y :=
    fun hx hxy => abs_sub_lt hf hbd hx hxy
  -- `map f atTop` 满足 Cauchy 准则：取 `X = 1/ε`，在 `[X, +∞)` 上的像集中任意两点距离 `< ε`。
  have hcauchy : Cauchy (map f atTop) := by
    rw [Metric.cauchy_iff]
    refine ⟨?_, ?_⟩
    · exact (map_neBot_iff f).mpr atTop_neBot
    · intro ε hε
      let X : ℝ := 1 / ε
      have hX : 0 < X := one_div_pos.mpr hε
      refine ⟨f '' Set.Ici X, image_mem_map (Ici_mem_atTop X), ?_⟩
      intro u hu v hv
      rcases hu with ⟨a, ha, rfl⟩
      rcases hv with ⟨b, hb, rfl⟩
      have bound : ∀ a b : ℝ, X ≤ a → X ≤ b → dist (f a) (f b) < 1 / X := by
        intro a b ha hb
        have ha0 : 0 < a := lt_of_lt_of_le hX ha
        have hb0 : 0 < b := lt_of_lt_of_le hX hb
        rw [Real.dist_eq]
        rcases lt_trichotomy a b with hab | hEq | hba
        · rw [abs_sub_comm]
          have hk := key ha0 hab
          have hlt : 1 / a - 1 / b < 1 / a := by
            have : 0 < 1 / b := one_div_pos.mpr hb0
            linarith
          exact lt_of_lt_of_le (lt_of_lt_of_le hk (le_of_lt hlt))
            (one_div_le_one_div_of_le hX ha)
        · rw [hEq]
          simpa using one_div_pos.mpr hX
        · have hk := key hb0 hba
          have hlt : 1 / b - 1 / a < 1 / b := by
            have : 0 < 1 / a := one_div_pos.mpr ha0
            linarith
          exact lt_of_lt_of_le (lt_of_lt_of_le hk (le_of_lt hlt))
            (one_div_le_one_div_of_le hX hb)
      have hXeq : 1 / X = ε := by
        dsimp only [X]
        exact one_div_one_div ε
      simpa [hXeq] using bound a b ha hb
  -- 由 `ℝ` 的完备性，Cauchy 滤子收敛到某有限极限 `L`。
  obtain ⟨L, hL⟩ := CompleteSpace.complete hcauchy
  exact ⟨L, hL⟩

end

end awesome_exams.ma101a.midterm.y2020_fall.p7
