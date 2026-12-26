module

public import awesome_exams.ma117.midterm.y2019_fall.p2_4.statement
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity.Finset

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2019_fall.p2_4

open Filter Topology

public section

private lemma pow3_le_self {x : ℝ} (hx : x ≤ -1) : x ^ 3 ≤ x := by
  have hx2 : 1 ≤ x ^ 2 := by nlinarith
  calc x ^ 3 = x * x ^ 2 := by ring
    _ ≤ x * 1 := mul_le_mul_of_nonpos_left hx2 (by linarith)
    _ = x := by ring

private lemma le_pow3 {x : ℝ} (hx : 1 ≤ x) : x ≤ x ^ 3 := by
  have hx2 : 1 ≤ x ^ 2 := by nlinarith
  calc x = x * 1 := by ring
    _ ≤ x * x ^ 2 := mul_le_mul_of_nonneg_left hx2 (by linarith)
    _ = x ^ 3 := by ring

private lemma cube_surjective : Function.Surjective (fun x : ℝ => x ^ 3) := by
  intro y
  have hA_le : -|y| - 1 ≤ -1 := by linarith [abs_nonneg y]
  have hB_ge : 1 ≤ |y| + 1 := by linarith [abs_nonneg y]
  have hab : -|y| - 1 ≤ |y| + 1 := by linarith
  have hA3 := pow3_le_self hA_le
  have hB3 := le_pow3 hB_ge
  have hyA : -|y| - 1 ≤ y := by linarith [neg_abs_le y]
  have hyB : y ≤ |y| + 1 := by linarith [le_abs_self y]
  have hymem : y ∈ Set.Icc ((-|y| - 1) ^ 3) ((|y| + 1) ^ 3) := ⟨by linarith, by linarith⟩
  have himage := intermediate_value_Icc hab (continuous_pow 3).continuousOn hymem
  obtain ⟨x, _, hx⟩ := himage
  exact ⟨x, hx⟩

/-- 第 2-4 题证明：可导等价于沿立方差商的极限存在。 -/
theorem p2_4 : p2_4_stmt := by
  intro f a
  constructor
  · intro hf
    refine ⟨deriv f a, ?_⟩
    have hs := hf.hasDerivAt.tendsto_slope
    have hshift : Tendsto (fun h : ℝ => a + h ^ 3) (𝓝[≠] (0 : ℝ)) (𝓝[≠] a) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have hc : Tendsto (fun h : ℝ => h ^ 3) (𝓝 (0 : ℝ)) (𝓝 0) := by
          simpa using (continuous_pow 3 : Continuous fun h : ℝ => h ^ 3).tendsto (0 : ℝ)
        have hca := (tendsto_const_nhds (x := a)).add hc
        exact Filter.Tendsto.mono_left (by simpa using hca) nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with h hh
        have hp : h ^ 3 ≠ 0 := pow_ne_zero 3 hh
        intro heq
        have heq' : a + h ^ 3 = a := heq
        apply hp
        linarith
    have hc := hs.comp hshift
    simpa only [Function.comp_def, slope_def_field, add_sub_cancel_left] using hc
  · rintro ⟨L, hL⟩
    rw [Metric.tendsto_nhds] at hL
    have hsQ : Tendsto (fun t : ℝ => (f (a + t) - f a) / t) (𝓝[≠] (0 : ℝ)) (𝓝 L) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hev := hL ε hε
      have hset : {h : ℝ | dist ((f (a + h ^ 3) - f a) / h ^ 3) L < ε}
          ∈ 𝓝[≠] (0 : ℝ) := hev
      obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhdsWithin_iff.mp hset
      have hev_abs : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), |t| < δ ^ 3 := by
        have hcont : Tendsto (fun t : ℝ => |t|) (𝓝 (0 : ℝ)) (𝓝 0) := by
          simpa using (continuous_abs.tendsto (0 : ℝ))
        exact (tendsto_nhdsWithin_of_tendsto_nhds hcont).eventually
          (eventually_lt_nhds (by positivity : (0 : ℝ) < δ ^ 3))
      have hmono3 : StrictMono (fun x : ℝ => x ^ 3) := Odd.strictMono_pow (by norm_num)
      filter_upwards [self_mem_nhdsWithin, hev_abs] with t ht hlt
      have ht0 : t ≠ 0 := ht
      obtain ⟨h, hh0'⟩ := cube_surjective t
      have hh : h ^ 3 = t := hh0'
      have hh0 : h ≠ 0 := by
        intro h0
        apply ht0
        rw [← hh, h0]
        norm_num
      have habs3 : |h| ^ 3 = |t| := by rw [← abs_pow, hh]
      have habs : |h| < δ := hmono3.lt_iff_lt.mp (by rw [habs3]; exact hlt)
      have hball : h ∈ Metric.ball (0 : ℝ) δ ∩ {0}ᶜ := by
        constructor
        · rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact habs
        · exact hh0
      have hmem := hδsub hball
      have hmem' : dist ((f (a + h ^ 3) - f a) / h ^ 3) L < ε := hmem
      rw [hh] at hmem'
      exact hmem'
    have hd : HasDerivAt f L a := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using hsQ
    exact hd.differentiableAt

end

end awesome_exams.ma117.midterm.y2019_fall.p2_4
