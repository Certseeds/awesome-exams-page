module

public import awesome_exams.ma117.final.y2023_fall.p6.statement
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2023_fall.p6

open Filter
open scoped Topology

public section

theorem p6_1 : p6_1_stmt := by
  have hsum : ∀ x : ℝ,
      (∑ i ∈ Finset.range (2 + 1), x ^ i / (i.factorial : ℝ)) = 1 + x + x ^ 2 / 2 := by
    intro x
    simp [Finset.sum_range_succ, Nat.factorial]
  have hlittle : (fun x : ℝ => Real.exp x - (1 + x + x ^ 2 / 2)) =o[𝓝 (0 : ℝ)] fun x => x ^ 2 := by
    have h := Real.exp_sub_sum_range_succ_isLittleO_pow 2
    convert h using 1
    funext x
    rw [hsum x]
  have htend0 : Tendsto (fun x : ℝ => (Real.exp x - (1 + x + x ^ 2 / 2)) / x ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    hlittle.tendsto_div_nhds_zero.mono_left nhdsWithin_le_nhds
  have hadd := htend0.add_const (1 / 2 : ℝ)
  have hadd' : Tendsto (fun x : ℝ => (Real.exp x - (1 + x + x ^ 2 / 2)) / x ^ 2 + 1 / 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (1 / 2 : ℝ)) := by
    simpa using hadd
  refine hadd'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  unfold expr6_1
  have hx' : x ≠ 0 := hx
  field_simp [hx']
  ring

theorem p6_2 : p6_2_stmt := by
  let f : ℝ → ℝ := fun u => u - Real.log (1 + u)
  let g : ℝ → ℝ := fun u => u ^ 2
  let f' : ℝ → ℝ := fun u => u / (1 + u)
  let g' : ℝ → ℝ := fun u => 2 * u
  have hff' : ∀ᶠ u in 𝓝[>] (0 : ℝ), HasDerivAt f (f' u) u := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu0 : 0 < u := hu
    have h1u : (1 + u) ≠ 0 := by linarith
    have hinner : HasDerivAt (fun y : ℝ => 1 + y) 1 u := by
      simpa using (hasDerivAt_id' u).const_add 1
    have hlog : HasDerivAt (fun y : ℝ => Real.log (1 + y)) ((1 + u)⁻¹) u := by
      have h := (Real.hasDerivAt_log h1u).comp u hinner
      convert h using 1
      · funext y; simp
      · simp
    have hsub := (hasDerivAt_id' u).sub hlog
    convert hsub using 1
    · simp [f']
      field_simp [h1u]
      ring
  have hgg' : ∀ᶠ u in 𝓝[>] (0 : ℝ), HasDerivAt g (g' u) u := by
    filter_upwards with u
    have h := hasDerivAt_pow 2 u
    convert h using 1
    simp [g']
  have hg' : ∀ᶠ u in 𝓝[>] (0 : ℝ), g' u ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu0 : 0 < u := hu
    have : 0 < g' u := by
      simp [g']
      linarith
    exact ne_of_gt this
  have hfa : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hcont : ContinuousAt f 0 := by
      have hlin : ContinuousAt (fun u : ℝ => 1 + u) 0 := by fun_prop
      have hlogc : ContinuousAt (fun u : ℝ => Real.log (1 + u)) 0 :=
        hlin.log (by norm_num)
      have h := continuousAt_id.sub hlogc
      convert h using 1
      funext u
      simp [f]
    simpa [f] using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hga : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hcont : ContinuousAt g 0 := by
      dsimp [g]
      fun_prop
    simpa [g] using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hdiv : Tendsto (fun u : ℝ => f' u / g' u) (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2 : ℝ)) := by
    have hden : ContinuousAt (fun u : ℝ => 2 * (1 + u)) 0 := by fun_prop
    have hcont : ContinuousAt (fun u : ℝ => (1 : ℝ) / (2 * (1 + u))) 0 :=
      (continuousAt_const (y := (1 : ℝ))).div hden (by norm_num)
    have hlim : Tendsto (fun u : ℝ => (1 : ℝ) / (2 * (1 + u)))
        (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2 : ℝ)) := by
      have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using h
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu0 : 0 < u := hu
    have hu_ne : u ≠ 0 := ne_of_gt hu0
    have h1u : 1 + u ≠ 0 := by linarith
    simp [f', g']
    field_simp [hu_ne, h1u]
  have hT : Tendsto (fun u : ℝ => (u - Real.log (1 + u)) / u ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2 : ℝ)) := by
    have h := HasDerivAt.lhopital_zero_nhdsGT (a := (0 : ℝ)) (l := 𝓝 (1 / 2 : ℝ))
      (f := f) (g := g) (f' := f') (g' := g') hff' hgg' hg' hfa hga hdiv
    simpa [f, g] using h
  have hcomp := hT.comp tendsto_inv_atTop_nhdsGT_zero
  refine hcomp.congr' ?_
  filter_upwards [Filter.eventually_ne_atTop (0 : ℝ)] with r hr
  unfold expr6_2
  have hr' : r ≠ 0 := hr
  simp
  field_simp [hr']

theorem p6 : p6_stmt := ⟨p6_1, p6_2⟩

end

end awesome_exams.ma117.final.y2023_fall.p6
