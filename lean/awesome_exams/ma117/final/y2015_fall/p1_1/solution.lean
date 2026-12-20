module

public import awesome_exams.ma117.final.y2015_fall.p1_1.statement

import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.Ring.Real

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2015_fall.p1_1

open Filter
open scoped Topology

public section

private lemma step_no_limit_zero :
    ¬ ∃ Lg : ℝ, Tendsto (fun x : ℝ => if x < 0 then (0 : ℝ) else 1) (𝓝[≠] (0 : ℝ)) (𝓝 Lg) := by
  rintro ⟨Lg, hLg⟩
  have hle_left : 𝓝[<] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_mono 0 (fun x (hx : x < 0) => ne_of_lt hx)
  have hle_right : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_mono 0 (fun x (hx : 0 < x) => ne_of_gt hx)
  have hleft_Lg : Tendsto (fun x : ℝ => if x < 0 then (0 : ℝ) else 1) (𝓝[<] (0 : ℝ)) (𝓝 Lg) :=
    hLg.mono_left hle_left
  have hright_Lg : Tendsto (fun x : ℝ => if x < 0 then (0 : ℝ) else 1) (𝓝[>] (0 : ℝ)) (𝓝 Lg) :=
    hLg.mono_left hle_right
  have hleft_zero : Tendsto (fun x : ℝ => if x < 0 then (0 : ℝ) else 1) (𝓝[<] (0 : ℝ)) (𝓝 0) := by
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp [show x < 0 from hx]
  have hright_one : Tendsto (fun x : ℝ => if x < 0 then (0 : ℝ) else 1) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp [not_lt_of_gt (show 0 < x from hx)]
  have h0 : Lg = 0 := tendsto_nhds_unique hleft_Lg hleft_zero
  have h1 : Lg = 1 := tendsto_nhds_unique hright_Lg hright_one
  linarith

theorem p1_1 : p1_1_stmt := by
  refine ⟨?_, ?_, ?_⟩
  · intro f g x₀ Lf hf hg hfg
    rcases hfg with ⟨L, hL⟩
    apply hg
    refine ⟨L - Lf, ?_⟩
    have hsub : Tendsto (fun x : ℝ => (f x + g x) - f x) (𝓝[≠] x₀) (𝓝 (L - Lf)) :=
      hL.sub hf
    refine hsub.congr fun x => ?_
    ring
  · intro hA
    let f : ℝ → ℝ := fun _ => 0
    let g : ℝ → ℝ := fun x => if x < 0 then (0 : ℝ) else 1
    have hno : ¬ ∃ L : ℝ, Tendsto (fun x : ℝ => f x * g x) (𝓝[≠] (0 : ℝ)) (𝓝 L) :=
      hA f g 0 0 tendsto_const_nhds step_no_limit_zero
    apply hno
    refine ⟨0, ?_⟩
    simp [f]
  · intro hB
    let f : ℝ → ℝ := fun _ => 1
    let g : ℝ → ℝ := fun x => if x < 0 then (0 : ℝ) else 1
    have hex : ∃ L : ℝ, Tendsto (fun x : ℝ => f x * g x) (𝓝[≠] (0 : ℝ)) (𝓝 L) :=
      hB f g 0 1 tendsto_const_nhds step_no_limit_zero
    apply step_no_limit_zero
    simpa [f] using hex

end

end awesome_exams.ma117.final.y2015_fall.p1_1
