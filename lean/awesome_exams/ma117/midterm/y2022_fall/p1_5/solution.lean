module

public import awesome_exams.ma117.midterm.y2022_fall.p1_5.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2022_fall.p1_5

open Filter Topology MeasureTheory

public section

private lemma not_tendsto_of_right_left_ne {g : ℝ → ℝ} {L1 L2 : ℝ}
    (hR : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 L2))
    (hL : Tendsto g (𝓝[<] (0 : ℝ)) (𝓝 L1))
    (hne : L1 ≠ L2) : ¬ ∃ L, Tendsto g (𝓝[≠] (0 : ℝ)) (𝓝 L) := by
  rintro ⟨L, h⟩
  have hr : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 L) := h.mono_left (nhdsGT_le_nhdsNE (0 : ℝ))
  have hl : Tendsto g (𝓝[<] (0 : ℝ)) (𝓝 L) := h.mono_left (nhdsLT_le_nhdsNE (0 : ℝ))
  have hRne : NeBot (𝓝[>] (0 : ℝ)) :=
    nhdsGT_neBot_of_exists_gt (a := (0 : ℝ)) ⟨1, by norm_num⟩
  have hLne : NeBot (𝓝[<] (0 : ℝ)) :=
    nhdsLT_neBot_of_exists_lt (a := (0 : ℝ)) ⟨-1, by norm_num⟩
  have hL2 : L = L2 := tendsto_nhds_unique hr hR
  have hL1 : L = L1 := tendsto_nhds_unique hl hL
  exact hne (hL1.symm.trans hL2)

theorem p1_5 : p1_5_stmt := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    rcases hf with ⟨L1, L2, hL, hR, hne⟩
    refine ⟨L2, ?_⟩
    have hsq : Tendsto (fun x : ℝ => x ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have hcont : ContinuousAt (fun x : ℝ => x ^ 2) (0 : ℝ) := by
          have h := (continuous_id.pow 2).continuousAt (x := (0 : ℝ))
          convert h using 1
          funext x; simp
        have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
        simpa using h
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact sq_pos_of_ne_zero hx
    have hcomp := hR.comp hsq
    simpa [Function.comp_def] using hcomp
  · refine ⟨0, 1, ?_, ?_, by norm_num⟩
    · have heq : f15 =ᶠ[𝓝[<] (0 : ℝ)] fun _ => (0 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        have hx0 : x < 0 := Set.mem_Iio.mp hx
        have hnot : ¬ 0 < x := by linarith
        simp [f15, hnot]
      exact Filter.Tendsto.congr' heq.symm tendsto_const_nhds
    · have heq : f15 =ᶠ[𝓝[>] (0 : ℝ)] fun _ => (1 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        have hx0 : 0 < x := Set.mem_Ioi.mp hx
        simp [f15, hx0]
      exact Filter.Tendsto.congr' heq.symm tendsto_const_nhds
  · refine not_tendsto_of_right_left_ne (g := fun x : ℝ => (f15 x) ^ 2)
      (L1 := 0) (L2 := 1) ?_ ?_ (by norm_num)
    · have heq : (fun x : ℝ => (f15 x) ^ 2) =ᶠ[𝓝[>] (0 : ℝ)] fun _ => (1 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        have hx0 : 0 < x := Set.mem_Ioi.mp hx
        simp [f15, hx0]
      exact Filter.Tendsto.congr' heq.symm tendsto_const_nhds
    · have heq : (fun x : ℝ => (f15 x) ^ 2) =ᶠ[𝓝[<] (0 : ℝ)] fun _ => (0 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        have hx0 : x < 0 := Set.mem_Iio.mp hx
        have hnot : ¬ 0 < x := by linarith
        simp [f15, hnot]
      exact Filter.Tendsto.congr' heq.symm tendsto_const_nhds
  · refine not_tendsto_of_right_left_ne (g := fun x : ℝ => f15 (x ^ 3))
      (L1 := 0) (L2 := 1) ?_ ?_ (by norm_num)
    · have heq : (fun x : ℝ => f15 (x ^ 3)) =ᶠ[𝓝[>] (0 : ℝ)] fun _ => (1 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        have hx0 : 0 < x := Set.mem_Ioi.mp hx
        have hx3 : 0 < x ^ 3 := pow_pos hx0 3
        simp [f15, hx3]
      exact Filter.Tendsto.congr' heq.symm tendsto_const_nhds
    · have heq : (fun x : ℝ => f15 (x ^ 3)) =ᶠ[𝓝[<] (0 : ℝ)] fun _ => (0 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        have hx0 : x < 0 := Set.mem_Iio.mp hx
        have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero (ne_of_lt hx0)
        have hx3 : x ^ 3 < 0 := by
          have h : x ^ 3 = x * x ^ 2 := by ring
          rw [h]
          exact mul_neg_of_neg_of_pos hx0 hx2
        have hnot : ¬ 0 < x ^ 3 := by linarith
        simp [f15, hnot]
      exact Filter.Tendsto.congr' heq.symm tendsto_const_nhds
  · refine not_tendsto_of_right_left_ne (g := fun x : ℝ => f15 x - f15 (-x))
      (L1 := -1) (L2 := 1) ?_ ?_ (by norm_num)
    · have heq : (fun x : ℝ => f15 x - f15 (-x)) =ᶠ[𝓝[>] (0 : ℝ)] fun _ => (1 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        have hx0 : 0 < x := Set.mem_Ioi.mp hx
        have hneg : ¬ 0 < -x := by linarith
        simp [f15, hx0, hneg]
      exact Filter.Tendsto.congr' heq.symm tendsto_const_nhds
    · have heq : (fun x : ℝ => f15 x - f15 (-x)) =ᶠ[𝓝[<] (0 : ℝ)]
          fun _ => (-1 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        have hx0 : x < 0 := Set.mem_Iio.mp hx
        have hnot : ¬ 0 < x := by linarith
        have hneg : 0 < -x := by linarith
        simp [f15, hnot, hneg]
      exact Filter.Tendsto.congr' heq.symm tendsto_const_nhds

end

end awesome_exams.ma117.midterm.y2022_fall.p1_5
