module

public import awesome_exams.ma127.final.y2022_spring.p1_4.statement
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2022_spring.p1_4

open Filter
open scoped Topology

public section

private lemma summable_conditional_of_tendsto {f : ℕ → ℝ} {l : ℝ}
    (h : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, f i) atTop (𝓝 l)) :
    Summable f (SummationFilter.conditional ℕ) := by
  refine ⟨l, ?_⟩
  rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
  simpa [Function.comp_def] using h

private lemma tendsto_partial_of_summable_conditional {f : ℕ → ℝ}
    (hf : Summable f (SummationFilter.conditional ℕ)) :
    ∃ l : ℝ, Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, f i) atTop (𝓝 l) := by
  obtain ⟨l, hl⟩ := hf
  refine ⟨l, ?_⟩
  unfold HasSum at hl
  rw [SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff] at hl
  simpa [Function.comp_def] using hl

private lemma summable_to_conditional {f : ℕ → ℝ} (hf : Summable f) :
    Summable f (SummationFilter.conditional ℕ) := by
  refine Summable.mono_filter (L₁ := SummationFilter.conditional ℕ)
    (L₂ := SummationFilter.unconditional ℕ) hf ?_
  simpa using (SummationFilter.le_atTop : (SummationFilter.conditional ℕ).filter ≤ atTop)

private noncomputable def uTerm (a : ℝ) (n : ℕ) : ℝ :=
  Real.sin (a * (n + 1 : ℝ)) / (n + 1 : ℝ) ^ 2

private noncomputable def vTerm (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ (n + 1) / ((n + 1 : ℝ) + 1)

private lemma abs_uTerm_le (a : ℝ) (n : ℕ) :
    |uTerm a n| ≤ 1 / (n + 1 : ℝ) ^ 2 := by
  unfold uTerm
  rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ) ^ 2)]
  have hsin := Real.abs_sin_le_one (a * (n + 1 : ℝ))
  exact div_le_div_of_nonneg_right hsin (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ) ^ 2)

private lemma abs_vTerm_eq (n : ℕ) :
    |vTerm n| = 1 / ((n + 1 : ℝ) + 1) := by
  unfold vTerm
  rw [abs_div, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ) + 1)]
  norm_num

private lemma summable_u_cond (a : ℝ) :
    Summable (fun n : ℕ => uTerm a n) (SummationFilter.conditional ℕ) := by
  have hg : Summable (fun n : ℕ => 1 / (n + 1 : ℝ) ^ 2) := by
    have h := (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num : (1 : ℝ) < 2)
    convert h using 1
    funext n
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
    rw [Real.rpow_two]
  have hbound : ∀ n : ℕ, ‖uTerm a n‖ ≤ 1 / (n + 1 : ℝ) ^ 2 := by
    intro n
    rw [Real.norm_eq_abs]
    exact abs_uTerm_le a n
  exact summable_to_conditional (Summable.of_norm_bounded hg hbound)

private lemma antitone_vden :
    Antitone (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) := by
  intro a b hab
  have ha : (0 : ℝ) < (a : ℝ) + 2 := by positivity
  have hle : (a : ℝ) + 2 ≤ (b : ℝ) + 2 := by
    have h := Nat.add_le_add_right hab 2
    exact_mod_cast h
  exact one_div_le_one_div_of_le ha hle

private lemma tendsto_vden :
    Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
    (tendsto_add_atTop_nat 1 : Tendsto (fun n : ℕ => n + 1) atTop atTop)
  convert h using 1
  funext n
  congr 1
  push_cast
  ring

private lemma summable_v_cond :
    Summable (fun n : ℕ => vTerm n) (SummationFilter.conditional ℕ) := by
  obtain ⟨l, hl⟩ :=
    Antitone.tendsto_alternating_series_of_tendsto_zero antitone_vden tendsto_vden
  have hsum : Tendsto
      (fun n : ℕ => ∑ i ∈ Finset.range n, vTerm i) atTop (𝓝 (-l)) := by
    have h := hl.neg
    convert h using 1
    funext n
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold vTerm
    rw [pow_succ]
    ring
  exact summable_conditional_of_tendsto hsum

private lemma sum_telescope (n : ℕ) :
    ∑ i ∈ Finset.range n, ((1 : ℝ) / ((i : ℝ) + 1) - (1 : ℝ) / ((i : ℝ) + 2)) =
      1 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp [h1, h2]
      ring

private lemma sum_C_le_two (n : ℕ) :
    ∑ i ∈ Finset.range n, (1 : ℝ) / (i + 1 : ℝ) ^ 2 ≤ 2 := by
  have hterm : ∀ i ∈ Finset.range n,
      (1 : ℝ) / (i + 1 : ℝ) ^ 2 ≤
        2 * ((1 : ℝ) / ((i : ℝ) + 1) - (1 : ℝ) / ((i : ℝ) + 2)) := by
    intro i _
    have hpos1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hpos2 : (0 : ℝ) < (i : ℝ) + 2 := by positivity
    have hrewrite : 2 * ((1 : ℝ) / ((i : ℝ) + 1) - (1 : ℝ) / ((i : ℝ) + 2)) *
        ((i : ℝ) + 1) ^ 2 = 2 * ((i : ℝ) + 1) / ((i : ℝ) + 2) := by
      field_simp [hpos1.ne', hpos2.ne']
      ring
    have hcast : (i + 1 : ℝ) ^ 2 = ((i : ℝ) + 1) ^ 2 := rfl
    have hle : (1 : ℝ) / ((i : ℝ) + 1) ^ 2 ≤
        2 * ((1 : ℝ) / ((i : ℝ) + 1) - (1 : ℝ) / ((i : ℝ) + 2)) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((i : ℝ) + 1) ^ 2), hrewrite]
      rw [le_div_iff₀ hpos2]
      nlinarith
    rwa [hcast]
  calc
    ∑ i ∈ Finset.range n, (1 : ℝ) / (i + 1 : ℝ) ^ 2
        ≤ ∑ i ∈ Finset.range n,
            2 * ((1 : ℝ) / ((i : ℝ) + 1) - (1 : ℝ) / ((i : ℝ) + 2)) :=
          Finset.sum_le_sum hterm
    _ = 2 * ∑ i ∈ Finset.range n,
            ((1 : ℝ) / ((i : ℝ) + 1) - (1 : ℝ) / ((i : ℝ) + 2)) := by
          rw [Finset.mul_sum]
    _ = 2 * (1 - 1 / ((n : ℝ) + 1)) := by rw [sum_telescope]
    _ ≤ 2 := by
          have h : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
          nlinarith

private lemma abs_seriesTerm_lower (a : ℝ) (n : ℕ) :
    1 / ((n + 1 : ℝ) + 1) - 1 / (n + 1 : ℝ) ^ 2 ≤ |seriesTerm a n| := by
  have htri : |vTerm n| - |uTerm a n| ≤ |vTerm n + uTerm a n| := by
    have h := abs_sub_abs_le_abs_sub (vTerm n) (-(uTerm a n))
    have hsum : vTerm n - (-(uTerm a n)) = vTerm n + uTerm a n := by ring
    rwa [hsum, abs_neg] at h
  have hsum_abs : seriesTerm a n = uTerm a n + vTerm n := by
    unfold seriesTerm uTerm vTerm
    ring
  have hv := abs_vTerm_eq n
  have hu := abs_uTerm_le a n
  calc
    1 / ((n + 1 : ℝ) + 1) - 1 / (n + 1 : ℝ) ^ 2
        = |vTerm n| - 1 / (n + 1 : ℝ) ^ 2 := by rw [hv]
    _ ≤ |vTerm n| - |uTerm a n| := by linarith
    _ ≤ |vTerm n + uTerm a n| := htri
    _ = |seriesTerm a n| := by
          rw [hsum_abs, add_comm (vTerm n) (uTerm a n)]

theorem p1_4 : p1_4_stmt := by
  intro a
  constructor
  · have hu := summable_u_cond a
    have hv := summable_v_cond
    have hsum := hu.add hv
    refine hsum.congr ?_
    intro n
    unfold seriesTerm uTerm vTerm
    rfl
  · intro habs
    obtain ⟨l, hl⟩ := tendsto_partial_of_summable_conditional habs
    have hlower : ∀ n : ℕ,
        (1 / 2 : ℝ) * (∑ i ∈ Finset.range n, (1 : ℝ) / (i + 1 : ℝ)) - 2 ≤
          ∑ i ∈ Finset.range n, |seriesTerm a i| := by
      intro n
      have hsum_le : ∑ i ∈ Finset.range n, |seriesTerm a i| ≥
          ∑ i ∈ Finset.range n,
            ((1 : ℝ) / ((i + 1 : ℝ) + 1) - 1 / (i + 1 : ℝ) ^ 2) :=
        Finset.sum_le_sum fun i _ => abs_seriesTerm_lower a i
      have hsub : ∑ i ∈ Finset.range n,
          ((1 : ℝ) / ((i + 1 : ℝ) + 1) - 1 / (i + 1 : ℝ) ^ 2) =
          (∑ i ∈ Finset.range n, (1 : ℝ) / ((i + 1 : ℝ) + 1)) -
            ∑ i ∈ Finset.range n, 1 / (i + 1 : ℝ) ^ 2 := by
        rw [Finset.sum_sub_distrib]
      have hhalf : (1 / 2 : ℝ) * (∑ i ∈ Finset.range n, (1 : ℝ) / (i + 1 : ℝ)) ≤
          ∑ i ∈ Finset.range n, (1 : ℝ) / ((i + 1 : ℝ) + 1) := by
        calc
          (1 / 2 : ℝ) * ∑ i ∈ Finset.range n, (1 : ℝ) / (i + 1 : ℝ)
              = ∑ i ∈ Finset.range n, (1 / 2 : ℝ) * (1 / (i + 1 : ℝ)) := by
                rw [Finset.mul_sum]
          _ ≤ ∑ i ∈ Finset.range n, (1 : ℝ) / ((i + 1 : ℝ) + 1) := by
                apply Finset.sum_le_sum
                intro i _
                have hpos1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
                have hpos2 : (0 : ℝ) < (i : ℝ) + 2 := by positivity
                have hcast1 : (i + 1 : ℝ) = (i : ℝ) + 1 := by ring
                have hcast2 : (i + 1 : ℝ) + 1 = (i : ℝ) + 2 := by ring
                rw [hcast1, hcast2]
                have hrew : (1 / 2 : ℝ) * (1 / ((i : ℝ) + 1)) =
                    1 / (2 * ((i : ℝ) + 1)) := by
                  field_simp
                rw [hrew]
                exact one_div_le_one_div_of_le hpos2 (by nlinarith)
      have hC := sum_C_le_two n
      linarith
    have hharm : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (1 : ℝ) / (i + 1 : ℝ))
        atTop atTop := by
      simpa using Real.tendsto_sum_range_one_div_nat_succ_atTop
    have hlowTend : Tendsto
        (fun n : ℕ => (1 / 2 : ℝ) * (∑ i ∈ Finset.range n, (1 : ℝ) / (i + 1 : ℝ)) - 2)
        atTop atTop := by
      have hmul := hharm.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      have hshift := Filter.tendsto_atTop_add_const_right atTop (-(2 : ℝ)) hmul
      simpa [sub_eq_add_neg, one_div] using hshift
    have habsTend : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, |seriesTerm a i|)
        atTop atTop := tendsto_atTop_mono hlower hlowTend
    exact (not_tendsto_nhds_of_tendsto_atTop habsTend l) hl

end

end awesome_exams.ma127.final.y2022_spring.p1_4
