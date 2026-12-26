module

public import awesome_exams.ma127.midterm.y2024_spring.p1_4.statement
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2024_spring.p1_4

open Filter
open scoped Topology

@[expose] public section

private lemma conditional_of_tendsto {f : ℕ → ℝ} {l : ℝ}
    (h : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, f i) atTop (𝓝 l)) :
    Summable f (SummationFilter.conditional ℕ) := by
  refine ⟨l, ?_⟩
  rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
  simpa [Function.comp_def] using h

private lemma conditional_of_unconditional {f : ℕ → ℝ} (h : Summable f) :
    Summable f (SummationFilter.conditional ℕ) := by
  refine Summable.mono_filter (f := f)
    (L₁ := SummationFilter.conditional ℕ)
    (L₂ := SummationFilter.unconditional ℕ) h ?_
  simpa using (SummationFilter.le_atTop : (SummationFilter.conditional ℕ).filter ≤ atTop)

private lemma sin_term_summable {p : ℝ} (hp : 0 < p) :
    Summable (fun n : ℕ =>
      |Real.sin (((n + 1 : ℕ) : ℝ))| ^ p / (((n + 1 : ℕ) : ℝ) ^ 2)) := by
  have hser : Summable (fun n : ℕ => 1 / (((n : ℝ) + 1) ^ 2)) := by
    have h := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).mpr
      ((Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num))
    simpa [Nat.cast_add, Nat.cast_one] using h
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hser
  have harg : (((n + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 := by push_cast; ring
  rw [harg]
  have hbase0 : 0 ≤ |Real.sin ((n : ℝ) + 1)| := abs_nonneg _
  have hbase1 : |Real.sin ((n : ℝ) + 1)| ≤ 1 := Real.abs_sin_le_one _
  have hrpow : |Real.sin ((n : ℝ) + 1)| ^ p ≤ 1 :=
    Real.rpow_le_one hbase0 hbase1 hp.le
  have hden : 0 < ((n : ℝ) + 1) ^ 2 := by positivity
  have h := div_le_div_of_nonneg_right hrpow hden.le
  simpa using h

private lemma alt_term_conditional :
    Summable (fun n : ℕ => (-1 : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ))
      (SummationFilter.conditional ℕ) := by
  let b : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hb_antitone : Antitone b := by
    apply antitone_nat_of_succ_le
    intro n
    dsimp [b]
    have hpos : (0 : ℝ) < ((n : ℝ) + 1) := by positivity
    have hle : (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) + 1 := by
      push_cast
      linarith
    exact one_div_le_one_div_of_le hpos hle
  have hb_zero : Tendsto b atTop (𝓝 (0 : ℝ)) := by
    dsimp [b]
    exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨l, hl⟩ := hb_antitone.tendsto_alternating_series_of_tendsto_zero hb_zero
  have hfun : (fun n : ℕ => (-1 : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) =
      fun n : ℕ => - ((-1 : ℝ) ^ n * b n) := by
    funext n
    dsimp [b]
    rw [pow_succ]
    push_cast
    ring
  apply conditional_of_tendsto (l := -l)
  have hpartial : (fun N : ℕ => ∑ i ∈ Finset.range N,
        (-1 : ℝ) ^ (i + 1) / ((i + 1 : ℕ) : ℝ)) =
      fun N : ℕ => -(∑ i ∈ Finset.range N, (-1 : ℝ) ^ i * b i) := by
    funext N
    rw [hfun, ← Finset.sum_neg_distrib]
  rw [hpartial]
  simpa using hl.neg

private lemma term14_eq_parts (p : ℝ) (n : ℕ) :
    term14 p n =
      |Real.sin (((n + 1 : ℕ) : ℝ))| ^ p / (((n + 1 : ℕ) : ℝ) ^ 2) +
        (-1 : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := rfl

private lemma series14_converges {p : ℝ} (hp : 0 < p) : series14 p := by
  unfold series14
  have h1 : Summable (fun n : ℕ =>
        |Real.sin (((n + 1 : ℕ) : ℝ))| ^ p / (((n + 1 : ℕ) : ℝ) ^ 2))
      (SummationFilter.conditional ℕ) :=
    conditional_of_unconditional (sin_term_summable hp)
  have h2 := alt_term_conditional
  have hsum := h1.add h2
  refine hsum.congr ?_
  intro n
  exact (term14_eq_parts p n).symm

private lemma term14_odd_lower (p : ℝ) (k : ℕ) :
    (1 : ℝ) / (2 * (k : ℝ) + 2) ≤ |term14 p (2 * k + 1)| := by
  unfold term14
  have hsign : (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 := by
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]
    norm_num
  have hcast : (((2 * k + 1 + 1 : ℕ)) : ℝ) = 2 * (k : ℝ) + 2 := by
    push_cast
    ring
  rw [hsign, hcast]
  have hden : 0 < 2 * (k : ℝ) + 2 := by positivity
  have hA : 0 ≤ |Real.sin (2 * (k : ℝ) + 2)| ^ p / (2 * (k : ℝ) + 2) ^ 2 := by
    exact div_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (by positivity)
  have hB : 0 ≤ 1 / (2 * (k : ℝ) + 2) := by positivity
  have hterm_nonneg : 0 ≤ |Real.sin (2 * (k : ℝ) + 2)| ^ p / (2 * (k : ℝ) + 2) ^ 2 +
      1 / (2 * (k : ℝ) + 2) := by linarith
  rw [abs_of_nonneg hterm_nonneg]
  linarith

private lemma absSeries14_not {p : ℝ} (_hp : 0 < p) : ¬ absSeries14 p := by
  intro hs
  unfold absSeries14 at hs
  have hodd : Summable (fun k : ℕ => |term14 p (2 * k + 1)|) := by
    have hi : Function.Injective (fun k : ℕ => 2 * k + 1) := by
      intro a b h
      dsimp at h
      omega
    exact hs.comp_injective hi
  have hlow_summ : Summable (fun k : ℕ => (1 : ℝ) / (2 * (k : ℝ) + 2)) :=
    Summable.of_nonneg_of_le (fun k => by positivity)
      (fun k => term14_odd_lower p k) hodd
  have hscaled := hlow_summ.mul_left 2
  have hshift : Summable (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
    refine hscaled.congr ?_
    intro k
    have hpos : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hpos]
  have hharm : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ)) :=
    (summable_nat_add_iff (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)) 1).mp hshift
  exact Real.not_summable_one_div_natCast hharm

theorem p1_4 : p1_4_stmt := by
  intro p hp
  exact ⟨series14_converges hp, absSeries14_not hp⟩

end

end awesome_exams.ma127.midterm.y2024_spring.p1_4
