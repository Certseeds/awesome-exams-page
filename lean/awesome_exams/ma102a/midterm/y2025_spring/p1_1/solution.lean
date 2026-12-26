module

public import awesome_exams.ma102a.midterm.y2025_spring.p1_1.statement
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.midterm.y2025_spring.p1_1

public section

open Filter Topology

private lemma isOpen_disk : IsOpen E := by
  unfold E
  exact isOpen_lt (by fun_prop) continuous_const

private lemma isClosed_diskCl : IsClosed {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} :=
  isClosed_le (by fun_prop) continuous_const

private lemma sq_lt_one_of_mem_unit {z : ℝ × ℝ} (hz : z.1 ^ 2 + z.2 ^ 2 ≤ 1)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) : (c * z.1) ^ 2 + (c * z.2) ^ 2 < 1 := by
  have h1 : 0 < c + 1 := by linarith
  have h2 : 0 < 1 - c := by linarith
  have hcsq : c ^ 2 < 1 := by nlinarith [mul_pos h1 h2]
  have hmul : (c * z.1) ^ 2 + (c * z.2) ^ 2 = c ^ 2 * (z.1 ^ 2 + z.2 ^ 2) := by ring
  have hbound := mul_le_mul_of_nonneg_left hz (sq_nonneg c)
  nlinarith [hmul, hbound, hcsq]

private lemma mem_closure_diskCl {z : ℝ × ℝ} (hz : z.1 ^ 2 + z.2 ^ 2 ≤ 1) :
    z ∈ closure E := by
  let u : ℕ → ℝ × ℝ := fun n =>
    ((1 - 1 / ((n : ℝ) + 1)) * z.1, (1 - 1 / ((n : ℝ) + 1)) * z.2)
  have hc_bounds : ∀ n : ℕ, 0 ≤ 1 - 1 / ((n : ℝ) + 1) ∧ 1 - 1 / ((n : ℝ) + 1) < 1 := by
    intro n
    have hge : (1 : ℝ) ≤ (n : ℝ) + 1 := by
      have := Nat.cast_nonneg (α := ℝ) n
      linarith
    have hinv : 1 / ((n : ℝ) + 1) ≤ 1 := by
      simpa using one_div_le_one_div_of_le zero_lt_one hge
    have hinv0 : 0 < 1 / ((n : ℝ) + 1) := by positivity
    constructor <;> linarith
  have huE : ∀ n : ℕ, u n ∈ E := by
    intro n
    change ((1 - 1 / ((n : ℝ) + 1)) * z.1) ^ 2 + ((1 - 1 / ((n : ℝ) + 1)) * z.2) ^ 2 < 1
    exact sq_lt_one_of_mem_unit hz (hc_bounds n).1 (hc_bounds n).2
  have hcT : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) :
      Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 - 0)))
  have huT : Tendsto u atTop (𝓝 z) := by
    apply (Prod.tendsto_iff u z).mpr
    constructor
    · change Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 1)) * z.1) atTop (𝓝 z.1)
      simpa using hcT.mul_const z.1
    · change Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 1)) * z.2) atTop (𝓝 z.2)
      simpa using hcT.mul_const z.2
  exact mem_closure_of_tendsto huT (Eventually.of_forall huE)

private lemma closure_disk_eq : closure E = {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} := by
  apply le_antisymm
  · apply closure_minimal _ isClosed_diskCl
    intro p hp
    have hp' : p.1 ^ 2 + p.2 ^ 2 < 1 := hp
    exact le_of_lt hp'
  · intro z hz
    exact mem_closure_diskCl hz

private lemma mem_derived_diskCl {z : ℝ × ℝ} (hz : z.1 ^ 2 + z.2 ^ 2 ≤ 1) :
    z ∈ derivedSet E := by
  rw [mem_derivedSet, accPt_iff_nhds]
  intro U hU
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  by_cases h0 : z.1 ^ 2 + z.2 ^ 2 = 0
  · have hz1 : z.1 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
    have hz2 : z.2 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
    let t : ℝ := min (r / 2) (1 / 2)
    have ht0 : 0 < t := lt_min (by linarith) (by norm_num)
    have ht_half : t ≤ 1 / 2 := min_le_right _ _
    have ht_r : t < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hyU : (t, 0) ∈ U := by
      apply hball
      rw [Metric.mem_ball, Prod.dist_eq, hz1, hz2]
      apply max_lt_iff.mpr
      constructor
      · simpa [Real.dist_eq, abs_of_pos ht0] using ht_r
      · simpa using hr
    refine ⟨(t, 0), ⟨hyU, ?_⟩, ?_⟩
    · change t ^ 2 + (0 : ℝ) ^ 2 < 1
      have ht1 : 0 < 1 - t := by linarith
      nlinarith [sq_nonneg t, mul_pos ht0 ht1]
    · intro heq
      have hfst := congrArg Prod.fst heq
      simp [hz1] at hfst
      linarith
  · let M : ℝ := |z.1| + |z.2| + 1
    have hM : 0 < M := by dsimp [M]; positivity
    let s : ℝ := min (1 / 2) (r / (2 * M))
    have hs0 : 0 < s := lt_min (by norm_num) (by positivity)
    have hs_half : s ≤ 1 / 2 := min_le_left _ _
    have hsM : s * M < r := by
      have h1 : s * M ≤ (r / (2 * M)) * M :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hM)
      have h2 : (r / (2 * M)) * M = r / 2 := by
        field_simp
      rw [h2] at h1
      linarith
    have hsub1 : (1 - s) * z.1 - z.1 = -(s * z.1) := by ring
    have hsub2 : (1 - s) * z.2 - z.2 = -(s * z.2) := by ring
    have hyU : ((1 - s) * z.1, (1 - s) * z.2) ∈ U := by
      apply hball
      rw [Metric.mem_ball, Prod.dist_eq]
      apply max_lt_iff.mpr
      have hM1 : |z.1| ≤ M := by dsimp [M]; linarith [abs_nonneg z.2]
      have hM2 : |z.2| ≤ M := by dsimp [M]; linarith [abs_nonneg z.1]
      constructor
      · rw [Real.dist_eq, hsub1, abs_neg, abs_mul, abs_of_pos hs0]
        have := mul_le_mul_of_nonneg_left hM1 (le_of_lt hs0)
        linarith
      · rw [Real.dist_eq, hsub2, abs_neg, abs_mul, abs_of_pos hs0]
        have := mul_le_mul_of_nonneg_left hM2 (le_of_lt hs0)
        linarith
    refine ⟨((1 - s) * z.1, (1 - s) * z.2), ⟨hyU, ?_⟩, ?_⟩
    · exact sq_lt_one_of_mem_unit hz (by linarith) (by linarith)
    · intro heq
      have hzx : (1 - s) * z.1 = z.1 := congrArg Prod.fst heq
      have hzy : (1 - s) * z.2 = z.2 := congrArg Prod.snd heq
      have hzx' : s * z.1 = 0 := by linear_combination -hzx
      have hzy' : s * z.2 = 0 := by linear_combination -hzy
      have hz1' : z.1 = 0 := (mul_eq_zero.mp hzx').resolve_left (ne_of_gt hs0)
      have hz2' : z.2 = 0 := (mul_eq_zero.mp hzy').resolve_left (ne_of_gt hs0)
      simp [hz1', hz2'] at h0

private lemma derivedSet_disk_eq : derivedSet E = {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} := by
  apply le_antisymm
  · rw [← closure_disk_eq]
    exact derivedSet_subset_closure E
  · intro z hz
    exact mem_derived_diskCl hz

theorem p1_1 : p1_1_stmt := by
  have hInt : interior E = E := isOpen_disk.interior_eq
  have hDer := derivedSet_disk_eq
  have hClo := closure_disk_eq
  refine ⟨hInt, hDer, hClo, ?_⟩
  rw [← closure_sdiff_interior, hClo, hInt]
  ext p
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq]
  change ((p.1 ^ 2 + p.2 ^ 2 ≤ 1) ∧ ¬p.1 ^ 2 + p.2 ^ 2 < 1) ↔ p.1 ^ 2 + p.2 ^ 2 = 1
  constructor
  · intro h
    exact le_antisymm h.1 (not_lt.mp h.2)
  · intro h
    refine ⟨le_of_eq h, ?_⟩
    rw [h]
    exact lt_irrefl 1

end

end awesome_exams.ma102a.midterm.y2025_spring.p1_1
