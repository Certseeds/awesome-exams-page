module

public import awesome_exams.ma101a.midterm.y2023_fall.p7.statement
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Tactic.TypeStar
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.midterm.y2023_fall.p7

open Filter
open scoped Topology BigOperators

public section

/-! ### 辅助引理 -/

/-- 把 `∑ i ∈ range (2 * m), g i` 按相邻两项配对。 -/
private lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (g : ℕ → M) (m : ℕ) :
    (∑ i ∈ Finset.range (2 * m), g i)
      = ∑ j ∈ Finset.range m, (g (2 * j) + g (2 * j + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
      have h : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [h, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

/-- 把 `Icc 1 m` 上的求和改写为 `range m` 上的求和（指标从 `1` 开始）。 -/
private lemma sum_Icc_eq_sum_range (g : ℕ → ℝ) (m : ℕ) :
    (∑ k ∈ Finset.Icc 1 m, g k) = ∑ i ∈ Finset.range m, g (1 + i) := by
  rw [← Finset.Ico_succ_right_eq_Icc (a := 1) (b := m)]
  rw [Finset.sum_Ico_eq_sum_range]
  simp

/-- 同上，但把指标写成 `i + 1`。 -/
private lemma sum_Icc_eq_sum_range' (g : ℕ → ℝ) (m : ℕ) :
    (∑ j ∈ Finset.Icc 1 m, g j) = ∑ i ∈ Finset.range m, g (i + 1) := by
  rw [← Finset.Ico_succ_right_eq_Icc (a := 1) (b := m)]
  rw [Finset.sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

/-- 把 `Icc 1 (2 * m)` 上的求和按 `(2j-1, 2j)` 配对。 -/
private lemma sum_Icc_two_mul_eq (g : ℕ → ℝ) (m : ℕ) :
    (∑ k ∈ Finset.Icc 1 (2 * m), g k)
      = ∑ j ∈ Finset.Icc 1 m, (g (2 * j - 1) + g (2 * j)) := by
  rw [sum_Icc_eq_sum_range _ (2 * m), sum_Icc_eq_sum_range' _ m]
  rw [sum_range_two_mul (fun i => g (1 + i)) m]
  apply Finset.sum_congr rfl
  intro j hj
  have h1 : 1 + 2 * j = 2 * (j + 1) - 1 := by omega
  have h2 : 1 + (2 * j + 1) = 2 * (j + 1) := by omega
  rw [h1, h2]

/-- `avg f (n+1)` 按 `(2j-1, 2j)` 配对后的表达式。 -/
private lemma avg_succ_eq (f : ℝ → ℝ) (n : ℕ) :
    avg f (n + 1)
      = (∑ j ∈ Finset.Icc (1 : ℕ) ((2 : ℕ) ^ n),
          (f (((2 * j - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1))
            + f ((j : ℝ) / (2 : ℝ) ^ n)))
          / (2 * (2 : ℝ) ^ n) := by
  unfold avg
  rw [show (2 : ℕ) ^ (n + 1) = 2 * (2 : ℕ) ^ n by rw [pow_succ, mul_comm]]
  rw [sum_Icc_two_mul_eq (fun k : ℕ => f ((k : ℝ) / (2 : ℝ) ^ (n + 1))) ((2 : ℕ) ^ n)]
  rw [show (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n by rw [pow_succ, mul_comm]]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have h2 : ((2 * j : ℕ) : ℝ) / (2 * (2 : ℝ) ^ n) = (j : ℝ) / (2 : ℝ) ^ n := by
    push_cast
    rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [h2]

/-- 网格点 `k / 2^n`（`0 ≤ k ≤ 2^n`）落在 `[0, 1]` 内。 -/
private lemma grid_mem_Icc (n : ℕ) {k : ℕ} (hk2 : k ≤ (2 : ℕ) ^ n) :
    (k : ℝ) / (2 : ℝ) ^ n ∈ Set.Icc (0 : ℝ) 1 := by
  have hden : 0 < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  constructor
  · exact div_nonneg (Nat.cast_nonneg k) (le_of_lt hden)
  · apply div_le_one_of_le₀ _ (le_of_lt hden)
    have hcast : (k : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast hk2
    exact hcast

/-- 严格递增时，`avg f` 单调不增：把 `n+1` 层的相邻两项配对，较小的一项落在
`((2j-1)/2^{n+1}) < j/2^n`，故两项之和不超过 `2 f(j/2^n)`。 -/
private lemma avg_step_le_of_strictMonoOn {f : ℝ → ℝ}
    (hf : StrictMonoOn f (Set.Icc (0 : ℝ) 1)) (n : ℕ) :
    avg f (n + 1) ≤ avg f n := by
  let M : ℕ := (2 : ℕ) ^ n
  let A : ℕ → ℝ := fun j => f (((2 * j - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1))
  let B : ℕ → ℝ := fun j => f ((j : ℝ) / (2 : ℝ) ^ n)
  have hsum : (∑ j ∈ Finset.Icc 1 M, (A j + B j)) ≤ 2 * (∑ j ∈ Finset.Icc 1 M, B j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    rw [Finset.mem_Icc] at hj
    obtain ⟨hj1, hjM⟩ := hj
    have hx : ((2 * j - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) ∈ Set.Icc (0 : ℝ) 1 := by
      apply grid_mem_Icc (n + 1)
      have hpow : (2 : ℕ) ^ (n + 1) = 2 * (2 : ℕ) ^ n := by rw [pow_succ, mul_comm]
      omega
    have hy : (j : ℝ) / (2 : ℝ) ^ n ∈ Set.Icc (0 : ℝ) 1 := grid_mem_Icc n hjM
    have hxy : ((2 * j - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) < (j : ℝ) / (2 : ℝ) ^ n := by
      have hpowR : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by rw [pow_succ, mul_comm]
      rw [hpowR]
      have hden : 0 < 2 * (2 : ℝ) ^ n := by positivity
      have hjeq : (j : ℝ) / (2 : ℝ) ^ n = ((2 * j : ℕ) : ℝ) / (2 * (2 : ℝ) ^ n) := by
        push_cast
        exact (mul_div_mul_left (j : ℝ) ((2 : ℝ) ^ n) (by norm_num)).symm
      rw [hjeq]
      rw [div_lt_div_iff_of_pos_right hden]
      exact_mod_cast (by omega : 2 * j - 1 < 2 * j)
    have hlt : A j < B j := hf hx hy hxy
    have h2 : 2 * B j = B j + B j := by ring
    rw [h2]
    linarith
  have havg_succ : avg f (n + 1) =
      (∑ j ∈ Finset.Icc 1 M, (A j + B j)) / (2 * (2 : ℝ) ^ n) := by
    simpa [A, B, M] using avg_succ_eq f n
  have havg_n : avg f n = (∑ j ∈ Finset.Icc 1 M, B j) / (2 : ℝ) ^ n := by
    simp [avg, B, M]
  calc avg f (n + 1)
      = (∑ j ∈ Finset.Icc 1 M, (A j + B j)) / (2 * (2 : ℝ) ^ n) := havg_succ
    _ ≤ (2 * (∑ j ∈ Finset.Icc 1 M, B j)) / (2 * (2 : ℝ) ^ n) :=
        div_le_div_of_nonneg_right hsum (by positivity)
    _ = (∑ j ∈ Finset.Icc 1 M, B j) / (2 : ℝ) ^ n := by
        rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
    _ = avg f n := havg_n.symm

/-- `avg f 0 = f 1`。 -/
private lemma avg_zero (f : ℝ → ℝ) : avg f 0 = f 1 := by
  simp [avg]

/-- 取负后平均量取负。 -/
private lemma avg_neg (f : ℝ → ℝ) (n : ℕ) : avg (fun x => -f x) n = -avg f n := by
  unfold avg
  rw [show (∑ k ∈ Finset.Icc (1 : ℕ) ((2 : ℕ) ^ n), (fun x : ℝ => -f x) ((k : ℝ) / (2 : ℝ) ^ n))
      = -∑ k ∈ Finset.Icc (1 : ℕ) ((2 : ℕ) ^ n), f ((k : ℝ) / (2 : ℝ) ^ n) by
    rw [← Finset.sum_neg_distrib]]
  rw [neg_div]

/-- 严格递增时，`avg f n` 有下界 `f 0`。 -/
private lemma le_avg_zero_of_strictMonoOn {f : ℝ → ℝ}
    (hf : StrictMonoOn f (Set.Icc (0 : ℝ) 1)) (n : ℕ) :
    f 0 ≤ avg f n := by
  unfold avg
  have hden : 0 < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  rw [le_div_iff₀ hden]
  have hterm : ∀ k ∈ Finset.Icc (1 : ℕ) ((2 : ℕ) ^ n),
      f 0 ≤ f ((k : ℝ) / (2 : ℝ) ^ n) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    obtain ⟨hk1, hkM⟩ := hk
    have hxmem : (k : ℝ) / (2 : ℝ) ^ n ∈ Set.Icc (0 : ℝ) 1 := grid_mem_Icc n hkM
    have hxpos : (0 : ℝ) < (k : ℝ) / (2 : ℝ) ^ n :=
      div_pos (by exact_mod_cast hk1) hden
    exact le_of_lt (hf ⟨le_rfl, by norm_num⟩ hxmem hxpos)
  have hsum : (∑ k ∈ Finset.Icc (1 : ℕ) ((2 : ℕ) ^ n), f 0)
      ≤ ∑ k ∈ Finset.Icc (1 : ℕ) ((2 : ℕ) ^ n), f ((k : ℝ) / (2 : ℝ) ^ n) :=
    Finset.sum_le_sum hterm
  have hcard : (Finset.Icc (1 : ℕ) ((2 : ℕ) ^ n)).card = (2 : ℕ) ^ n := by
    rw [Nat.card_Icc]
    simp
  have hsum0 : (∑ k ∈ Finset.Icc (1 : ℕ) ((2 : ℕ) ^ n), f 0) = (2 : ℝ) ^ n * f 0 := by
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
    norm_num
  rw [mul_comm (f 0)]
  rw [← hsum0]
  exact hsum

/-- 严格递增情形：`avg f` 单调有下界，故收敛到 `L = ⨅ n, avg f n`；
由 `f 0 ≤ L ≤ avg f 0 = f 1` 及介值定理得到 `ξ ∈ [0,1]` 使 `f ξ = L`。 -/
private lemma exists_of_strictMonoOn {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hm : StrictMonoOn f (Set.Icc (0 : ℝ) 1)) :
    ∃ ξ ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun n : ℕ => avg f n) atTop (𝓝 (f ξ)) := by
  have hanti : Antitone (avg f) :=
    antitone_nat_of_succ_le (fun n => avg_step_le_of_strictMonoOn hm n)
  have hlower : ∀ n : ℕ, f 0 ≤ avg f n := fun n => le_avg_zero_of_strictMonoOn hm n
  have hbdd : BddBelow (Set.range (avg f)) := by
    refine ⟨f 0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hlower n
  let L : ℝ := ⨅ n, avg f n
  have hLtend : Tendsto (fun n : ℕ => avg f n) atTop (𝓝 L) := by
    simpa [L] using tendsto_atTop_ciInf hanti hbdd
  have hLlow : f 0 ≤ L := le_ciInf (fun n => hlower n)
  have hLhigh : L ≤ f 1 := by
    have hle : L ≤ avg f 0 := ciInf_le hbdd 0
    have h0 : avg f 0 = f 1 := avg_zero f
    linarith
  have hIVT := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num) hcont
  obtain ⟨ξ, hξmem, hξeq⟩ := hIVT ⟨hLlow, hLhigh⟩
  refine ⟨ξ, hξmem, ?_⟩
  rw [hξeq]
  exact hLtend

/-- 严格递减情形：对 `g = -f` 应用严格递增情形，再把极限取负还原。 -/
private lemma exists_of_strictAntiOn {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hm : StrictAntiOn f (Set.Icc (0 : ℝ) 1)) :
    ∃ ξ ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun n : ℕ => avg f n) atTop (𝓝 (f ξ)) := by
  let g : ℝ → ℝ := fun x => -f x
  have hcontg : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
    simpa [g] using hcont.neg
  have hmg : StrictMonoOn g (Set.Icc (0 : ℝ) 1) := by
    simpa [g] using hm.neg
  obtain ⟨ξ, hξmem, hξtend⟩ := exists_of_strictMonoOn hcontg hmg
  refine ⟨ξ, hξmem, ?_⟩
  have hgn : ∀ n, avg g n = -avg f n := by
    intro n
    exact avg_neg f n
  have hneg : Tendsto (fun n : ℕ => -avg g n) atTop (𝓝 (-g ξ)) := hξtend.neg
  have hfun : (fun n : ℕ => -avg g n) = (fun n : ℕ => avg f n) := by
    funext n
    rw [hgn n, neg_neg]
  have hval : -g ξ = f ξ := by simp [g]
  rw [hfun, hval] at hneg
  exact hneg

theorem p7 : p7_stmt := by
  intro f hcont hmono
  rcases hmono with hm | hm
  · exact exists_of_strictMonoOn hcont hm
  · exact exists_of_strictAntiOn hcont hm

end

end awesome_exams.ma101a.midterm.y2023_fall.p7
