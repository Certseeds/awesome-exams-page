module

public import awesome_exams.ma127.final.y2023_spring.p4.statement
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2023_spring.p4

open Filter
open scoped Topology BigOperators

public section

private noncomputable def b4 (n : ℕ) : ℝ :=
  1 / ((((n + 2 : ℕ) : ℝ) + 2023) * Real.log ((n + 2 : ℕ) : ℝ))

private lemma b4_pos (n : ℕ) : 0 < b4 n := by
  unfold b4
  have hm : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 n
  have hlog : 0 < Real.log ((n + 2 : ℕ) : ℝ) := Real.log_pos (by linarith)
  positivity

private noncomputable def Block (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (2 ^ k), b4 (2 ^ k + i)

private noncomputable def S4 (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, b4 n

private lemma block_ge (k : ℕ) (hk : 12 ≤ k) :
    (1 : ℝ) / (4 * ((k : ℝ) + 2) * Real.log 2) ≤ Block k := by
  unfold Block
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hRpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hRge : (4096 : ℝ) ≤ (2 : ℝ) ^ k := by
    have h1 : (2 : ℝ) ^ 12 ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
    norm_num at h1 ⊢
    exact h1
  have hpow2 : (2 : ℝ) ^ (k + 2) = 4 * (2 : ℝ) ^ k := by
    rw [pow_add]
    norm_num
    ring
  have hRcast : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by simp
  have hterm : ∀ i ∈ Finset.range (2 ^ k),
      (1 : ℝ) / (2 ^ (k + 2) * ((k : ℝ) + 2) * Real.log 2) ≤ b4 (2 ^ k + i) := by
    intro i hi
    have hi_lt : i < 2 ^ k := Finset.mem_range.mp hi
    have hiR : (i : ℝ) < (2 : ℝ) ^ k := by
      have : (i : ℝ) < ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hi_lt
      simpa [Nat.cast_pow] using this
    set M : ℝ := (((2 ^ k + i) + 2 : ℕ) : ℝ) with hMdef
    have hMval : M = (2 : ℝ) ^ k + (i : ℝ) + 2 := by
      rw [hMdef]
      push_cast
      simp
    have hMpos : 0 < M := by rw [hMval]; linarith
    have hMle : M ≤ 2 * (2 : ℝ) ^ k + 2 := by rw [hMval]; linarith
    have hM2023le : M + 2023 ≤ 4 * (2 : ℝ) ^ k := by linarith
    have hlogpos : 0 < Real.log M := Real.log_pos (by linarith)
    have hMle_pow : M ≤ (2 : ℝ) ^ (k + 2) := by
      rw [hpow2]
      linarith
    have hlog_le : Real.log M ≤ ((k : ℝ) + 2) * Real.log 2 := by
      have := Real.log_le_log hMpos hMle_pow
      have hlogpow : Real.log ((2 : ℝ) ^ (k + 2)) = ((k : ℝ) + 2) * Real.log 2 := by
        rw [Real.log_pow]
        push_cast
        ring
      rwa [hlogpow] at this
    have hdenpos : 0 < (M + 2023) * Real.log M := by positivity
    have hdenle : (M + 2023) * Real.log M ≤
        (2 : ℝ) ^ (k + 2) * ((k : ℝ) + 2) * Real.log 2 := by
      have h1 : (M + 2023) * Real.log M ≤ (4 * (2 : ℝ) ^ k) * (((k : ℝ) + 2) * Real.log 2) := by
        apply mul_le_mul hM2023le hlog_le hlogpos.le
        positivity
      calc (M + 2023) * Real.log M ≤ (4 * (2 : ℝ) ^ k) * (((k : ℝ) + 2) * Real.log 2) := h1
        _ = (2 : ℝ) ^ (k + 2) * ((k : ℝ) + 2) * Real.log 2 := by rw [hpow2]; ring
    have hrec : b4 (2 ^ k + i) = 1 / ((M + 2023) * Real.log M) := by
      unfold b4
      rw [hMdef]
    rw [hrec]
    exact one_div_le_one_div_of_le hdenpos hdenle
  have hconst : (1 : ℝ) / (4 * ((k : ℝ) + 2) * Real.log 2) =
      ∑ i ∈ Finset.range (2 ^ k),
        (1 : ℝ) / (2 ^ (k + 2) * ((k : ℝ) + 2) * Real.log 2) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hRcast, hpow2]
    field_simp [hRpos.ne', hlog2pos.ne']
  rw [hconst]
  exact Finset.sum_le_sum hterm

private lemma S4_pow_two (K : ℕ) :
    S4 (2 ^ K) = b4 0 + ∑ k ∈ Finset.range K, Block k := by
  induction K with
  | zero =>
      simp [S4]
  | succ K ih =>
      have hpow : (2 : ℕ) ^ (K + 1) = 2 ^ K + 2 ^ K := by
        rw [pow_succ']
        ring
      rw [hpow]
      conv_lhs =>
        unfold S4
        rw [Finset.sum_range_add]
      change S4 (2 ^ K) + Block K = _
      rw [ih, Finset.sum_range_succ]
      ring

private lemma harmonic_shift_tendsto :
    Tendsto (fun K : ℕ => ∑ k ∈ Finset.Ico 12 K, (1 : ℝ) / ((k : ℝ) + 1)) atTop atTop := by
  have hH := Real.tendsto_sum_range_one_div_nat_succ_atTop
  have hsub := tendsto_atTop_add_const_right atTop
      (-(∑ i ∈ Finset.range 12, (1 : ℝ) / ((i : ℝ) + 1))) hH
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 12] with K hK
  rw [Finset.sum_Ico_eq_sub _ hK]
  ring

private lemma S4_pow_ge (K : ℕ) :
    (1 / (8 * Real.log 2)) *
        (∑ k ∈ Finset.Ico 12 K, (1 : ℝ) / ((k : ℝ) + 1)) ≤ S4 (2 ^ K) := by
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hblock_nonneg : ∀ k, 0 ≤ Block k := by
    intro k
    unfold Block
    exact Finset.sum_nonneg fun i _ => (b4_pos (2 ^ k + i)).le
  have h1 : (1 / (8 * Real.log 2)) *
        (∑ k ∈ Finset.Ico 12 K, (1 : ℝ) / ((k : ℝ) + 1)) ≤
      ∑ k ∈ Finset.Ico 12 K, Block k := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have hk12 : 12 ≤ k := (Finset.mem_Ico.mp hk).1
    have hkK : k < K := (Finset.mem_Ico.mp hk).2
    refine le_trans ?_ (block_ge k hk12)
    have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hkpos2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hdenpos : 0 < 4 * ((k : ℝ) + 2) * Real.log 2 := by positivity
    have hdenle : 4 * ((k : ℝ) + 2) * Real.log 2 ≤
        8 * ((k : ℝ) + 1) * Real.log 2 := by
      have : (k : ℝ) + 2 ≤ 2 * ((k : ℝ) + 1) := by linarith
      nlinarith [hlog2pos]
    rw [show (1 / (8 * Real.log 2)) * (1 / ((k : ℝ) + 1)) =
        1 / (8 * ((k : ℝ) + 1) * Real.log 2) by field_simp]
    exact one_div_le_one_div_of_le hdenpos hdenle
  have h2 : ∑ k ∈ Finset.Ico 12 K, Block k ≤ ∑ k ∈ Finset.range K, Block k := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      exact Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
    · intro k hkrange hknot
      exact hblock_nonneg k
  have h3 : ∑ k ∈ Finset.range K, Block k ≤ S4 (2 ^ K) := by
    rw [S4_pow_two K]
    have := b4_pos 0
    linarith
  linarith

private lemma tendsto_range_of_summable_conditional {f : ℕ → ℝ}
    (h : Summable f (SummationFilter.conditional ℕ)) :
    ∃ A : ℝ, Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, f i) atTop (𝓝 A) := by
  obtain ⟨A, hA⟩ := h
  refine ⟨A, ?_⟩
  rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff] at hA
  exact hA

private lemma not_summable_b4_conditional :
    ¬ Summable b4 (SummationFilter.conditional ℕ) := by
  intro h
  obtain ⟨A, hA⟩ := tendsto_range_of_summable_conditional h
  have hlt : ∀ᶠ N in atTop, S4 N < A + 1 := by
    have hmem : Set.Iio (A + 1) ∈ 𝓝 A := isOpen_Iio.mem_nhds (lt_add_one A)
    exact hA.eventually hmem
  have hpow : Tendsto (fun K : ℕ => 2 ^ K) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2)
  have hbig : ∀ᶠ K in atTop, S4 (2 ^ K) < A + 1 := hpow.eventually hlt
  have hcpos : 0 < (1 : ℝ) / (8 * Real.log 2) := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  let Lf : ℕ → ℝ := fun K =>
    (1 / (8 * Real.log 2)) * (∑ k ∈ Finset.Ico 12 K, (1 : ℝ) / ((k : ℝ) + 1))
  have hLtend : Tendsto Lf atTop atTop :=
    Tendsto.const_mul_atTop hcpos harmonic_shift_tendsto
  have hgt : ∀ᶠ K in atTop, A + 1 < Lf K :=
    hLtend.eventually_gt_atTop (A + 1)
  have hboth : ∀ᶠ K in atTop, S4 (2 ^ K) < A + 1 ∧ A + 1 < Lf K := hbig.and hgt
  obtain ⟨N, hN⟩ := eventually_atTop.mp hboth
  have hpair := hN N le_rfl
  have hle : Lf N ≤ S4 (2 ^ N) := S4_pow_ge N
  linarith
private lemma denom_ge_one (n : ℕ) :
    (1 : ℝ) ≤ (((n + 2 : ℕ) : ℝ) + 2023) * Real.log ((n + 2 : ℕ) : ℝ) := by
  have hmge : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 n
  have hm2025 : (2025 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) + 2023 := by linarith
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le : Real.log 2 ≤ Real.log ((n + 2 : ℕ) : ℝ) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hlog2gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hprod : (2025 : ℝ) * Real.log 2 ≤
      (((n + 2 : ℕ) : ℝ) + 2023) * Real.log ((n + 2 : ℕ) : ℝ) :=
    mul_le_mul hm2025 hlog2le hlog2pos.le (by positivity)
  have hone : (1 : ℝ) ≤ 2025 * Real.log 2 := by nlinarith
  linarith

private lemma denom_pos (n : ℕ) :
    (0 : ℝ) < (((n + 2 : ℕ) : ℝ) + 2023) * Real.log ((n + 2 : ℕ) : ℝ) := by
  have hmge : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 n
  have hlogpos : 0 < Real.log ((n + 2 : ℕ) : ℝ) := Real.log_pos (by linarith)
  positivity

private lemma term4_abs_eq (x : ℝ) (n : ℕ) :
    |term4 x n| = |x - 1| ^ (2 * (n + 2) + 1) /
      ((((n + 2 : ℕ) : ℝ) + 2023) * Real.log ((n + 2 : ℕ) : ℝ)) := by
  unfold term4
  dsimp only
  have hden := denom_pos n
  have hden_abs : |(((n + 2 : ℕ) : ℝ) + 2023) * Real.log ((n + 2 : ℕ) : ℝ)| =
      (((n + 2 : ℕ) : ℝ) + 2023) * Real.log ((n + 2 : ℕ) : ℝ) := abs_of_pos hden
  rw [abs_div, abs_mul, abs_pow, abs_pow, hden_abs]
  simp only [abs_neg, abs_one, one_pow, one_mul]

private lemma denom_le_two_mul_sq (n : ℕ) (hn : 2024 ≤ n + 2) :
    ((((n + 2 : ℕ) : ℝ) + 2023) * Real.log ((n + 2 : ℕ) : ℝ)) ≤
      2 * ((n + 2 : ℕ) : ℝ) ^ 2 := by
  have hm2024 : (2024 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast hn
  have hmpos : 0 < ((n + 2 : ℕ) : ℝ) := by linarith
  have hlogpos : 0 < Real.log ((n + 2 : ℕ) : ℝ) := Real.log_pos (by linarith)
  have hlogle : Real.log ((n + 2 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) :=
    Real.log_le_self (by linarith)
  have hsumle : ((n + 2 : ℕ) : ℝ) + 2023 ≤ 2 * ((n + 2 : ℕ) : ℝ) := by linarith
  calc (((n + 2 : ℕ) : ℝ) + 2023) * Real.log ((n + 2 : ℕ) : ℝ)
        ≤ (2 * ((n + 2 : ℕ) : ℝ)) * ((n + 2 : ℕ) : ℝ) := by
          apply mul_le_mul hsumle hlogle hlogpos.le
          positivity
    _ = 2 * ((n + 2 : ℕ) : ℝ) ^ 2 := by ring

private lemma term4_abs_ge (x : ℝ) (n : ℕ) (hn : 2024 ≤ n + 2) :
    |x - 1| * (|x - 1| ^ 2) ^ (n + 2) /
        (2 * ((n + 2 : ℕ) : ℝ) ^ 2) ≤ |term4 x n| := by
  have hr0 : 0 ≤ |x - 1| := abs_nonneg _
  have hdenpos := denom_pos n
  have hdenle := denom_le_two_mul_sq n hn
  have hnum : 0 ≤ |x - 1| ^ (2 * (n + 2) + 1) := pow_nonneg hr0 _
  have hrecip : (1 : ℝ) / (2 * ((n + 2 : ℕ) : ℝ) ^ 2) ≤
      1 / ((((n + 2 : ℕ) : ℝ) + 2023) * Real.log ((n + 2 : ℕ) : ℝ)) :=
    one_div_le_one_div_of_le hdenpos hdenle
  have h1 : |x - 1| ^ (2 * (n + 2) + 1) / (2 * ((n + 2 : ℕ) : ℝ) ^ 2) ≤
      |x - 1| ^ (2 * (n + 2) + 1) /
        ((((n + 2 : ℕ) : ℝ) + 2023) * Real.log ((n + 2 : ℕ) : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hrecip hnum
    simpa [div_eq_mul_inv] using hmul
  have hpow : |x - 1| ^ (2 * (n + 2) + 1) =
      |x - 1| * (|x - 1| ^ 2) ^ (n + 2) := by
    rw [show 2 * (n + 2) + 1 = 1 + 2 * (n + 2) by ring]
    rw [pow_add, pow_one, pow_mul]
  rw [term4_abs_eq, hpow]
  simpa [hpow] using h1

private lemma eventually_abs_term4_gt_one {x : ℝ} (hx : 1 < |x - 1|) :
    ∀ᶠ n : ℕ in atTop, (1 : ℝ) < |term4 x n| := by
  set r : ℝ := |x - 1| with hrdef
  have hrpos : 0 < r := by linarith
  have hRpos : 0 < r ^ 2 := by positivity
  have hRgt : 1 < r ^ 2 := by nlinarith
  have hlim : Tendsto (fun m : ℕ => (m : ℝ) ^ 2 / (r ^ 2) ^ m) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 2 hRgt
  have hlim' : Tendsto (fun n : ℕ => (((n + 2 : ℕ) : ℝ) ^ 2) / (r ^ 2) ^ (n + 2))
      atTop (𝓝 0) := by
    have := hlim.comp (tendsto_add_atTop_nat 2)
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using this
  have hmem : Set.Iio (r / 2) ∈ 𝓝 (0 : ℝ) :=
    Iio_mem_nhds (show (0 : ℝ) < r / 2 by linarith)
  have hsmall : ∀ᶠ n : ℕ in atTop, (((n + 2 : ℕ) : ℝ) ^ 2) / (r ^ 2) ^ (n + 2) < r / 2 :=
    hlim'.eventually hmem
  filter_upwards [hsmall, eventually_ge_atTop 2022] with n hsmalln hn
  have hn2024 : 2024 ≤ n + 2 := by omega
  have hge := term4_abs_ge x n hn2024
  have hRpowpos : 0 < (r ^ 2) ^ (n + 2) := pow_pos hRpos _
  have hineq : 2 * ((n + 2 : ℕ) : ℝ) ^ 2 < r * (r ^ 2) ^ (n + 2) := by
    have hdiv := (div_lt_iff₀ hRpowpos).mp hsmalln
    have h2 := mul_lt_mul_of_pos_left hdiv (by norm_num : (0 : ℝ) < 2)
    calc 2 * ((n + 2 : ℕ) : ℝ) ^ 2
        < 2 * ((r / 2) * (r ^ 2) ^ (n + 2)) := h2
      _ = r * (r ^ 2) ^ (n + 2) := by ring
  have hm2pos : (0 : ℝ) < 2 * ((n + 2 : ℕ) : ℝ) ^ 2 := by positivity
  have hgt : (1 : ℝ) < r * (r ^ 2) ^ (n + 2) / (2 * ((n + 2 : ℕ) : ℝ) ^ 2) := by
    rw [lt_div_iff₀ hm2pos]
    linarith
  have hge' : r * (r ^ 2) ^ (n + 2) / (2 * ((n + 2 : ℕ) : ℝ) ^ 2) ≤ |term4 x n| := by
    rw [hrdef]
    exact hge
  linarith

private lemma b4_antitone : Antitone b4 := by
  intro m n hmn
  unfold b4
  have hle_nat : m + 2 ≤ n + 2 := Nat.add_le_add_right hmn 2
  have hcast : ((m + 2 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast hle_nat
  have hM2 : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 m
  have hN2 : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 n
  have hlogM : 0 < Real.log ((m + 2 : ℕ) : ℝ) := Real.log_pos (by linarith)
  have hlogN : 0 < Real.log ((n + 2 : ℕ) : ℝ) := Real.log_pos (by linarith)
  have hlogle : Real.log ((m + 2 : ℕ) : ℝ) ≤ Real.log ((n + 2 : ℕ) : ℝ) :=
    Real.log_le_log (by linarith) hcast
  have hdenpos : 0 < (((m + 2 : ℕ) : ℝ) + 2023) * Real.log ((m + 2 : ℕ) : ℝ) := by positivity
  have hdenle : (((m + 2 : ℕ) : ℝ) + 2023) * Real.log ((m + 2 : ℕ) : ℝ) ≤
      (((n + 2 : ℕ) : ℝ) + 2023) * Real.log ((n + 2 : ℕ) : ℝ) := by
    apply mul_le_mul
    · linarith
    · exact hlogle
    · exact hlogM.le
    · positivity
  exact one_div_le_one_div_of_le hdenpos hdenle

private lemma b4_tendsto_zero : Tendsto b4 atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => Real.log ((n + 2 : ℕ) : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2)
    exact Real.tendsto_log_atTop.comp h1
  have hev : ∀ᶠ n in atTop, (1 : ℝ) ≤ Real.log ((n + 2 : ℕ) : ℝ) :=
    hlog.eventually (eventually_ge_atTop 1)
  have hupper : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · exact Eventually.of_forall (fun n => (b4_pos n).le)
  · filter_upwards [hev] with n hn
    unfold b4
    have hm : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 n
    have hlogpos : 0 < Real.log ((n + 2 : ℕ) : ℝ) := Real.log_pos (by linarith)
    have hdenpos : 0 < (((n + 2 : ℕ) : ℝ) + 2023) * Real.log ((n + 2 : ℕ) : ℝ) := by positivity
    have hdenge : (n : ℝ) + 1 ≤ (((n + 2 : ℕ) : ℝ) + 2023) * Real.log ((n + 2 : ℕ) : ℝ) := by
      have h1 : ((n : ℝ) + 2) ≤ ((n + 2 : ℕ) : ℝ) + 2023 := by
        push_cast
        linarith
      calc (n : ℝ) + 1 ≤ (n : ℝ) + 2 := by linarith
        _ ≤ ((n + 2 : ℕ) : ℝ) + 2023 := h1
        _ = (((n + 2 : ℕ) : ℝ) + 2023) * 1 := by ring
        _ ≤ (((n + 2 : ℕ) : ℝ) + 2023) * Real.log ((n + 2 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left hn (by positivity)
    exact one_div_le_one_div_of_le (by positivity) hdenge

private lemma term4_two (n : ℕ) : term4 2 n = (-1 : ℝ) ^ n * b4 n := by
  unfold term4 b4
  dsimp only
  have h1 : (2 : ℝ) - 1 = 1 := by norm_num
  rw [h1, one_pow]
  have h2 : (-1 : ℝ) ^ (n + 2) = (-1 : ℝ) ^ n := by
    rw [pow_add]
    norm_num
  rw [h2]
  ring

private lemma term4_zero (n : ℕ) : term4 0 n = (-1 : ℝ) ^ n * (-b4 n) := by
  unfold term4 b4
  dsimp only
  have h1 : (0 : ℝ) - 1 = -1 := by norm_num
  rw [h1]
  have h2 : (-1 : ℝ) ^ (2 * (n + 2) + 1) = -1 := by
    rw [pow_add, pow_mul]
    norm_num
  have h3 : (-1 : ℝ) ^ (n + 2) = (-1 : ℝ) ^ n := by
    rw [pow_add]
    norm_num
  rw [h2, h3]
  ring

private lemma summable_conditional_of_tendsto_range {f : ℕ → ℝ} {A : ℝ}
    (h : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, f i) atTop (𝓝 A)) :
    Summable f (SummationFilter.conditional ℕ) := by
  refine ⟨A, ?_⟩
  rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
  exact h

private lemma convergesAt4_two : convergesAt4 2 := by
  unfold convergesAt4
  obtain ⟨l, hl⟩ := b4_antitone.tendsto_alternating_series_of_tendsto_zero b4_tendsto_zero
  apply summable_conditional_of_tendsto_range (A := l)
  simpa only [term4_two] using hl

private lemma convergesAt4_zero : convergesAt4 0 := by
  unfold convergesAt4
  have hmono : Monotone (fun n : ℕ => -b4 n) := fun m n hmn => neg_le_neg (b4_antitone hmn)
  have htend : Tendsto (fun n : ℕ => -b4 n) atTop (𝓝 0) := by
    simpa using b4_tendsto_zero.neg
  obtain ⟨l, hl⟩ := hmono.tendsto_alternating_series_of_tendsto_zero htend
  apply summable_conditional_of_tendsto_range (A := l)
  simpa only [term4_zero] using hl

private lemma abs_term4_two (n : ℕ) : |term4 2 n| = b4 n := by
  rw [term4_two n, abs_mul, abs_pow]
  simp only [abs_neg, abs_one, one_pow, one_mul]
  exact abs_of_pos (b4_pos n)

private lemma abs_term4_zero (n : ℕ) : |term4 0 n| = b4 n := by
  rw [term4_zero n, abs_mul, abs_pow]
  simp only [abs_neg, abs_one, one_pow, one_mul]
  exact abs_of_pos (b4_pos n)

private lemma not_absolutelyConvergesAt4_two : ¬ absolutelyConvergesAt4 2 := by
  intro h
  unfold absolutelyConvergesAt4 at h
  have hfun : (fun n : ℕ => |term4 2 n|) = b4 := by
    funext n
    exact abs_term4_two n
  rw [hfun] at h
  exact not_summable_b4_conditional h

private lemma not_absolutelyConvergesAt4_zero : ¬ absolutelyConvergesAt4 0 := by
  intro h
  unfold absolutelyConvergesAt4 at h
  have hfun : (fun n : ℕ => |term4 0 n|) = b4 := by
    funext n
    exact abs_term4_zero n
  rw [hfun] at h
  exact not_summable_b4_conditional h

private lemma abs_summable_unconditional_of_lt_one (x : ℝ) (hx : |x - 1| < 1) :
    Summable (fun n : ℕ => |term4 x n|) := by
  have hr0 : 0 ≤ |x - 1| := abs_nonneg _
  have hr2neg : 0 ≤ |x - 1| ^ 2 := by positivity
  have hr2lt : |x - 1| ^ 2 < 1 := by nlinarith
  have hgeom : Summable (fun n : ℕ => (|x - 1| ^ 2) ^ n) :=
    summable_geometric_of_lt_one hr2neg hr2lt
  have hbound : ∀ n : ℕ, |term4 x n| ≤ (|x - 1| ^ 2) ^ n := by
    intro n
    rw [term4_abs_eq]
    have hden1 := denom_ge_one n
    have hnum : 0 ≤ |x - 1| ^ (2 * (n + 2) + 1) := pow_nonneg hr0 _
    have hpowle : |x - 1| ^ (2 * (n + 2) + 1) ≤ (|x - 1| ^ 2) ^ n := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one hr0 (le_of_lt hx) (by omega)
    calc |x - 1| ^ (2 * (n + 2) + 1) /
          ((((n + 2 : ℕ) : ℝ) + 2023) * Real.log ((n + 2 : ℕ) : ℝ))
        ≤ |x - 1| ^ (2 * (n + 2) + 1) := div_le_self hnum hden1
      _ ≤ (|x - 1| ^ 2) ^ n := hpowle
  exact Summable.of_nonneg_of_le (fun n => abs_nonneg _) hbound hgeom

private lemma abs_convergesAcc_of_lt_one (x : ℝ) (hx : |x - 1| < 1) :
    absolutelyConvergesAt4 x := by
  unfold absolutelyConvergesAt4
  exact (abs_summable_unconditional_of_lt_one x hx).mono_filter (by
    show (SummationFilter.conditional ℕ).filter ≤ (SummationFilter.unconditional ℕ).filter
    exact SummationFilter.le_atTop)

private lemma tendsto_zero_of_conditional_summable {f : ℕ → ℝ}
    (h : Summable f (SummationFilter.conditional ℕ)) : Tendsto f atTop (𝓝 0) := by
  obtain ⟨A, hA⟩ := tendsto_range_of_summable_conditional h
  have h1 : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (n + 1), f i) atTop (𝓝 A) :=
    hA.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range (n + 1), f i) -
      (∑ i ∈ Finset.range n, f i)) atTop (𝓝 (A - A)) := h1.sub hA
  rw [sub_self] at h2
  refine h2.congr' ?_
  filter_upwards with n
  rw [Finset.sum_range_succ]
  ring

private lemma not_tendsto_zero_of_eventually_gt_one {f : ℕ → ℝ}
    (hf : ∀ᶠ n : ℕ in atTop, (1 : ℝ) < f n) : ¬ Tendsto f atTop (𝓝 0) := by
  intro h
  have hmem : Set.Iio (1 / 2 : ℝ) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (by norm_num)
  have hlt := h.eventually hmem
  have hboth : ∀ᶠ n : ℕ in atTop, (1 : ℝ) < f n ∧ f n < 1 / 2 := hf.and hlt
  obtain ⟨N, hN⟩ := eventually_atTop.mp hboth
  have hpair := hN N le_rfl
  linarith

private lemma not_converges_of_gt_one {x : ℝ} (hx : 1 < |x - 1|) : ¬ convergesAt4 x := by
  intro h
  unfold convergesAt4 at h
  have h0 : Tendsto (fun n : ℕ => term4 x n) atTop (𝓝 0) :=
    tendsto_zero_of_conditional_summable h
  have habs : Tendsto (fun n : ℕ => |term4 x n|) atTop (𝓝 0) := by
    have hcont := (continuous_abs.tendsto (0 : ℝ)).comp h0
    simpa [Function.comp_def] using hcont
  exact not_tendsto_zero_of_eventually_gt_one (eventually_abs_term4_gt_one hx) habs

private lemma not_absolutelyConverges_of_gt_one {x : ℝ} (hx : 1 < |x - 1|) :
    ¬ absolutelyConvergesAt4 x := by
  intro h
  unfold absolutelyConvergesAt4 at h
  have h0 : Tendsto (fun n : ℕ => |term4 x n|) atTop (𝓝 0) :=
    tendsto_zero_of_conditional_summable h
  exact not_tendsto_zero_of_eventually_gt_one (eventually_abs_term4_gt_one hx) h0

private lemma converges_of_lt_one {x : ℝ} (hx : |x - 1| < 1) : convergesAt4 x := by
  unfold convergesAt4
  have habs := abs_summable_unconditional_of_lt_one x hx
  have hnorm : Summable (fun n : ℕ => ‖term4 x n‖) := by
    simpa [Real.norm_eq_abs] using habs
  have hterm : Summable (fun n : ℕ => term4 x n) := Summable.of_norm hnorm
  exact hterm.mono_filter (by
    show (SummationFilter.conditional ℕ).filter ≤ (SummationFilter.unconditional ℕ).filter
    exact SummationFilter.le_atTop)

private lemma one_lt_abs_sub_one_of_not_mem_Icc {x : ℝ}
    (hx : x ∉ Set.Icc (0 : ℝ) 2) : 1 < |x - 1| := by
  simp only [Set.mem_Icc, not_and_or, not_le] at hx
  rcases hx with hx | hx
  · have hneg : x - 1 < 0 := by linarith
    rw [abs_of_neg hneg]
    linarith
  · have hpos : 0 < x - 1 := by linarith
    rw [abs_of_pos hpos]
    linarith

private lemma abs_sub_one_lt_one_of_mem_Ioo {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 2) : |x - 1| < 1 := by
  rw [abs_lt]
  constructor <;> linarith [hx.1, hx.2]

private lemma mem_Ioo_of_abs_sub_one_lt_one {x : ℝ} (hx : |x - 1| < 1) :
    x ∈ Set.Ioo (0 : ℝ) 2 := by
  rw [abs_lt] at hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private lemma eq_zero_or_two_of_abs_sub_one_eq_one {x : ℝ} (hx : |x - 1| = 1) :
    x = 0 ∨ x = 2 := by
  have h := (abs_eq (show (0 : ℝ) ≤ 1 by norm_num)).mp hx
  rcases h with h | h
  · right; linarith
  · left; linarith

private lemma absolutelyConvergesAt4_iff_Ioo (x : ℝ) :
    absolutelyConvergesAt4 x ↔ x ∈ Set.Ioo (0 : ℝ) 2 := by
  constructor
  · intro habs
    by_contra hx
    have hge : 1 ≤ |x - 1| := by
      by_contra hlt
      push Not at hlt
      exact hx (mem_Ioo_of_abs_sub_one_lt_one hlt)
    rcases lt_or_eq_of_le hge with hgt | heq
    · exact not_absolutelyConverges_of_gt_one hgt habs
    · rcases eq_zero_or_two_of_abs_sub_one_eq_one heq.symm with rfl | rfl
      · exact not_absolutelyConvergesAt4_zero habs
      · exact not_absolutelyConvergesAt4_two habs
  · intro hx
    exact abs_convergesAcc_of_lt_one x (abs_sub_one_lt_one_of_mem_Ioo hx)

private lemma convergesAt4_iff_Icc (x : ℝ) :
    convergesAt4 x ↔ x ∈ Set.Icc (0 : ℝ) 2 := by
  constructor
  · intro hconv
    by_contra hx
    exact not_converges_of_gt_one (one_lt_abs_sub_one_of_not_mem_Icc hx) hconv
  · intro hx
    rcases hx with ⟨hx0, hx2⟩
    by_cases h0 : x = 0
    · rw [h0]
      exact convergesAt4_zero
    by_cases h2 : x = 2
    · rw [h2]
      exact convergesAt4_two
    have hioo : x ∈ Set.Ioo (0 : ℝ) 2 :=
      ⟨lt_of_le_of_ne hx0 (Ne.symm h0), lt_of_le_of_ne hx2 h2⟩
    exact converges_of_lt_one (abs_sub_one_lt_one_of_mem_Ioo hioo)

theorem p4_1 : p4_1_stmt := by
  unfold p4_1_stmt
  intro x
  exact convergesAt4_iff_Icc x

theorem p4_2 : p4_2_stmt := by
  unfold p4_2_stmt
  refine ⟨?_, ?_⟩
  · intro x
    exact absolutelyConvergesAt4_iff_Ioo x
  · intro x
    unfold conditionallyConvergesAt4
    constructor
    · rintro ⟨hconv, hnotabs⟩
      have hxIcc : x ∈ Set.Icc (0 : ℝ) 2 := (convergesAt4_iff_Icc x).mp hconv
      have hnotioo : ¬ x ∈ Set.Ioo (0 : ℝ) 2 := by
        intro hioo
        exact hnotabs ((absolutelyConvergesAt4_iff_Ioo x).mpr hioo)
      rcases hxIcc with ⟨hx0, hx2⟩
      by_cases h0 : x = 0
      · exact Or.inl h0
      · rcases lt_or_eq_of_le hx2 with hlt | heq
        · exfalso
          exact hnotioo ⟨lt_of_le_of_ne hx0 (Ne.symm h0), hlt⟩
        · exact Or.inr heq
    · rintro (rfl | rfl)
      · exact ⟨convergesAt4_zero, not_absolutelyConvergesAt4_zero⟩
      · exact ⟨convergesAt4_two, not_absolutelyConvergesAt4_two⟩

theorem p4 : p4_stmt := by
  unfold p4_stmt
  exact ⟨p4_1, p4_2⟩

end
end awesome_exams.ma127.final.y2023_spring.p4
