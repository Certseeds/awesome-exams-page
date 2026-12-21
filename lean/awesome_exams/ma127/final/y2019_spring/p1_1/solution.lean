module

public import awesome_exams.ma127.final.y2019_spring.p1_1.statement
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2019_spring.p1_1

open Filter
open scoped Topology

public section

/-- 反例数列：在二进块 $[2^m,2^{m+1})$ 上取常值
$1/(2^m(m+1))$。 -/
private noncomputable def alg1 (k : ℕ) : ℝ :=
  1 / ((2 : ℝ) ^ Nat.log 2 k * ((Nat.log 2 k : ℝ) + 1))

private lemma alg1_pos (k : ℕ) : 0 < alg1 k := by
  unfold alg1
  have h1 : 0 < (2 : ℝ) ^ Nat.log 2 k := by positivity
  have h2 : 0 < (Nat.log 2 k : ℝ) + 1 := by positivity
  positivity

private lemma alg1_mul_le_bound (k : ℕ) :
    (k : ℝ) * alg1 k ≤ 2 / ((Nat.log 2 k : ℝ) + 1) := by
  have hnat : k < 2 ^ (Nat.log 2 k + 1) := by
    simpa [Nat.succ_eq_add_one] using
      (Nat.lt_pow_succ_log_self (b := 2) (by norm_num : 1 < 2) k)
  have hklt : (k : ℝ) < 2 * (2 : ℝ) ^ Nat.log 2 k := by
    have hcast : (k : ℝ) < ((2 : ℕ) ^ (Nat.log 2 k + 1) : ℝ) := by
      exact_mod_cast hnat
    have hpow : ((2 : ℕ) ^ (Nat.log 2 k + 1) : ℝ) =
        2 * (2 : ℝ) ^ Nat.log 2 k := by
      rw [pow_succ]
      norm_num
      ring
    linarith
  have hEq : (k : ℝ) * alg1 k =
      (k : ℝ) / ((2 : ℝ) ^ Nat.log 2 k * ((Nat.log 2 k : ℝ) + 1)) := by
    unfold alg1
    rw [mul_one_div]
  rw [hEq]
  have hdenpos : 0 < (2 : ℝ) ^ Nat.log 2 k * ((Nat.log 2 k : ℝ) + 1) := by
    positivity
  calc
    (k : ℝ) / ((2 : ℝ) ^ Nat.log 2 k * ((Nat.log 2 k : ℝ) + 1))
        ≤ (2 * (2 : ℝ) ^ Nat.log 2 k) /
            ((2 : ℝ) ^ Nat.log 2 k * ((Nat.log 2 k : ℝ) + 1)) :=
          div_le_div_of_nonneg_right (le_of_lt hklt) hdenpos.le
    _ = 2 / ((Nat.log 2 k : ℝ) + 1) := by
          have hpowne : (2 : ℝ) ^ Nat.log 2 k ≠ 0 := by positivity
          have hm1ne : ((Nat.log 2 k : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hpowne, hm1ne]

private lemma tendsto_log_shift :
    Tendsto (fun n : ℕ => Nat.log 2 (n + 1)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  refine ⟨2 ^ B, fun n hn => ?_⟩
  have hpow : (2 : ℕ) ^ B ≤ n + 1 := by
    have hbn : 2 ^ B ≤ n := hn
    omega
  exact Nat.le_log_of_pow_le (by norm_num : 1 < 2) hpow

private lemma tendsto_mul_alg1_shift :
    Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * alg1 (n + 1)) atTop (𝓝 (0 : ℝ)) := by
  have hbase : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hcomp : Tendsto
      (fun n : ℕ => (1 : ℝ) / ((Nat.log 2 (n + 1) : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    hbase.comp tendsto_log_shift
  have hmul : Tendsto
      (fun n : ℕ => 2 * ((1 : ℝ) / ((Nat.log 2 (n + 1) : ℝ) + 1)))
      atTop (𝓝 (2 * 0)) := hcomp.const_mul 2
  have hup : Tendsto
      (fun n : ℕ => 2 / ((Nat.log 2 (n + 1) : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := by
    simpa [div_eq_mul_inv] using hmul
  have hlow : (fun _ : ℕ => (0 : ℝ)) ≤
      fun n : ℕ => ((n + 1 : ℕ) : ℝ) * alg1 (n + 1) := by
    intro n
    have hkpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_pos n
    exact le_of_lt (mul_pos hkpos (alg1_pos (n + 1)))
  have hhigh : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * alg1 (n + 1)) ≤
      fun n : ℕ => 2 / ((Nat.log 2 (n + 1) : ℝ) + 1) := by
    intro n
    exact alg1_mul_le_bound (n + 1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_const_nhds (x := (0 : ℝ))) hup hlow hhigh

private lemma alg1_block (m x : ℕ) (hx : x < 2 ^ m) :
    alg1 (2 ^ m + x) = 1 / ((2 : ℝ) ^ m * ((m : ℝ) + 1)) := by
  unfold alg1
  have hlog : Nat.log 2 (2 ^ m + x) = m := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · exact Nat.le_add_right (2 ^ m) x
    · calc
        2 ^ m + x < 2 ^ m + 2 ^ m := Nat.add_lt_add_left hx (2 ^ m)
        _ = 2 ^ (m + 1) := by
          rw [pow_succ]
          ring
  rw [hlog]

private lemma prefix_eq_harmonic (M : ℕ) :
    ∑ n ∈ Finset.range (2 ^ (M + 1) - 1), alg1 (n + 1) =
      ∑ i ∈ Finset.range (M + 1), (1 : ℝ) / ((i : ℝ) + 1) := by
  induction M with
  | zero =>
      have hlog : Nat.log 2 1 = 0 := by
        apply Nat.log_eq_of_pow_le_of_lt_pow
        · norm_num
        · norm_num
      simp [alg1, hlog]
  | succ M ih =>
      have hpowpos : 1 ≤ 2 ^ (M + 1) := Nat.one_le_pow (M + 1) 2 (by norm_num)
      have hN : 2 ^ (M + 2) - 1 = (2 ^ (M + 1) - 1) + 2 ^ (M + 1) := by
        have hpow : 2 ^ (M + 2) = 2 ^ (M + 1) + 2 ^ (M + 1) := by
          rw [show M + 2 = (M + 1) + 1 by omega, pow_succ]
          ring
        omega
      rw [hN, Finset.sum_range_add, ih]
      have hnew : ∑ x ∈ Finset.range (2 ^ (M + 1)),
          alg1 ((2 ^ (M + 1) - 1) + x + 1) =
          ∑ x ∈ Finset.range (2 ^ (M + 1)), alg1 (2 ^ (M + 1) + x) := by
        apply Finset.sum_congr rfl
        intro x _
        congr 1
        omega
      rw [hnew]
      have hval : ∀ x ∈ Finset.range (2 ^ (M + 1)),
          alg1 (2 ^ (M + 1) + x) =
            1 / ((2 : ℝ) ^ (M + 1) * (((M + 1 : ℕ) : ℝ) + 1)) := by
        intro x hx
        rw [Finset.mem_range] at hx
        exact alg1_block (M + 1) x hx
      rw [Finset.sum_congr rfl hval]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hblock :
          ((2 ^ (M + 1) : ℕ) : ℝ) *
              (1 / ((2 : ℝ) ^ (M + 1) * (((M + 1 : ℕ) : ℝ) + 1))) =
            1 / (((M + 1 : ℕ) : ℝ) + 1) := by
        have hA : ((2 ^ (M + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (M + 1) := by
          push_cast
          ring
        rw [hA]
        have hne : (2 : ℝ) ^ (M + 1) ≠ 0 := by positivity
        have hne2 : (((M + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hne, hne2]
      rw [hblock]
      have hsum_succ : ∑ i ∈ Finset.range (M + 1 + 1), (1 : ℝ) / ((i : ℝ) + 1) =
          ∑ i ∈ Finset.range (M + 1), (1 : ℝ) / ((i : ℝ) + 1) +
            1 / (((M + 1 : ℕ) : ℝ) + 1) :=
        Finset.sum_range_succ (fun i : ℕ => (1 : ℝ) / ((i : ℝ) + 1)) (M + 1)
      rw [hsum_succ]

private lemma not_summable_alg1 :
    ¬ Summable (fun n : ℕ => alg1 (n + 1)) := by
  rw [not_summable_iff_tendsto_nat_atTop_of_nonneg
    (f := fun n : ℕ => alg1 (n + 1)) (fun n => le_of_lt (alg1_pos (n + 1)))]
  have hmono : Monotone (fun N : ℕ => ∑ n ∈ Finset.range N, alg1 (n + 1)) := by
    intro a b hab
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
      (fun i _ _ => le_of_lt (alg1_pos (i + 1)))
  have hsub : Tendsto (fun M : ℕ =>
      ∑ n ∈ Finset.range (2 ^ (M + 1) - 1), alg1 (n + 1)) atTop atTop := by
    have hfun : (fun M : ℕ =>
        ∑ n ∈ Finset.range (2 ^ (M + 1) - 1), alg1 (n + 1)) =
        fun M : ℕ => ∑ i ∈ Finset.range (M + 1), (1 : ℝ) / ((i : ℝ) + 1) := by
      funext M
      exact prefix_eq_harmonic M
    rw [hfun]
    exact Real.tendsto_sum_range_one_div_nat_succ_atTop.comp (tendsto_add_atTop_nat 1)
  let u : ℕ → ℝ := fun N => ∑ n ∈ Finset.range N, alg1 (n + 1)
  let φ : ℕ → ℕ := fun M => 2 ^ (M + 1) - 1
  have hφ : Tendsto φ atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    refine ⟨B, fun M hM => ?_⟩
    have hlt : M + 1 < 2 ^ (M + 1) := Nat.lt_two_pow_self (n := M + 1)
    dsimp [φ]
    omega
  have hcomp : Tendsto (u ∘ φ) atTop atTop := by
    simpa [u, φ, Function.comp_def] using hsub
  exact tendsto_atTop_of_monotone_of_subseq hmono hcomp

theorem p1_1 : p1_1_stmt := by
  unfold p1_1_stmt
  intro H
  have hpos : ∀ n : ℕ, 0 < alg1 (n + 1) := fun n => alg1_pos (n + 1)
  have hlim : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * alg1 (n + 1))
      atTop (𝓝 0) := tendsto_mul_alg1_shift
  exact not_summable_alg1 (H alg1 hpos hlim)

end

end awesome_exams.ma127.final.y2019_spring.p1_1
