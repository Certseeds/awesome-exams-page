module

public import awesome_exams.ma212.final.y2020_spring.p2_6.statement
import Aesop.Main
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2020_spring.p2_6

public section

open MeasureTheory ProbabilityTheory
open scoped unitInterval

private lemma hasLaw_cast_binomial (n : ℕ) (p : I) :
    HasLaw (fun k : ℕ => (k : ℝ)) ((binomial n p).map (Nat.cast : ℕ → ℝ)) (binomial n p) := by
  apply hasLaw_map
  fun_prop

private lemma int_k_eq (n : ℕ) (p : I) :
    ∫ k : ℕ, (k : ℝ) ∂binomial n p = (p : ℝ) * (n : ℝ) := by
  have hlaw : HasLaw (fun k : ℕ => (k : ℝ))
      ((binomial n p).map (Nat.cast : ℕ → ℝ)) (binomial n p) :=
    hasLaw_cast_binomial n p
  simpa using integral_of_hasLaw_binomial (P := binomial n p)
    (X := fun k : ℕ => (k : ℝ)) hlaw

private lemma sum_k_range (n : ℕ) (p : I) :
    (∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) * (k : ℝ)) =
    (n : ℝ) * (p : ℝ) := by
  have h := int_k_eq n p
  rw [integral_binomial, ← n.range_succ_eq_Iic] at h
  simpa [smul_eq_mul, mul_comm] using h

private lemma sum_k2_range (n : ℕ) (p : I) :
    (∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) * (k : ℝ) ^ 2) =
    (n : ℝ) * (p : ℝ) + (n : ℝ) * ((n : ℝ) - 1) * (p : ℝ) ^ 2 := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ']
    have hf0 : ((m + 1).choose 0 : ℝ) * (p : ℝ) ^ 0 * (1 - (p : ℝ)) ^ (m + 1 - 0) *
        ((0 : ℕ) : ℝ) ^ 2 = 0 := by norm_num
    rw [hf0, add_zero]
    have hterm : ∀ k ∈ Finset.range (m + 1),
        ((m + 1).choose (k + 1) : ℝ) * (p : ℝ) ^ (k + 1) *
          (1 - (p : ℝ)) ^ (m + 1 - (k + 1)) * ((k + 1 : ℕ) : ℝ) ^ 2 =
        (p : ℝ) * ((m : ℝ) + 1) *
          (((m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) * (k : ℝ)) +
           ((m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k))) := by
      intro k hk
      have hchoose : (((m + 1).choose (k + 1) : ℕ) : ℝ) * ((k : ℝ) + 1) =
          ((m.choose k : ℕ) : ℝ) * ((m : ℝ) + 1) := by
        have hnat := Nat.add_one_mul_choose_eq m k
        have hcast : (((m + 1) * m.choose k : ℕ) : ℝ) =
            ((((m + 1).choose (k + 1)) * (k + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hcast
        linarith
      have hpow : (p : ℝ) ^ (k + 1) = (p : ℝ) * (p : ℝ) ^ k := by rw [pow_succ']
      push_cast
      rw [hpow]
      calc
        (((m + 1).choose (k + 1) : ℝ) * ((p : ℝ) * (p : ℝ) ^ k) *
            (1 - (p : ℝ)) ^ (m - k) * ((k : ℝ) + 1) ^ 2)
            = ((((m + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1)) * ((k : ℝ) + 1) *
                ((p : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k))) := by ring
        _ = (((m.choose k : ℝ) * ((m : ℝ) + 1)) * ((k : ℝ) + 1) *
                ((p : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k))) := by rw [hchoose]
        _ = (p : ℝ) * ((m : ℝ) + 1) *
              (((m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) * (k : ℝ)) +
               ((m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k))) := by ring
    rw [Finset.sum_congr rfl hterm]
    rw [← Finset.mul_sum]
    rw [Finset.sum_add_distrib]
    rw [sum_k_range m p]
    have hbin : (∑ k ∈ Finset.range (m + 1),
        (m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k)) = 1 := by
      have h := add_pow (p : ℝ) (1 - (p : ℝ)) m
      have h1 : (p : ℝ) + (1 - (p : ℝ)) = 1 := by ring
      rw [h1, one_pow] at h
      simpa [mul_comm, mul_left_comm, mul_assoc] using h.symm
    rw [hbin]
    push_cast
    ring

private lemma variance26_eq (n : ℕ) (p : I) :
    ∫ k : ℕ, ((k : ℝ) - (p : ℝ) * (n : ℝ)) ^ 2 ∂binomial n p =
      (p : ℝ) * (n : ℝ) * (1 - (p : ℝ)) := by
  rw [integral_binomial, ← n.range_succ_eq_Iic]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (↑(n.choose k) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) •
        (((k : ℝ) - (p : ℝ) * (n : ℝ)) ^ 2) =
      ((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) * (k : ℝ) ^ 2 -
        2 * ((p : ℝ) * (n : ℝ)) *
          ((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) * (k : ℝ)) +
        ((p : ℝ) * (n : ℝ)) ^ 2 *
          ((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) := by
    intro k hk
    rw [smul_eq_mul]
    ring
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [sum_k2_range n p]
  have hbin : (∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) = 1 := by
    have h := add_pow (p : ℝ) (1 - (p : ℝ)) n
    have h1 : (p : ℝ) + (1 - (p : ℝ)) = 1 := by ring
    rw [h1, one_pow] at h
    simpa [mul_comm, mul_left_comm, mul_assoc] using h.symm
  simp_rw [← Finset.mul_sum]
  rw [sum_k_range n p, hbin]
  ring

private lemma mean26_formula (n : ℕ) (p : I) :
    mean26 n p = (p : ℝ) * (n : ℝ) := by
  unfold mean26
  exact int_k_eq n p

private lemma variance26_formula (n : ℕ) (p : I) :
    variance26 n p = (p : ℝ) * (n : ℝ) * (1 - (p : ℝ)) := by
  unfold variance26
  rw [mean26_formula]
  exact variance26_eq n p

theorem p2_6 : p2_6_stmt := by
  intro n p hm hv
  rw [mean26_formula] at hm
  rw [variance26_formula] at hv
  have hp : (p : ℝ) = 1 / 2 := by
    have hv' : 2 * (1 - (p : ℝ)) = 1 := by
      rw [hm] at hv
      exact hv
    linarith
  have hnR : (n : ℝ) = 4 := by
    rw [hp] at hm
    linarith
  have hn : n = 4 := by exact_mod_cast hnR
  refine ⟨hn, hp, ?_⟩
  subst hn
  have hT : ({k : ℕ | 1 < k} : Set ℕ) = ({0, 1} : Set ℕ)ᶜ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or]
    omega
  rw [hT, measureReal_compl (by measurability), probReal_univ]
  have h01 : (binomial 4 p).real ({0, 1} : Set ℕ) =
      (binomial 4 p).real ({0} : Set ℕ) + (binomial 4 p).real ({1} : Set ℕ) := by
    rw [show ({0, 1} : Set ℕ) = ({0} : Set ℕ) ∪ {1} by ext k; simp [or_comm]]
    rw [measureReal_union (by simp) (measurableSet_singleton (1 : ℕ))]
  rw [h01, binomial_real_zero, binomial_real_singleton]
  simp [hp]
  norm_num

end

end awesome_exams.ma212.final.y2020_spring.p2_6
