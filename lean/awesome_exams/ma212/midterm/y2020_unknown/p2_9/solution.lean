module

public import awesome_exams.ma212.midterm.y2020_unknown.p2_9.statement
import Aesop.Main
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Topology.UniformSpace.Uniformizable

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2020_unknown.p2_9

open MeasureTheory ProbabilityTheory
open scoped unitInterval

@[expose] public section

private lemma vandermonde_weighted (n m k : ℕ) (p : ℝ) :
    (∑ i ∈ Finset.range (k + 1),
      ((n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i)) *
      ((m.choose (k - i) : ℝ) * p ^ (k - i) * (1 - p) ^ (m - (k - i))))
    = ((n + m).choose k : ℝ) * p ^ k * (1 - p) ^ (n + m - k) := by
  let f : ℕ → ℝ := fun i =>
    ((n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i)) *
    ((m.choose (k - i) : ℝ) * p ^ (k - i) * (1 - p) ^ (m - (k - i)))
  let S := (Finset.range (k + 1)).filter (fun i => i ≤ n ∧ k - i ≤ m)
  have hzero_out : ∀ i ∈ Finset.range (k + 1), i ∉ S → f i = 0 := by
    intro i hi hnot
    have hnot' : ¬ (i ≤ n ∧ k - i ≤ m) := by
      intro hcond
      have hmem : i ∈ S := by
        simp only [S, Finset.mem_filter]
        exact ⟨hi, hcond⟩
      exact hnot hmem
    rcases not_and_or.mp hnot' with hn | hm
    · have hc : n.choose i = 0 := Nat.choose_eq_zero_of_lt (not_le.mp hn)
      simp [f, hc]
    · have hc : m.choose (k - i) = 0 := Nat.choose_eq_zero_of_lt (not_le.mp hm)
      simp [f, hc]
  have hsumS : (∑ i ∈ Finset.range (k + 1), f i) = ∑ i ∈ S, f i :=
    (Finset.sum_subset (Finset.filter_subset _ _) hzero_out).symm
  have hterm : ∀ i ∈ S, f i =
      ((n.choose i : ℝ) * (m.choose (k - i) : ℝ)) *
      (p ^ k * (1 - p) ^ (n + m - k)) := by
    intro i hi
    simp only [S, Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨hik, hin, him⟩ := hi
    have hikle : i ≤ k := Nat.lt_succ_iff.mp hik
    have hp_pow : p ^ i * p ^ (k - i) = p ^ k := by
      rw [← pow_add]
      congr 1
      omega
    have hq_pow : (1 - p) ^ (n - i) * (1 - p) ^ (m - (k - i)) =
        (1 - p) ^ (n + m - k) := by
      rw [← pow_add]
      congr 1
      omega
    simp only [f]
    calc
      ((n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i)) *
          ((m.choose (k - i) : ℝ) * p ^ (k - i) * (1 - p) ^ (m - (k - i)))
          = (n.choose i : ℝ) * (m.choose (k - i) : ℝ) *
              (p ^ i * p ^ (k - i)) *
              ((1 - p) ^ (n - i) * (1 - p) ^ (m - (k - i))) := by ring
      _ = ((n.choose i : ℝ) * (m.choose (k - i) : ℝ)) *
              (p ^ k * (1 - p) ^ (n + m - k)) := by
            rw [hp_pow, hq_pow]
            ring
  have hsum_factor : ∑ i ∈ S, f i =
      (∑ i ∈ S, (n.choose i : ℝ) * (m.choose (k - i) : ℝ)) *
        (p ^ k * (1 - p) ^ (n + m - k)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl hterm
  have hvand : ∑ i ∈ S, (n.choose i : ℝ) * (m.choose (k - i) : ℝ) =
      ((n + m).choose k : ℝ) := by
    have hnat : (n + m).choose k =
        ∑ i ∈ Finset.range (k + 1), n.choose i * m.choose (k - i) := by
      calc
        (n + m).choose k = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
            n.choose ij.1 * m.choose ij.2 := Nat.add_choose_eq n m k
        _ = ∑ i ∈ Finset.range (k + 1), n.choose i * m.choose (k - i) :=
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun i j => n.choose i * m.choose j) k
    have hfull : ∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ) * (m.choose (k - i) : ℝ) =
        ((n + m).choose k : ℝ) := by
      rw [hnat]
      push_cast
      rfl
    rw [← hfull]
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro i hi hnot
    have hnot' : ¬ (i ≤ n ∧ k - i ≤ m) := by
      intro hcond
      have hmem : i ∈ S := by
        simp only [S, Finset.mem_filter]
        exact ⟨hi, hcond⟩
      exact hnot hmem
    rcases not_and_or.mp hnot' with hn | hm
    · simp [Nat.choose_eq_zero_of_lt (not_le.mp hn)]
    · simp [Nat.choose_eq_zero_of_lt (not_le.mp hm)]
  rw [hsumS, hsum_factor, hvand]
  ring

theorem p2_9 : p2_9_stmt := by
  intro n m p
  haveI hprob : IsProbabilityMeasure (sumBinomialLaw29 n m p) := by
    unfold sumBinomialLaw29
    infer_instance
  apply Measure.ext_of_measureReal_singleton
  intro k
  rw [ProbabilityTheory.binomial_real_singleton (n + m) k p]
  unfold sumBinomialLaw29
  have hmeas : Measurable (fun q : ℕ × ℕ => q.1 + q.2) := measurable_fst.add measurable_snd
  rw [map_measureReal_apply (μ := (binomial n p).prod (binomial m p))
    (f := fun q : ℕ × ℕ => q.1 + q.2) hmeas (measurableSet_singleton k)]
  have hT : (fun q : ℕ × ℕ => q.1 + q.2) ⁻¹' {k} =
      ⋃ i ∈ Finset.range (k + 1), ({i} ×ˢ {k - i} : Set (ℕ × ℕ)) := by
    ext q
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_prod,
      Finset.mem_range]
    constructor
    · intro hq
      refine ⟨q.1, ?_, rfl, ?_⟩ <;> omega
    · rintro ⟨i, hi, h1, h2⟩
      omega
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (k + 1)))
      (fun i : ℕ => ({i} ×ˢ {k - i} : Set (ℕ × ℕ))) := by
    intro i hi j hj hij
    rw [Function.onFun, Set.disjoint_left]
    intro q hqi hqj
    simp only [Set.mem_prod, Set.mem_singleton_iff] at hqi hqj
    exact hij (hqi.1.symm.trans hqj.1)
  rw [hT, measureReal_biUnion_finset hdisj (fun i _ => MeasurableSet.of_discrete)]
  simp only [measureReal_prod_prod, ProbabilityTheory.binomial_real_singleton]
  exact vandermonde_weighted n m k (p : ℝ)

end

end awesome_exams.ma212.midterm.y2020_unknown.p2_9
