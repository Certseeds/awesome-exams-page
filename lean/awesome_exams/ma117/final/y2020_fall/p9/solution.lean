module

public import awesome_exams.ma117.final.y2020_fall.p9.statement

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2020_fall.p9

open MeasureTheory
open scoped BigOperators

public section

private lemma sum_range_succ_eq_sum_Icc (f : ℕ → ℝ) :
    ∀ m : ℕ, (∑ k ∈ Finset.range m, f (k + 1)) = ∑ j ∈ Finset.Icc 1 m, f j
  | 0 => by simp
  | m + 1 => by
      rw [Finset.sum_range_succ, sum_range_succ_eq_sum_Icc f m]
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos m) f]

private lemma floor_eq_of_mem_Ioo {k : ℕ} {x : ℝ} (hx : x ∈ Set.Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ)) :
    ((Int.floor (x + 1) : ℤ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by
  have hx1 : (k : ℝ) < x := hx.1
  have hx2 : x < (k : ℝ) + 1 := by
    have hx2' := hx.2
    rw [show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring] at hx2'
    exact hx2'
  have hfloor : Int.floor (x + 1) = (k : ℤ) + 1 := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  rw [hfloor]
  push_cast
  ring

private lemma floor_cos_eqOn (n m k : ℕ) :
    Set.EqOn
      (fun x : ℝ => Real.cos (2 * Real.pi * (n : ℝ) * ((Int.floor (x + 1) : ℤ) : ℝ) / (m : ℝ)))
      (fun _ : ℝ => Real.cos (2 * Real.pi * (n : ℝ) * (((k + 1 : ℕ) : ℝ)) / (m : ℝ)))
      (Set.uIoo (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
  intro x hx
  have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  rw [Set.uIoo_of_le hle] at hx
  dsimp only
  rw [floor_eq_of_mem_Ioo hx]

private lemma integral_unit_floor_cos (n m k : ℕ) :
    (∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ),
      Real.cos (2 * Real.pi * (n : ℝ) * ((Int.floor (x + 1) : ℤ) : ℝ) / (m : ℝ))) =
      Real.cos (2 * Real.pi * (n : ℝ) * (((k + 1 : ℕ) : ℝ)) / (m : ℝ)) := by
  rw [intervalIntegral.integral_congr_uIoo (floor_cos_eqOn n m k)]
  rw [intervalIntegral.integral_const]
  simp [Nat.cast_add, Nat.cast_one]

private lemma intervalIntegrable_unit_floor_cos (n m k : ℕ) :
    IntervalIntegrable
      (fun x : ℝ => Real.cos (2 * Real.pi * (n : ℝ) * ((Int.floor (x + 1) : ℤ) : ℝ) / (m : ℝ)))
      volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
  have h := intervalIntegrable_congr_uIoo (μ := volume) (f := fun x : ℝ =>
      Real.cos (2 * Real.pi * (n : ℝ) * ((Int.floor (x + 1) : ℤ) : ℝ) / (m : ℝ)))
      (g := fun _ : ℝ => Real.cos (2 * Real.pi * (n : ℝ) * (((k + 1 : ℕ) : ℝ)) / (m : ℝ)))
      (a := (k : ℝ)) (b := ((k + 1 : ℕ) : ℝ)) (floor_cos_eqOn n m k)
  exact h.mpr intervalIntegrable_const

private lemma integral_floor_cos (n m : ℕ) :
    (∫ x in (0 : ℝ)..(m : ℝ),
      Real.cos (2 * Real.pi * (n : ℝ) * ((Int.floor (x + 1) : ℤ) : ℝ) / (m : ℝ))) =
      ∑ j ∈ Finset.Icc 1 m,
        Real.cos (2 * Real.pi * (n : ℝ) * (j : ℝ) / (m : ℝ)) := by
  let F : ℝ → ℝ := fun x =>
    Real.cos (2 * Real.pi * (n : ℝ) * ((Int.floor (x + 1) : ℤ) : ℝ) / (m : ℝ))
  have hint : ∀ k < m, IntervalIntegrable F volume ((fun k : ℕ => (k : ℝ)) k)
      ((fun k : ℕ => (k : ℝ)) (k + 1)) := by
    intro k _hk
    exact intervalIntegrable_unit_floor_cos n m k
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k : ℕ => (k : ℝ)) (f := F) (n := m) hint
  have hsum' : (∑ k ∈ Finset.range m, ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), F x) =
      ∫ x in (0 : ℝ)..(m : ℝ), F x := by
    simpa using hsum
  rw [← hsum']
  have hleft' : (∑ k ∈ Finset.range m, ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), F x) =
      ∑ k ∈ Finset.range m,
        Real.cos (2 * Real.pi * (n : ℝ) * (((k + 1 : ℕ) : ℝ)) / (m : ℝ)) := by
    apply Finset.sum_congr rfl
    intro k _hk
    exact integral_unit_floor_cos n m k
  rw [hleft']
  rw [sum_range_succ_eq_sum_Icc (fun j : ℕ =>
    Real.cos (2 * Real.pi * (n : ℝ) * (j : ℝ) / (m : ℝ))) m]

private lemma sin_pi_mul_div_ne_zero {n m : ℕ} (hm : 0 < m) (hndvd : ¬ m ∣ n) :
    Real.sin (Real.pi * (n : ℝ) / (m : ℝ)) ≠ 0 := by
  intro h0
  rw [Real.sin_eq_zero_iff] at h0
  rcases h0 with ⟨k, hk⟩
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hm)
  have hk_eq : (k : ℝ) * (m : ℝ) = (n : ℝ) := by
    have hmul : ((k : ℝ) * Real.pi) * (m : ℝ) = (Real.pi * (n : ℝ) / (m : ℝ)) * (m : ℝ) := by
      rw [hk]
    rw [div_mul_cancel₀ _ hmR] at hmul
    have hcomm : (k : ℝ) * (m : ℝ) * Real.pi = (n : ℝ) * Real.pi := by
      calc (k : ℝ) * (m : ℝ) * Real.pi = ((k : ℝ) * Real.pi) * (m : ℝ) := by ring
        _ = Real.pi * (n : ℝ) := hmul
        _ = (n : ℝ) * Real.pi := by ring
    exact mul_right_cancel₀ hpi hcomm
  have hk_nonneg : 0 ≤ k := by
    by_contra hneg
    have hklt : k < 0 := lt_of_not_ge hneg
    have hmposR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hprodneg : (k : ℝ) * (m : ℝ) < 0 :=
      mul_neg_of_neg_of_pos (show (k : ℝ) < 0 by exact_mod_cast hklt) hmposR
    have hnnonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith [hk_eq, hprodneg, hnnonneg]
  have htoNat : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg hk_nonneg)
  rw [← htoNat] at hk_eq
  have hnat : k.toNat * m = n := by exact_mod_cast hk_eq
  exact hndvd ⟨k.toNat, by rw [mul_comm, hnat]⟩

private lemma sum_cos_div (n m : ℕ) (hm : 0 < m) :
    (∑ j ∈ Finset.Icc 1 m,
        Real.cos (2 * Real.pi * (n : ℝ) * (j : ℝ) / (m : ℝ))) =
      if m ∣ n then (m : ℝ) else 0 := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hm)
  by_cases hdvd : m ∣ n
  · have hdvd' := hdvd
    obtain ⟨t, ht⟩ := hdvd
    have hcos : ∀ j ∈ Finset.Icc 1 m,
        Real.cos (2 * Real.pi * (n : ℝ) * (j : ℝ) / (m : ℝ)) = 1 := by
      intro j _hj
      have harg : 2 * Real.pi * (n : ℝ) * (j : ℝ) / (m : ℝ) =
          ((t * j : ℕ) : ℝ) * (2 * Real.pi) := by
        rw [ht]
        push_cast
        field_simp [hmR]
      rw [harg, Real.cos_nat_mul_two_pi]
    rw [Finset.sum_congr rfl hcos]
    simp [hdvd']
  · have hsin_ne : Real.sin ((2 * Real.pi * (n : ℝ) / (m : ℝ)) / 2) ≠ 0 := by
      have harg : (2 * Real.pi * (n : ℝ) / (m : ℝ)) / 2 =
          Real.pi * (n : ℝ) / (m : ℝ) := by
        field_simp [hmR]
      rw [harg]
      exact sin_pi_mul_div_ne_zero hm hdvd
    have hsum_eq : (∑ j ∈ Finset.Icc 1 m,
        Real.cos (2 * Real.pi * (n : ℝ) * (j : ℝ) / (m : ℝ))) =
        ∑ i ∈ Finset.range m,
          Real.cos ((2 * Real.pi * (n : ℝ) / (m : ℝ)) * (i : ℝ) +
            (2 * Real.pi * (n : ℝ) / (m : ℝ))) := by
      rw [← sum_range_succ_eq_sum_Icc (fun j : ℕ =>
        Real.cos (2 * Real.pi * (n : ℝ) * (j : ℝ) / (m : ℝ))) m]
      apply Finset.sum_congr rfl
      intro i _hi
      have harg : 2 * Real.pi * (n : ℝ) * (((i + 1 : ℕ) : ℝ)) / (m : ℝ) =
          (2 * Real.pi * (n : ℝ) / (m : ℝ)) * (i : ℝ) +
            (2 * Real.pi * (n : ℝ) / (m : ℝ)) := by
        push_cast
        field_simp [hmR]
      rw [harg]
    rw [hsum_eq]
    simp only [hdvd, ↓reduceIte]
    have hmul := Real.sin_mul_sum_cos m (2 * Real.pi * (n : ℝ) / (m : ℝ))
      (2 * Real.pi * (n : ℝ) / (m : ℝ))
    have harg2 : ((m : ℝ) * (2 * Real.pi * (n : ℝ) / (m : ℝ))) / 2 =
        (n : ℝ) * Real.pi := by
      field_simp [hmR]
    rw [harg2, Real.sin_nat_mul_pi, zero_mul] at hmul
    rcases mul_eq_zero.mp hmul with hleft | hright
    · exact absurd hleft hsin_ne
    · exact hright

private lemma divisor_2021_cases {m : ℕ} (hd : m ∣ 2021) :
    m = 1 ∨ m = 43 ∨ m = 47 ∨ m = 2021 := by
  have h43 : Nat.Prime 43 := by norm_num
  have h47 : Nat.Prime 47 := by norm_num
  have hprod : (2021 : ℕ) = 43 * 47 := by norm_num
  rw [hprod] at hd
  by_cases h43m : 43 ∣ m
  · obtain ⟨k, hk⟩ := h43m
    rw [hk] at hd
    have hkdvd : k ∣ 47 :=
      (mul_dvd_mul_iff_left (by norm_num : (43 : ℕ) ≠ 0)).mp hd
    rcases (Nat.dvd_prime h47).mp hkdvd with hk1 | hk47
    · right; left; rw [hk, hk1]
    · right; right; right; rw [hk, hk47]
  · have hcop : Nat.Coprime m 43 := by
      have h1 : Nat.Coprime 43 m := (h43.coprime_iff_not_dvd).mpr h43m
      exact Nat.coprime_comm.mp h1
    have hmdvd47 : m ∣ 47 := hcop.dvd_of_dvd_mul_left hd
    rcases (Nat.dvd_prime h47).mp hmdvd47 with hm1 | hm47
    · left; exact hm1
    · right; right; left; exact hm47

theorem p9 : p9_stmt := by
  unfold p9_stmt
  unfold f9
  have hcong : ∀ m : ℕ, m ∈ Finset.Icc 1 2021 →
      (∫ x in (0 : ℝ)..(m : ℝ),
        Real.cos (2 * Real.pi * (((2021 : ℕ) : ℝ)) * ((Int.floor (x + 1) : ℤ) : ℝ) / (m : ℝ))) =
      ∑ j ∈ Finset.Icc 1 m,
        Real.cos (2 * Real.pi * (((2021 : ℕ) : ℝ)) * (j : ℝ) / (m : ℝ)) := by
    intro m _hm
    exact integral_floor_cos 2021 m
  rw [Finset.sum_congr rfl hcong]
  have hcong2 : ∀ m : ℕ, m ∈ Finset.Icc 1 2021 →
      (∑ j ∈ Finset.Icc 1 m,
        Real.cos (2 * Real.pi * (((2021 : ℕ) : ℝ)) * (j : ℝ) / (m : ℝ))) =
      (if m ∣ 2021 then (m : ℝ) else 0) := by
    intro m hm
    have hmpos : 0 < m := by
      rw [Finset.mem_Icc] at hm
      exact lt_of_lt_of_le (by norm_num) hm.1
    exact sum_cos_div 2021 m hmpos
  rw [Finset.sum_congr rfl hcong2]
  have hset : (Finset.Icc 1 2021).filter (fun m : ℕ => m ∣ 2021) = {1, 43, 47, 2021} := by
    ext m
    constructor
    · intro hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      rcases divisor_2021_cases hm.2 with h | h | h | h <;> simp [h]
    · intro hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rw [Finset.mem_filter, Finset.mem_Icc]
      rcases hm with rfl | rfl | rfl | rfl <;> constructor <;> norm_num
  rw [← Finset.sum_filter]
  rw [hset]
  simp [Finset.sum_insert]
  norm_num

end

end awesome_exams.ma117.final.y2020_fall.p9
