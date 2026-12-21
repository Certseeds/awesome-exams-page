module

public import awesome_exams.ma127.final.y2023_fall.p5.statement

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2023_fall.p5

public section

private lemma rpow_five_halves (x : ℝ) (hx : 0 ≤ x) :
    x ^ (5 / 2 : ℝ) = (x ^ 2) ^ (5 / 4 : ℝ) := by
  have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  rw [show (5 / 2 : ℝ) = 2 * (5 / 4 : ℝ) by norm_num, Real.rpow_mul hx, h2, Real.rpow_natCast]

private lemma minValue5_eq :
    minValue5 = 3 * (1 / 3 : ℝ) ^ (5 / 4 : ℝ) := by
  unfold minValue5
  have h3 : (0 : ℝ) ≤ 3 := by norm_num
  have h3pos : (0 : ℝ) < 3 := by norm_num
  calc
    (1 : ℝ) / Real.sqrt (Real.sqrt 3) = 1 / (Real.sqrt 3) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
    _ = 1 / ((3 : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
    _ = 1 / (3 : ℝ) ^ ((1 / 2 : ℝ) * (1 / 2 : ℝ)) := by
      rw [Real.rpow_mul h3]
    _ = 1 / (3 : ℝ) ^ (1 / 4 : ℝ) := by norm_num
    _ = (3 : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [one_div, Real.rpow_neg h3]
    _ = 3 * (1 / 3 : ℝ) ^ (5 / 4 : ℝ) := by
      rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 1) h3 (5 / 4 : ℝ), Real.one_rpow]
      rw [show (3 : ℝ) * (1 / 3 ^ (5 / 4 : ℝ)) = (3 : ℝ) ^ (1 : ℝ) / 3 ^ (5 / 4 : ℝ) by
        rw [Real.rpow_one]; ring]
      rw [← Real.rpow_sub h3pos (1 : ℝ) (5 / 4 : ℝ)]
      norm_num

private lemma half_rpow_eq :
    (1 / 3 : ℝ) ^ (5 / 4 : ℝ) = (1 / Real.sqrt 3 : ℝ) ^ (5 / 2 : ℝ) := by
  rw [rpow_five_halves _ (by positivity)]
  congr 1
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

private lemma f5_eq_sum_sq (p : P3) (h0 : 0 ≤ p 0) (h1 : 0 ≤ p 1) (h2 : 0 ≤ p 2) :
    f5 p = (p 0 ^ 2) ^ (5 / 4 : ℝ) + (p 1 ^ 2) ^ (5 / 4 : ℝ) +
      (p 2 ^ 2) ^ (5 / 4 : ℝ) := by
  unfold f5 exponent5
  rw [rpow_five_halves (p 0) h0, rpow_five_halves (p 1) h1, rpow_five_halves (p 2) h2]

private lemma minPoint5_mem : minPoint5 ∈ domain5 := by
  unfold domain5 sphere5 octant5
  simp [minPoint5]
  norm_num

private lemma maxPoint5a_mem : maxPoint5a ∈ domain5 := by
  unfold domain5 sphere5 octant5
  simp [maxPoint5a]

private lemma maxPoint5b_mem : maxPoint5b ∈ domain5 := by
  unfold domain5 sphere5 octant5
  simp [maxPoint5b]

private lemma maxPoint5c_mem : maxPoint5c ∈ domain5 := by
  unfold domain5 sphere5 octant5
  simp [maxPoint5c]

private lemma f5_minPoint5 : f5 minPoint5 = minValue5 := by
  rw [minValue5_eq]
  unfold f5 minPoint5 exponent5
  change (1 / Real.sqrt 3 : ℝ) ^ (5 / 2 : ℝ) +
      (1 / Real.sqrt 3 : ℝ) ^ (5 / 2 : ℝ) +
      (1 / Real.sqrt 3 : ℝ) ^ (5 / 2 : ℝ) =
    3 * (1 / 3 : ℝ) ^ (5 / 4 : ℝ)
  rw [← half_rpow_eq]
  ring

private lemma f5_maxPoint5a : f5 maxPoint5a = maxValue5 := by
  unfold f5 maxValue5 maxPoint5a exponent5
  simp [Real.zero_rpow (by norm_num : (5 / 2 : ℝ) ≠ 0)]

private lemma f5_maxPoint5b : f5 maxPoint5b = maxValue5 := by
  unfold f5 maxValue5 maxPoint5b exponent5
  simp [Real.zero_rpow (by norm_num : (5 / 2 : ℝ) ≠ 0)]

private lemma f5_maxPoint5c : f5 maxPoint5c = maxValue5 := by
  unfold f5 maxValue5 maxPoint5c exponent5
  simp [Real.zero_rpow (by norm_num : (5 / 2 : ℝ) ≠ 0)]

private lemma f5_bounds (p : P3) (hp : p ∈ domain5) :
    minValue5 ≤ f5 p ∧ f5 p ≤ maxValue5 := by
  unfold domain5 sphere5 octant5 at hp
  rcases hp with ⟨hsphere, h0, h1, h2⟩
  let u : Fin 3 → ℝ := fun i => p i ^ 2
  have hu_nonneg : ∀ i : Fin 3, 0 ≤ u i := fun i => sq_nonneg (p i)
  have hu_sum : ∑ i : Fin 3, u i = 1 := by
    simpa [u, Fin.sum_univ_three] using hsphere
  have hu_sum3 : u 0 + u 1 + u 2 = 1 := by
    simpa [Fin.sum_univ_three] using hu_sum
  have hu_le_one : ∀ i : Fin 3, u i ≤ 1 := by
    intro i
    have hle : u i ≤ ∑ j : Fin 3, u j :=
      Finset.single_le_sum (fun j _ => hu_nonneg j) (Finset.mem_univ i)
    rwa [hu_sum] at hle
  have hf_eq : f5 p = (p 0 ^ 2) ^ (5 / 4 : ℝ) + (p 1 ^ 2) ^ (5 / 4 : ℝ) +
      (p 2 ^ 2) ^ (5 / 4 : ℝ) := f5_eq_sum_sq p h0 h1 h2
  constructor
  · have hJ := (strictConvexOn_rpow (p := (5 / 4 : ℝ)) (by norm_num)).convexOn.map_sum_le
      (t := Finset.univ) (w := fun _ : Fin 3 => (1 / 3 : ℝ)) (p := u)
      (by intro i _; norm_num)
      (by simp)
      (by intro i _; exact Set.mem_Ici.mpr (hu_nonneg i))
    simp only [Fin.sum_univ_three, smul_eq_mul] at hJ
    have hleft : (1 / 3 : ℝ) * u 0 + (1 / 3 : ℝ) * u 1 + (1 / 3 : ℝ) * u 2 = 1 / 3 := by
      linarith [hu_sum3]
    rw [hleft] at hJ
    have hJ' : (1 / 3 : ℝ) ^ (5 / 4 : ℝ) ≤
        (u 0 ^ (5 / 4 : ℝ) + u 1 ^ (5 / 4 : ℝ) + u 2 ^ (5 / 4 : ℝ)) / 3 := by
      have hR : (1 / 3 : ℝ) * u 0 ^ (5 / 4 : ℝ) + (1 / 3 : ℝ) * u 1 ^ (5 / 4 : ℝ) +
          (1 / 3 : ℝ) * u 2 ^ (5 / 4 : ℝ) =
          (u 0 ^ (5 / 4 : ℝ) + u 1 ^ (5 / 4 : ℝ) + u 2 ^ (5 / 4 : ℝ)) / 3 := by ring
      rwa [hR] at hJ
    rw [minValue5_eq, hf_eq]
    have hlow : 3 * (1 / 3 : ℝ) ^ (5 / 4 : ℝ) ≤
        (p 0 ^ 2) ^ (5 / 4 : ℝ) + (p 1 ^ 2) ^ (5 / 4 : ℝ) +
          (p 2 ^ 2) ^ (5 / 4 : ℝ) := by
      have h := hJ'
      dsimp [u] at h
      linarith
    exact hlow
  · have hterm : ∀ i : Fin 3, u i ^ (5 / 4 : ℝ) ≤ u i := fun i =>
      Real.rpow_le_self_of_le_one (hu_nonneg i) (hu_le_one i) (by norm_num : (1 : ℝ) ≤ 5 / 4)
    have hup : u 0 ^ (5 / 4 : ℝ) + u 1 ^ (5 / 4 : ℝ) + u 2 ^ (5 / 4 : ℝ) ≤ u 0 + u 1 + u 2 := by
      have h0t := hterm 0
      have h1t := hterm 1
      have h2t := hterm 2
      linarith
    rw [hf_eq, maxValue5]
    have hsum_rpow : u 0 ^ (5 / 4 : ℝ) + u 1 ^ (5 / 4 : ℝ) + u 2 ^ (5 / 4 : ℝ) =
        (p 0 ^ 2) ^ (5 / 4 : ℝ) + (p 1 ^ 2) ^ (5 / 4 : ℝ) +
          (p 2 ^ 2) ^ (5 / 4 : ℝ) := rfl
    rw [← hsum_rpow]
    linarith

private lemma inv_sqrt_three_sq : (1 / Real.sqrt 3 : ℝ) ^ 2 = 1 / 3 := by
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

private lemma eq_inv_sqrt_three_of_sq (x : ℝ) (hx : 0 ≤ x) (hx2 : x ^ 2 = 1 / 3) :
    x = 1 / Real.sqrt 3 := by
  have hpos : (0 : ℝ) < 1 / Real.sqrt 3 :=
    div_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))
  have hsq : x ^ 2 = (1 / Real.sqrt 3 : ℝ) ^ 2 := by
    rw [hx2, inv_sqrt_three_sq]
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hsq) with h | h
  · exact h
  · rw [h] at hx
    linarith

private lemma f5_minValue_eq_imp (p : P3) (hp : p ∈ domain5) (hf : f5 p = minValue5) :
    p = minPoint5 := by
  unfold domain5 sphere5 octant5 at hp
  rcases hp with ⟨hsphere, h0, h1, h2⟩
  let u : Fin 3 → ℝ := fun i => p i ^ 2
  have hu_nonneg : ∀ i : Fin 3, 0 ≤ u i := fun i => sq_nonneg (p i)
  have hu_sum : ∑ i : Fin 3, u i = 1 := by
    simpa [u, Fin.sum_univ_three] using hsphere
  have hu_sum3 : u 0 + u 1 + u 2 = 1 := by
    simpa [Fin.sum_univ_three] using hu_sum
  have hleft : (1 / 3 : ℝ) * u 0 + (1 / 3 : ℝ) * u 1 + (1 / 3 : ℝ) * u 2 = 1 / 3 := by
    linarith [hu_sum3]
  have hEqJensen : (∑ i : Fin 3, (1 / 3 : ℝ) • u i) ^ (5 / 4 : ℝ) =
      ∑ i : Fin 3, (1 / 3 : ℝ) • (u i ^ (5 / 4 : ℝ)) := by
    simp only [Fin.sum_univ_three, smul_eq_mul]
    rw [hleft]
    have hR : (1 / 3 : ℝ) * u 0 ^ (5 / 4 : ℝ) + (1 / 3 : ℝ) * u 1 ^ (5 / 4 : ℝ) +
        (1 / 3 : ℝ) * u 2 ^ (5 / 4 : ℝ) =
        (1 / 3 : ℝ) * (u 0 ^ (5 / 4 : ℝ) + u 1 ^ (5 / 4 : ℝ) + u 2 ^ (5 / 4 : ℝ)) := by
      ring
    rw [hR, ← f5_eq_sum_sq p h0 h1 h2, hf, minValue5_eq]
    ring
  have hall := (strictConvexOn_rpow (p := (5 / 4 : ℝ)) (by norm_num)).map_sum_eq_iff_of_pos
      (t := Finset.univ) (w := fun _ : Fin 3 => (1 / 3 : ℝ)) (p := u)
      (by intro i _; norm_num)
      (by simp)
      (by intro i _; exact Set.mem_Ici.mpr (hu_nonneg i))
  have heq : ∀ ⦃j : Fin 3⦄, j ∈ Finset.univ → ∀ ⦃k : Fin 3⦄, k ∈ Finset.univ → u j = u k :=
    hall.mp hEqJensen
  have hu01 : u 0 = u 1 := heq (Finset.mem_univ 0) (Finset.mem_univ 1)
  have hu02 : u 0 = u 2 := heq (Finset.mem_univ 0) (Finset.mem_univ 2)
  have hu0eq : u 0 = 1 / 3 := by
    have hsum3 : u 0 + u 0 + u 0 = 1 := by
      have h := hu_sum3
      rw [← hu01, ← hu02] at h
      exact h
    linarith
  have hp0sq : p 0 ^ 2 = 1 / 3 := by simpa [u] using hu0eq
  have hp1sq : p 1 ^ 2 = 1 / 3 := by
    have : u 1 = 1 / 3 := by rw [← hu01]; exact hu0eq
    simpa [u] using this
  have hp2sq : p 2 ^ 2 = 1 / 3 := by
    have : u 2 = 1 / 3 := by rw [← hu02]; exact hu0eq
    simpa [u] using this
  have hp0 : p 0 = 1 / Real.sqrt 3 := eq_inv_sqrt_three_of_sq (p 0) h0 hp0sq
  have hp1 : p 1 = 1 / Real.sqrt 3 := eq_inv_sqrt_three_of_sq (p 1) h1 hp1sq
  have hp2 : p 2 = 1 / Real.sqrt 3 := eq_inv_sqrt_three_of_sq (p 2) h2 hp2sq
  funext i
  fin_cases i <;> simp [minPoint5, hp0, hp1, hp2]

private lemma point_of_sq_zero (x : ℝ) (h : x ^ 2 = 0) : x = 0 :=
  sq_eq_zero_iff.mp h

private lemma point_of_sq_one (x : ℝ) (hx : 0 ≤ x) (h : x ^ 2 = 1) : x = 1 := by
  rcases (sq_eq_one_iff.mp h) with h' | h'
  · exact h'
  · rw [h'] at hx
    linarith

private lemma eq_maxPoint5a_of_sq (p : P3) (hp0 : 0 ≤ p 0)
    (h0 : p 0 ^ 2 = 1) (h1 : p 1 ^ 2 = 0) (h2 : p 2 ^ 2 = 0) :
    p = maxPoint5a := by
  have e0 : p 0 = 1 := point_of_sq_one (p 0) hp0 h0
  have e1 : p 1 = 0 := point_of_sq_zero (p 1) h1
  have e2 : p 2 = 0 := point_of_sq_zero (p 2) h2
  funext i
  fin_cases i <;> simp [maxPoint5a, e0, e1, e2]

private lemma eq_maxPoint5b_of_sq (p : P3) (hp1 : 0 ≤ p 1)
    (h0 : p 0 ^ 2 = 0) (h1 : p 1 ^ 2 = 1) (h2 : p 2 ^ 2 = 0) :
    p = maxPoint5b := by
  have e0 : p 0 = 0 := point_of_sq_zero (p 0) h0
  have e1 : p 1 = 1 := point_of_sq_one (p 1) hp1 h1
  have e2 : p 2 = 0 := point_of_sq_zero (p 2) h2
  funext i
  fin_cases i <;> simp [maxPoint5b, e0, e1, e2]

private lemma eq_maxPoint5c_of_sq (p : P3) (hp2 : 0 ≤ p 2)
    (h0 : p 0 ^ 2 = 0) (h1 : p 1 ^ 2 = 0) (h2 : p 2 ^ 2 = 1) :
    p = maxPoint5c := by
  have e0 : p 0 = 0 := point_of_sq_zero (p 0) h0
  have e1 : p 1 = 0 := point_of_sq_zero (p 1) h1
  have e2 : p 2 = 1 := point_of_sq_one (p 2) hp2 h2
  funext i
  fin_cases i <;> simp [maxPoint5c, e0, e1, e2]

private lemma f5_maxValue_eq_imp (p : P3) (hp : p ∈ domain5) (hf : f5 p = maxValue5) :
    p = maxPoint5a ∨ p = maxPoint5b ∨ p = maxPoint5c := by
  unfold domain5 sphere5 octant5 at hp
  rcases hp with ⟨hsphere, hn0, hn1, hn2⟩
  let u : Fin 3 → ℝ := fun i => p i ^ 2
  have hu_nonneg : ∀ i : Fin 3, 0 ≤ u i := fun i => sq_nonneg (p i)
  have hu_sum : u 0 + u 1 + u 2 = 1 := by
    simpa [u, Fin.sum_univ_three] using hsphere
  have hu_le_one : ∀ i : Fin 3, u i ≤ 1 := by
    intro i
    have hsum : ∑ j : Fin 3, u j = 1 := by simpa [Fin.sum_univ_three] using hu_sum
    have hle : u i ≤ ∑ j : Fin 3, u j :=
      Finset.single_le_sum (fun j _ => hu_nonneg j) (Finset.mem_univ i)
    rwa [hsum] at hle
  have hterm : ∀ i : Fin 3, u i ^ (5 / 4 : ℝ) ≤ u i := fun i =>
    Real.rpow_le_self_of_le_one (hu_nonneg i) (hu_le_one i) (by norm_num : (1 : ℝ) ≤ 5 / 4)
  have hsum_rpow : u 0 ^ (5 / 4 : ℝ) + u 1 ^ (5 / 4 : ℝ) + u 2 ^ (5 / 4 : ℝ) = 1 := by
    have h := f5_eq_sum_sq p hn0 hn1 hn2
    rw [hf, maxValue5] at h
    linarith
  have hd0 : u 0 - u 0 ^ (5 / 4 : ℝ) = 0 := by
    have t0 := hterm 0; have t1 := hterm 1; have t2 := hterm 2
    linarith
  have hd1 : u 1 - u 1 ^ (5 / 4 : ℝ) = 0 := by
    have t0 := hterm 0; have t1 := hterm 1; have t2 := hterm 2
    linarith
  have hd2 : u 2 - u 2 ^ (5 / 4 : ℝ) = 0 := by
    have t0 := hterm 0; have t1 := hterm 1; have t2 := hterm 2
    linarith
  have h01 : ∀ i : Fin 3, u i = 0 ∨ u i = 1 := by
    intro i
    have hn := hu_nonneg i
    have hl := hu_le_one i
    have hdi : u i - u i ^ (5 / 4 : ℝ) = 0 := by
      fin_cases i
      · exact hd0
      · exact hd1
      · exact hd2
    have heqi : u i ^ (5 / 4 : ℝ) = u i := (sub_eq_zero.mp hdi).symm
    by_contra h
    push Not at h
    have hpos : 0 < u i := lt_of_le_of_ne hn (Ne.symm h.1)
    have hlt : u i < 1 := lt_of_le_of_ne hl h.2
    have hltpow := Real.rpow_lt_self_of_lt_one hpos hlt (by norm_num : (1 : ℝ) < 5 / 4)
    linarith
  have hsq0 : p 0 ^ 2 = 0 ∨ p 0 ^ 2 = 1 := by simpa [u] using h01 0
  have hsq1 : p 1 ^ 2 = 0 ∨ p 1 ^ 2 = 1 := by simpa [u] using h01 1
  have hsq2 : p 2 ^ 2 = 0 ∨ p 2 ^ 2 = 1 := by simpa [u] using h01 2
  rcases hsq0 with h0 | h0 <;> rcases hsq1 with h1 | h1 <;> rcases hsq2 with h2 | h2
  · exfalso; linarith [hsphere]
  · right; right; exact eq_maxPoint5c_of_sq p hn2 h0 h1 h2
  · right; left; exact eq_maxPoint5b_of_sq p hn1 h0 h1 h2
  · exfalso; linarith [hsphere]
  · left; exact eq_maxPoint5a_of_sq p hn0 h0 h1 h2
  · exfalso; linarith [hsphere]
  · exfalso; linarith [hsphere]
  · exfalso; linarith [hsphere]

theorem p5 : p5_stmt := by
  unfold p5_stmt
  refine ⟨minPoint5_mem, maxPoint5a_mem, maxPoint5b_mem, maxPoint5c_mem,
    f5_minPoint5, f5_maxPoint5a, f5_maxPoint5b, f5_maxPoint5c, ?_, ?_, ?_⟩
  · intro p hp
    exact f5_bounds p hp
  · intro p hp hf
    exact f5_minValue_eq_imp p hp hf
  · intro p hp hf
    exact f5_maxValue_eq_imp p hp hf

end

end awesome_exams.ma127.final.y2023_fall.p5
