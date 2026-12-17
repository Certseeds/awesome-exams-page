module

public import awesome_exams.ma111.midterm.y2024_spring.p4.statement

import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma111.midterm.y2024_spring.p4

public section

open Polynomial

private def T.{u} (K : Type u) [Field K] (n : ℕ) (a : Fin n → K) :
    Matrix (Fin n) (Fin n) K :=
  fun i j => if i.val < j.val then a ⟨j.val - i.val, by have := j.isLt; omega⟩ else 0

private lemma T_add_smul_one.{u} (K : Type u) [Field K] (n : ℕ) (hn : 0 < n) (a : Fin n → K) :
    T K n a + a ⟨0, hn⟩ • (1 : Matrix (Fin n) (Fin n) K) = matA K n a := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, T, matA, smul_eq_mul]
  rcases lt_trichotomy i.val j.val with hlt | heq | hgt
  · have hle : i.val ≤ j.val := le_of_lt hlt
    have hne : i ≠ j := by intro h; have := congrArg Fin.val h; omega
    rw [ite_eq_left hlt, ite_eq_right hne, ite_eq_left hle]
    ring
  · have hij : i = j := Fin.ext heq
    subst hij
    rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl, ite_eq_left le_rfl]
    simp
  · have hnotlt : ¬ i.val < j.val := by omega
    have hnotle : ¬ i.val ≤ j.val := by omega
    have hne : i ≠ j := by intro h; have := congrArg Fin.val h; omega
    rw [ite_eq_right hnotlt, ite_eq_right hne, ite_eq_right hnotle]
    ring

private lemma div_bounds (n r : ℕ) (hn : 0 < n) (hr : 0 < r) :
    n ≤ r * ((n + r - 1) / r) ∧ r * (((n + r - 1) / r) - 1) < n := by
  have hdm := Nat.div_add_mod (n + r - 1) r
  have hmod := Nat.mod_lt (n + r - 1) hr
  constructor
  · omega
  · rw [Nat.mul_sub_one]; omega

private lemma T_pow_apply.{u} (K : Type u) [Field K] (n : ℕ) (a : Fin n → K)
    (r : ℕ) (hr : 0 < r) (hrn : r < n)
    (hzero : ∀ i : Fin n, 0 < i.val → i.val < r → a i = 0) :
    ∀ (m : ℕ) (i j : Fin n),
      (j.val < i.val + r * m → (T K n a ^ m) i j = 0) ∧
      (i.val + r * m = j.val → (T K n a ^ m) i j = (a ⟨r, hrn⟩) ^ m) := by
  intro m
  induction m with
  | zero =>
    intro i j
    constructor
    · intro h
      rw [pow_zero]
      have hne : i ≠ j := by intro hij; have := congrArg Fin.val hij; omega
      simp [hne]
    · intro h
      rw [pow_zero]
      have hij : i = j := Fin.ext (by omega)
      subst hij
      simp
  | succ m ih =>
    intro i j
    have hmul : r * (m + 1) = r * m + r := by ring
    constructor
    · intro h
      rw [pow_succ, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hklt : k.val < i.val + r * m
      · rw [(ih i k).1 hklt, zero_mul]
      · have hkge : i.val + r * m ≤ k.val := by omega
        by_cases hkj : j.val ≤ k.val
        · have hnot : ¬ k.val < j.val := by omega
          simp [T, hnot]
        · have hlt : k.val < j.val := by omega
          have hsub_lt_r : j.val - k.val < r := by omega
          have hsub_pos : 0 < j.val - k.val := by omega
          have haz : a ⟨j.val - k.val, by have := j.isLt; omega⟩ = 0 := hzero _ hsub_pos hsub_lt_r
          simp [T, hlt, haz]
    · intro h
      rw [pow_succ, Matrix.mul_apply]
      let k0 : Fin n := ⟨i.val + r * m, by omega⟩
      rw [Finset.sum_eq_single_of_mem k0 (Finset.mem_univ k0)]
      · have h1 : (T K n a ^ m) i k0 = (a ⟨r, hrn⟩) ^ m := (ih i k0).2 (by simp [k0])
        have h2 : T K n a k0 j = a ⟨r, hrn⟩ := by
          have hlt : k0.val < j.val := by simp [k0]; omega
          have hsub : j.val - k0.val = r := by simp [k0]; omega
          rw [T, ite_eq_left hlt]
          congr 1
          exact Fin.ext hsub
        rw [h1, h2, pow_succ]
      · intro b _ hbne
        by_cases hb_lt : b.val < i.val + r * m
        · rw [(ih i b).1 hb_lt, zero_mul]
        · have hbge : i.val + r * m ≤ b.val := by omega
          have hbgt : i.val + r * m < b.val := by
            rcases lt_or_eq_of_le hbge with h | h
            · exact h
            · exfalso
              apply hbne
              exact Fin.ext (by simp [k0, h])
          by_cases hbj : b.val < j.val
          · have hsub_lt_r : j.val - b.val < r := by omega
            have hsub_pos : 0 < j.val - b.val := by omega
            have haz : a ⟨j.val - b.val, by have := j.isLt; omega⟩ = 0 := hzero _ hsub_pos hsub_lt_r
            simp [T, hbj, haz]
          · have hnot : ¬ b.val < j.val := hbj
            simp [T, hnot]

private lemma T_pow_eq_zero.{u} (K : Type u) [Field K] (n : ℕ) (hn : 0 < n) (a : Fin n → K)
    (r : ℕ) (hr : 0 < r) (hrn : r < n)
    (hzero : ∀ i : Fin n, 0 < i.val → i.val < r → a i = 0) :
    T K n a ^ ((n + r - 1) / r) = 0 := by
  ext i j
  apply (T_pow_apply K n a r hr hrn hzero ((n + r - 1) / r) i j).1
  have hb := div_bounds n r hn hr
  have := j.isLt
  omega

private lemma le_natDegree_of_aeval_eq_zero.{u} (K : Type u) [Field K] (n : ℕ) (hn : 0 < n)
    (a : Fin n → K) (r : ℕ) (hr : 0 < r) (hrn : r < n)
    (har : a ⟨r, hrn⟩ ≠ 0)
    (hzero : ∀ i : Fin n, 0 < i.val → i.val < r → a i = 0)
    (p : K[X]) (hp : p ≠ 0)
    (hp0 : Polynomial.aeval (T K n a) p = 0) :
    (n + r - 1) / r ≤ p.natDegree := by
  classical
  have hex : ∃ i, p.coeff i ≠ 0 := by
    by_contra h
    apply hp
    ext i
    by_contra hi
    exact h ⟨i, hi⟩
  set i0 := Nat.find hex with hi0def
  have hi0spec : p.coeff i0 ≠ 0 := Nat.find_spec hex
  have hi0min : ∀ b < i0, p.coeff b = 0 := by
    intro b hb
    by_contra hb'
    exact Nat.find_min hex hb hb'
  have hi0le : i0 ≤ p.natDegree := by
    by_contra h
    have hlt : p.natDegree < i0 := by omega
    exact hi0spec (Polynomial.coeff_eq_zero_of_natDegree_lt hlt)
  by_contra hlt
  have hri0 : r * i0 < n := by
    by_contra hge
    have hge' : n ≤ r * i0 := by omega
    have hei0 : (n + r - 1) / r ≤ i0 := by
      have hdm := Nat.div_add_mod (n + r - 1) r
      have hmod := Nat.mod_lt (n + r - 1) hr
      by_contra h'
      have h'lt : i0 < (n + r - 1) / r := by omega
      have hle : i0 ≤ (n + r - 1) / r - 1 := by omega
      have hle' : r * i0 ≤ r * ((n + r - 1) / r - 1) := Nat.mul_le_mul_left r hle
      have hmul : r * ((n + r - 1) / r - 1) = r * ((n + r - 1) / r) - r :=
        Nat.mul_sub_one r _
      omega
    omega
  let i0f : Fin n := ⟨0, hn⟩
  let j0 : Fin n := ⟨r * i0, hri0⟩
  have hentry : (T K n a ^ i0) i0f j0 = (a ⟨r, hrn⟩) ^ i0 :=
    (T_pow_apply K n a r hr hrn hzero i0 i0f j0).2 (by simp [i0f, j0])
  have hsum0 : (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i • (T K n a ^ i)) i0f j0 = 0 := by
    rw [← Polynomial.aeval_eq_sum_range, hp0, Matrix.zero_apply]
  have hsum : (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * (T K n a ^ i) i0f j0) = 0 := by
    rw [← hsum0]
    simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hmem : i0 ∈ Finset.range (p.natDegree + 1) := Finset.mem_range.mpr (by omega)
  have hsingle : (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * (T K n a ^ i) i0f j0) =
      p.coeff i0 * (T K n a ^ i0) i0f j0 := by
    apply Finset.sum_eq_single_of_mem i0 hmem
    intro b _ hbne
    rcases lt_or_gt_of_ne hbne with h | h
    · rw [hi0min b h, zero_mul]
    · have hentry0 : (T K n a ^ b) i0f j0 = 0 := by
        apply (T_pow_apply K n a r hr hrn hzero b i0f j0).1
        have hlt' : r * i0 < r * b := (Nat.mul_lt_mul_left hr).mpr h
        simp only [i0f, j0]
        omega
      rw [hentry0, mul_zero]
  rw [hsingle, hentry] at hsum
  exact (mul_ne_zero hi0spec (pow_ne_zero i0 har)) hsum

private lemma general_minpoly.{u} (K : Type u) [Field K] (n : ℕ) (hn : 0 < n) (a : Fin n → K)
    (r : ℕ) (hr : 0 < r) (hrn : r < n)
    (har : a ⟨r, hrn⟩ ≠ 0)
    (hzero : ∀ i : Fin n, 0 < i.val → i.val < r → a i = 0) :
    minpoly K (matA K n a) =
      (Polynomial.X - Polynomial.C (a ⟨0, by omega⟩)) ^ ((n + r - 1) / r) := by
  have hpow : T K n a ^ ((n + r - 1) / r) = 0 :=
    T_pow_eq_zero K n hn a r hr hrn hzero
  have hmat : matA K n a = T K n a + a ⟨0, by omega⟩ • 1 :=
    (T_add_smul_one K n hn a).symm
  set q : K[X] := Polynomial.X - Polynomial.C (a ⟨0, by omega⟩) with hqdef
  set m : K[X] := minpoly K (matA K n a) with hmdef
  have hq : Polynomial.aeval (matA K n a) q = T K n a := by
    rw [hmat]
    simp only [q, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    abel
  have hcomp : ∀ p : K[X], Polynomial.aeval (matA K n a) p =
      Polynomial.aeval (T K n a) (p.comp (Polynomial.X + Polynomial.C (a ⟨0, by omega⟩))) := by
    intro p
    have h1 : T K n a + a ⟨0, by omega⟩ • 1 =
        Polynomial.aeval (T K n a) (Polynomial.X + Polynomial.C (a ⟨0, by omega⟩)) := by
      simp [Algebra.algebraMap_eq_smul_one]
    rw [hmat, h1, ← Polynomial.aeval_comp]
  have hm : m.Monic := minpoly.monic (Matrix.isIntegral (matA K n a))
  have hmne : m ≠ 0 := hm.ne_zero
  have hqmonic : q.Monic := Polynomial.monic_X_sub_C _
  have hqpow : (q ^ ((n + r - 1) / r)).Monic := hqmonic.pow _
  have hqpowne : q ^ ((n + r - 1) / r) ≠ 0 := hqpow.ne_zero
  have hdvd : m ∣ q ^ ((n + r - 1) / r) := by
    apply minpoly.dvd K (matA K n a)
    rw [map_pow, hq, hpow]
  have hqdeg : (q ^ ((n + r - 1) / r)).natDegree = (n + r - 1) / r := by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hle : m.natDegree ≤ (n + r - 1) / r := by
    have h := Polynomial.Monic.natDegree_le_of_dvd hm hqpowne hdvd
    rwa [hqdeg] at h
  have hge : (n + r - 1) / r ≤ m.natDegree := by
    have hp_ne : m.comp (Polynomial.X + Polynomial.C (a ⟨0, by omega⟩)) ≠ 0 :=
      Polynomial.comp_X_add_C_ne_zero_iff.mpr hmne
    have hp0 : Polynomial.aeval (T K n a)
        (m.comp (Polynomial.X + Polynomial.C (a ⟨0, by omega⟩))) = 0 := by
      rw [← hcomp m]
      exact minpoly.aeval K (matA K n a)
    have h := le_natDegree_of_aeval_eq_zero K n hn a r hr hrn har hzero _ hp_ne hp0
    rwa [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one] at h
  have heq : m.natDegree = (n + r - 1) / r := le_antisymm hle hge
  have hfin := Polynomial.eq_of_monic_of_dvd_of_natDegree_le hm hqpow hdvd (by omega)
  exact hfin.symm

private lemma minpoly_eq_of_zero_offdiag.{u} (K : Type u) [Field K] (n : ℕ) (hn : 0 < n)
    (a : Fin n → K) (hz : ∀ i : Fin n, 0 < i.val → a i = 0) :
    minpoly K (matA K n a) = Polynomial.X - Polynomial.C (a ⟨0, by omega⟩) := by
  have hnontriv : Nontrivial (Matrix (Fin n) (Fin n) K) := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    infer_instance
  have hmat : matA K n a = algebraMap K (Matrix (Fin n) (Fin n) K) (a ⟨0, hn⟩) := by
    rw [Algebra.algebraMap_eq_smul_one]
    ext i j
    simp only [matA, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · have hle : i.val ≤ j.val := le_of_lt hlt
      have hne : i ≠ j := by intro h; have := congrArg Fin.val h; omega
      have hsub : 0 < j.val - i.val := by omega
      rw [ite_eq_left hle, ite_eq_right hne]
      have hz' : a ⟨j.val - i.val, by have := j.isLt; omega⟩ = 0 := hz _ hsub
      rw [hz']
      ring
    · have hij : i = j := Fin.ext heq
      subst hij
      simp
    · have hnotle : ¬ i.val ≤ j.val := by omega
      have hne : i ≠ j := by intro h; have := congrArg Fin.val h; omega
      rw [ite_eq_right hnotle, ite_eq_right hne]
      ring
  rw [hmat]
  exact minpoly.eq_X_sub_C (Matrix (Fin n) (Fin n) K) (a ⟨0, hn⟩)

theorem p4_1.{u} : p4_1_stmt.{u} := by
  intro K _ n hn a h1
  have hrn : 1 < n := by omega
  have har : a ⟨1, hrn⟩ ≠ 0 := by
    rw [show a ⟨1, hrn⟩ = 1 from h1]
    exact one_ne_zero
  have hzero : ∀ i : Fin n, 0 < i.val → i.val < 1 → a i = 0 := by
    intro i hi0 hi1; omega
  have h := general_minpoly K n (by omega) a 1 (by omega) hrn har hzero
  simpa using h

theorem p4_2.{u} : p4_2_stmt.{u} := by
  intro K _ n hn a h1 h2
  have hrn : 2 < n := by omega
  have har : a ⟨2, hrn⟩ ≠ 0 := by
    rw [show a ⟨2, hrn⟩ = 1 from h2]
    exact one_ne_zero
  have hzero : ∀ i : Fin n, 0 < i.val → i.val < 2 → a i = 0 := by
    intro i hi0 hi1
    have h1n : 1 < n := by omega
    have hival : i.val = 1 := by omega
    have hi : i = ⟨1, h1n⟩ := Fin.ext (by rw [hival])
    rw [hi]
    exact h1
  have h := general_minpoly K n (by omega) a 2 (by omega) hrn har hzero
  simpa using h

theorem p4_4.{u} : p4_4_stmt.{u} := by
  intro K _ n hn a
  constructor
  · intro r hr hrn har hzero
    exact general_minpoly K n hn a r hr hrn har hzero
  · intro hz
    exact minpoly_eq_of_zero_offdiag K n hn a hz

theorem p4.{u} : p4_stmt.{u} := ⟨p4_1, p4_2, p4_4⟩

end

end awesome_exams.ma111.midterm.y2024_spring.p4
