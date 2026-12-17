module

public import awesome_exams.ma111.midterm.y2020_spring.p6.statement
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma111.midterm.y2020_spring.p6

public section

open scoped Matrix

private def shift (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if (j : ℕ) = (i : ℕ) + 1 then 1 else 0

private lemma jordanBlock_eq (n : ℕ) (a : ℂ) :
    jordanBlock n a = a • (1 : Matrix (Fin n) (Fin n) ℂ) + shift n := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [jordanBlock, shift]
  · simp [jordanBlock, shift, h]

private lemma natCast_matrix_eq_smul (n : ℕ) (d : ℕ) :
    (d : Matrix (Fin n) (Fin n) ℂ) = (d : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext i j
  simp [Matrix.natCast_apply, Matrix.smul_apply, Matrix.one_apply]

private lemma shift_pow_apply (n r : ℕ) (i j : Fin n) :
    ((shift n) ^ r) i j = if (j : ℕ) = (i : ℕ) + r then (1 : ℂ) else 0 := by
  induction r generalizing i j with
  | zero =>
      simp only [pow_zero, Matrix.one_apply]
      by_cases h : i = j
      · subst h; simp
      · have hne : (j : ℕ) ≠ (i : ℕ) := fun hh => h (Fin.ext hh.symm)
        simp [h, hne]
  | succ r ih =>
      rw [pow_succ, Matrix.mul_apply]
      simp only [ih]
      simp only [shift, Matrix.of_apply]
      by_cases h : (j : ℕ) = (i : ℕ) + (r + 1)
      · rw [ite_eq_left h]
        have hi : (i : ℕ) + r < n := by omega
        let l : Fin n := ⟨(i : ℕ) + r, hi⟩
        rw [Finset.sum_eq_single l]
        · simp [l, h, Nat.add_assoc]
        · intro b hb hne
          have hbval : (b : ℕ) ≠ (i : ℕ) + r := fun hh => hne (Fin.ext hh)
          rw [ite_eq_right hbval]
          simp
        · intro hnot
          exact absurd (Finset.mem_univ l) hnot
      · rw [ite_eq_right h]
        apply Finset.sum_eq_zero
        intro l hl
        by_cases hl1 : (l : ℕ) = (i : ℕ) + r
        · have hne : (j : ℕ) ≠ (l : ℕ) + 1 := by omega
          rw [ite_eq_left hl1, ite_eq_right hne]
          simp
        · rw [ite_eq_right hl1]
          simp

private lemma shift_pow_eq_zero (n : ℕ) : (shift n) ^ n = 0 := by
  ext i j
  rw [shift_pow_apply]
  have h : (j : ℕ) ≠ (i : ℕ) + n := by
    have := j.isLt
    omega
  simp [h]

private lemma sum_shift_coeff (n k : ℕ) (i j : Fin n) :
    (∑ r ∈ Finset.range (k + 1),
      (Nat.choose k r : ℂ) * (if (j : ℕ) = (i : ℕ) + r then (1 : ℂ) else 0))
      = if (i : ℕ) ≤ (j : ℕ) then (Nat.choose k ((j : ℕ) - (i : ℕ)) : ℂ) else 0 := by
  by_cases hij : (i : ℕ) ≤ (j : ℕ)
  · rw [ite_eq_left hij]
    set d := (j : ℕ) - (i : ℕ)
    have hterm : ∀ r : ℕ,
        (Nat.choose k r : ℂ) * (if (j : ℕ) = (i : ℕ) + r then (1 : ℂ) else 0)
        = if r = d then (Nat.choose k r : ℂ) else 0 := by
      intro r
      by_cases hr : r = d
      · have hjd : (j : ℕ) = (i : ℕ) + r := by omega
        rw [ite_eq_left hjd, ite_eq_left hr]; simp
      · have hjd : (j : ℕ) ≠ (i : ℕ) + r := by
          intro hh
          apply hr
          omega
        rw [ite_eq_right hjd, ite_eq_right hr]; simp
    calc
      (∑ r ∈ Finset.range (k + 1),
          (Nat.choose k r : ℂ) * (if (j : ℕ) = (i : ℕ) + r then (1 : ℂ) else 0))
          = ∑ r ∈ Finset.range (k + 1),
              (if r = d then (Nat.choose k r : ℂ) else 0) :=
              Finset.sum_congr rfl (fun r hr => hterm r)
      _ = if d ∈ Finset.range (k + 1) then (Nat.choose k d : ℂ) else 0 := by
            rw [Finset.sum_ite_eq']
      _ = (Nat.choose k d : ℂ) := by
            split_ifs with hd
            · rfl
            · have hlt : k < d := by simp at hd; omega
              rw [Nat.choose_eq_zero_of_lt hlt]
              simp
  · rw [ite_eq_right hij]
    apply Finset.sum_eq_zero
    intro r hr
    have hne : (j : ℕ) ≠ (i : ℕ) + r := by omega
    simp [hne]

private def hmat (n k : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  ∑ r ∈ Finset.range k, (Nat.choose k (r + 1) : ℂ) • (shift n) ^ r

private lemma hmat_mul_shift (n k : ℕ) :
    hmat n k * shift n = shift n * hmat n k := by
  simp only [hmat, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
  apply Finset.sum_congr rfl
  intro r hr
  rw [← pow_succ, ← pow_succ']

private lemma jordanBlock_pow_eq_sum (n k : ℕ) :
    (jordanBlock n 1) ^ k =
      ∑ r ∈ Finset.range (k + 1), (Nat.choose k r : ℂ) • (shift n) ^ r := by
  have hJ : jordanBlock n 1 = 1 + shift n := by
    rw [jordanBlock_eq]
    simp
  rw [hJ, add_comm 1 (shift n), (Commute.one_right (shift n)).add_pow k]
  apply Finset.sum_congr rfl
  intro r hr
  rw [one_pow, mul_one, natCast_matrix_eq_smul, Matrix.mul_smul, mul_one]

private lemma jordanBlock_pow_eq_one_add (n k : ℕ) :
    (jordanBlock n 1) ^ k = 1 + hmat n k * shift n := by
  rw [jordanBlock_pow_eq_sum]
  conv_lhs =>
    rw [Finset.sum_range_succ']
  have hf0 : (Nat.choose k 0 : ℂ) • (shift n) ^ 0 = (1 : Matrix (Fin n) (Fin n) ℂ) := by
    simp
  rw [hf0, add_comm]
  congr 1
  rw [hmat, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Matrix.smul_mul, pow_succ]

private lemma hmat_upper (n k : ℕ) : (hmat n k).IsUpperTriangular := by
  intro i j hij
  simp only [hmat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro r hr
  rw [shift_pow_apply]
  have hne : (j : ℕ) ≠ (i : ℕ) + r := by
    have hij' : (j : ℕ) < (i : ℕ) := hij
    omega
  simp [hne]

private lemma hmat_diag (n k : ℕ) (hk : 0 < k) (i : Fin n) :
    hmat n k i i = (k : ℂ) := by
  have hsum : (∑ r ∈ Finset.range k,
      (Nat.choose k (r + 1) : ℂ) * (((shift n) ^ r) i i)) = (k : ℂ) := by
    rw [Finset.sum_eq_single 0]
    · rw [shift_pow_apply]
      have hcond : (i : ℕ) = (i : ℕ) + 0 := by omega
      rw [ite_eq_left hcond]
      simp [Nat.choose_one_right]
    · intro r hr hne
      rw [shift_pow_apply]
      have hcond : (i : ℕ) ≠ (i : ℕ) + r := by omega
      rw [ite_eq_right hcond]
      simp
    · intro hnot
      exact absurd (Finset.mem_range.mpr hk) hnot
  simpa [hmat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using hsum

private lemma pow_upper_diag {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {d : ℂ}
    (hA : A.IsUpperTriangular) (hd : ∀ i, A i i = d) (s : ℕ) :
    (A ^ s).IsUpperTriangular ∧ ∀ i, (A ^ s) i i = d ^ s := by
  induction s with
  | zero =>
      constructor
      · intro i j hij
        simp only [pow_zero, Matrix.one_apply]
        have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
        simp [hne]
      · intro i
        simp
  | succ s ih =>
      rw [pow_succ]
      constructor
      · exact Matrix.BlockTriangular.mul ih.1 hA
      · intro i
        rw [Matrix.mul_apply]
        rw [Finset.sum_eq_single i]
        · rw [hd i, ih.2 i]
          rw [pow_succ]
        · intro j hj hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · rw [ih.1 hlt, zero_mul]
          · rw [hA hgt, mul_zero]
        · intro hnot
          exact absurd (Finset.mem_univ i) hnot

private def finPred {n : ℕ} (j : Fin n) : Fin n :=
  ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩

private lemma shift_mulVec_zero (n : ℕ) (j : Fin n) (hj : (j : ℕ) = 0) :
    shift n *ᵥ (Pi.single j (1 : ℂ)) = 0 := by
  rw [Matrix.mulVec_single_one]
  funext i
  rw [Matrix.col_apply, shift, Matrix.of_apply]
  have hne : (j : ℕ) ≠ (i : ℕ) + 1 := by omega
  rw [ite_eq_right hne]
  simp

private lemma shift_mulVec_pred (n : ℕ) (j : Fin n) (hj : (j : ℕ) ≠ 0) :
    shift n *ᵥ (Pi.single j (1 : ℂ)) = Pi.single (finPred j) (1 : ℂ) := by
  rw [Matrix.mulVec_single_one]
  funext i
  rw [Matrix.col_apply, shift, Matrix.of_apply]
  let k : Fin n := finPred j
  have hkval : (k : ℕ) = (j : ℕ) - 1 := rfl
  by_cases hi : i = k
  · subst hi
    have hcond : (j : ℕ) = (k : ℕ) + 1 := by omega
    rw [ite_eq_left hcond, Pi.single_eq_same]
  · have hne : (j : ℕ) ≠ (i : ℕ) + 1 := by
      intro h
      apply hi
      apply Fin.ext
      omega
    rw [ite_eq_right hne, Pi.single_eq_of_ne hi]

private lemma col_eq_iff_mulVec (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    A = B ↔
      ∀ j : Fin n, A.mulVec (Pi.single j (1 : ℂ)) = B.mulVec (Pi.single j (1 : ℂ)) := by
  constructor
  · intro h j; rw [h]
  · intro h
    ext i j
    have hij := congrFun (h j) i
    simpa [Matrix.mulVec_single_one, Matrix.col_apply] using hij

private lemma jordanBlock_pow_sub_one (n k : ℕ) :
    (jordanBlock n 1) ^ k - 1 = hmat n k * shift n := by
  rw [jordanBlock_pow_eq_one_add, add_sub_cancel_left]

private def pmat (n k : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => (hmat n k ^ (n - 1 - (j : ℕ))) i j

private lemma pmat_mulVec (n k : ℕ) (j : Fin n) :
    (pmat n k).mulVec (Pi.single j (1 : ℂ)) =
      (hmat n k ^ (n - 1 - (j : ℕ))) *ᵥ (Pi.single j (1 : ℂ)) := by
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one]
  funext i
  simp [pmat, Matrix.col_apply]

private lemma pmat_det_ne_zero (n k : ℕ) (hk : 0 < k) : (pmat n k).det ≠ 0 := by
  have hup : (pmat n k).IsUpperTriangular := by
    intro i j hij
    simp only [pmat, Matrix.of_apply]
    exact (pow_upper_diag (hmat_upper n k) (hmat_diag n k hk) (n - 1 - (j : ℕ))).1 hij
  rw [Matrix.IsUpperTriangular.det_ne_zero_iff hup]
  intro i
  simp only [Matrix.diag_apply, pmat, Matrix.of_apply]
  rw [(pow_upper_diag (hmat_upper n k) (hmat_diag n k hk) (n - 1 - (i : ℕ))).2 i]
  exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hk.ne')

private lemma pmat_mul_shift (n k : ℕ) :
    ((jordanBlock n 1) ^ k - 1) * pmat n k = pmat n k * shift n := by
  rw [col_eq_iff_mulVec]
  intro j
  have hcommEq : Commute (shift n) (hmat n k) :=
    (commute_iff_eq (shift n) (hmat n k)).mpr (hmat_mul_shift n k).symm
  have hcomm : shift n * (hmat n k) ^ (n - 1 - (j : ℕ)) =
      (hmat n k) ^ (n - 1 - (j : ℕ)) * shift n :=
    (hcommEq.pow_right (n - 1 - (j : ℕ))).eq
  rw [← Matrix.mulVec_mulVec (Pi.single j (1 : ℂ)) (((jordanBlock n 1) ^ k - 1)) (pmat n k),
      ← Matrix.mulVec_mulVec (Pi.single j (1 : ℂ)) (pmat n k) (shift n)]
  rw [jordanBlock_pow_sub_one]
  rw [← Matrix.mulVec_mulVec (pmat n k *ᵥ (Pi.single j (1 : ℂ))) (hmat n k) (shift n)]
  rw [pmat_mulVec n k j]
  rw [Matrix.mulVec_mulVec (Pi.single j (1 : ℂ)) (shift n) ((hmat n k) ^ (n - 1 - (j : ℕ)))]
  rw [hcomm]
  rw [← Matrix.mulVec_mulVec (Pi.single j (1 : ℂ)) ((hmat n k) ^ (n - 1 - (j : ℕ))) (shift n)]
  by_cases hj : (j : ℕ) = 0
  · rw [shift_mulVec_zero n j hj]
    simp [Matrix.mulVec_zero]
  · let j' : Fin n := finPred j
    have hshift : shift n *ᵥ (Pi.single j (1 : ℂ)) = Pi.single j' (1 : ℂ) :=
      shift_mulVec_pred n j hj
    rw [hshift]
    rw [Matrix.mulVec_mulVec (Pi.single j' (1 : ℂ)) (hmat n k)
      ((hmat n k) ^ (n - 1 - (j : ℕ)))]
    rw [← pow_succ' (hmat n k) (n - 1 - (j : ℕ))]
    rw [pmat_mulVec n k j']
    have hjlt : (j : ℕ) < n := j.isLt
    have hj' : (j' : ℕ) = (j : ℕ) - 1 := rfl
    have hexp : n - 1 - (j : ℕ) + 1 = n - 1 - (j' : ℕ) := by omega
    rw [hexp]

theorem p6_1 : p6_1_stmt := by
  intro n hn k hk
  rw [jordanBlock_pow_eq_sum]
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, shift_pow_apply]
  exact sum_shift_coeff n k i j

theorem p6_2 : p6_2_stmt := by
  intro n hn k hk
  refine ⟨pmat n k, pmat_det_ne_zero n k hk, ?_⟩
  have hJ : jordanBlock n 1 = 1 + shift n := by
    rw [jordanBlock_eq]
    simp
  have h1 : (jordanBlock n 1) ^ k = 1 + ((jordanBlock n 1) ^ k - 1) := by
    rw [add_sub_cancel]
  rw [h1, add_mul, one_mul, pmat_mul_shift n k, hJ, mul_add, mul_one]

theorem p6_3 : p6_3_stmt := by
  constructor
  · simp [revPerm3, Matrix.det_fin_three]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [jordanBlock, revPerm3, Matrix.mul_apply, Fin.sum_univ_three]

end

end awesome_exams.ma111.midterm.y2020_spring.p6
