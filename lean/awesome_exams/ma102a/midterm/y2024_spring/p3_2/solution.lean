module

public import awesome_exams.ma102a.midterm.y2024_spring.p3_2.statement

import Mathlib.Algebra.BigOperators.Field
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Lemma

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2024_spring.p3_2

public section

private lemma dirichletFun_nonneg (x : ℝ) : 0 ≤ dirichletFun x := by
  unfold dirichletFun
  split_ifs <;> norm_num

private lemma dirichletFun_le_one (x : ℝ) : dirichletFun x ≤ 1 := by
  unfold dirichletFun
  split_ifs <;> norm_num

open Classical in
private lemma dirichletFun_of_irrational {x : ℝ} (hx : Irrational x) :
    dirichletFun x = 0 := by
  unfold dirichletFun
  apply ite_eq_right
  rintro ⟨q, hq⟩
  exact hx ⟨q, hq⟩

open Classical in
private lemma dirichletFun_of_rat (q : ℚ) : dirichletFun (q : ℝ) = 1 := by
  unfold dirichletFun
  exact ite_eq_left ⟨q, rfl⟩

private lemma f32_nonneg (x : ℝ) : 0 ≤ f32 x := by
  unfold f32
  exact mul_nonneg (sq_nonneg _) (dirichletFun_nonneg x)

private lemma f32_le_one_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : f32 x ≤ 1 := by
  have h1 : (x - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith [hx.1, hx.2]
  have h2 := dirichletFun_le_one x
  have h3 := dirichletFun_nonneg x
  have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (x - 1 / 2))
  unfold f32
  linarith [h1, h4]

private lemma f32_image_bddAbove {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    BddAbove (f32 '' Set.Icc a b) := by
  refine ⟨1, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  exact f32_le_one_of_mem ⟨le_trans ha hx.1, le_trans hx.2 hb⟩

private lemma f32_image_bddBelow (a b : ℝ) :
    BddBelow (f32 '' Set.Icc a b) := by
  refine ⟨0, ?_⟩
  rintro y ⟨x, _, rfl⟩
  exact f32_nonneg x

private lemma sInf_f32_image_le_zero {a b : ℝ} (hab : a < b) :
    sInf (f32 '' Set.Icc a b) ≤ 0 := by
  obtain ⟨x, hxirr, hax, hxb⟩ := exists_irrational_btwn hab
  have hxmem : x ∈ Set.Icc a b := ⟨le_of_lt hax, le_of_lt hxb⟩
  have hfx : f32 x = 0 := by
    unfold f32
    rw [dirichletFun_of_irrational hxirr, mul_zero]
  exact csInf_le (f32_image_bddBelow a b) ⟨x, hxmem, hfx⟩

private lemma sq_sub_half_le_sSup {a b c : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b)
    (hc : c ∈ Set.Icc a b) :
    (c - 1 / 2) ^ 2 ≤ sSup (f32 '' Set.Icc a b) := by
  set M : ℝ := sSup (f32 '' Set.Icc a b) with hMdef
  apply le_of_not_gt
  intro hM
  have hδ : 0 < (c - 1 / 2) ^ 2 - M := by linarith
  have hlt : max a (c - ((c - 1 / 2) ^ 2 - M) / 4) <
      min b (c + ((c - 1 / 2) ^ 2 - M) / 4) := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨hab, by linarith [hc.1]⟩, by linarith [hc.2], by linarith⟩
  obtain ⟨q, hql, hqr⟩ := exists_rat_btwn hlt
  have hqa : a < (q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hql
  have hqb : (q : ℝ) < b := lt_of_lt_of_le hqr (min_le_left _ _)
  have hqc1 : c - ((c - 1 / 2) ^ 2 - M) / 4 < (q : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hql
  have hqc2 : (q : ℝ) < c + ((c - 1 / 2) ^ 2 - M) / 4 :=
    lt_of_lt_of_le hqr (min_le_right _ _)
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := by linarith
  have hq1 : (q : ℝ) ≤ 1 := by linarith
  have hqmem : (q : ℝ) ∈ Set.Icc a b := ⟨le_of_lt hqa, le_of_lt hqb⟩
  have hfq : f32 (q : ℝ) = ((q : ℝ) - 1 / 2) ^ 2 := by
    unfold f32
    rw [dirichletFun_of_rat, mul_one]
  have hmem : ((q : ℝ) - 1 / 2) ^ 2 ∈ f32 '' Set.Icc a b := ⟨(q : ℝ), hqmem, hfq⟩
  have hq_le : ((q : ℝ) - 1 / 2) ^ 2 ≤ M :=
    le_csSup (f32_image_bddAbove ha hb) hmem
  have h1 : |(q : ℝ) - c| ≤ ((c - 1 / 2) ^ 2 - M) / 4 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have h2 : |(q : ℝ) + c - 1| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have hmul := mul_le_mul_of_nonneg_left h2 (abs_nonneg ((q : ℝ) - c))
  have habs : |((q : ℝ) - 1 / 2) ^ 2 - (c - 1 / 2) ^ 2| <
      (c - 1 / 2) ^ 2 - M := by
    rw [show ((q : ℝ) - 1 / 2) ^ 2 - (c - 1 / 2) ^ 2 =
      ((q : ℝ) - c) * ((q : ℝ) + c - 1) by ring, abs_mul]
    linarith [hmul, h1, hδ]
  rcases abs_lt.mp habs with ⟨hneg, _⟩
  linarith

private lemma fin_telescope (n : ℕ) (f : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0 := by
  let g : ℕ → ℝ := fun k => f ⟨min k n, Nat.lt_succ_of_le (min_le_right k n)⟩
  have hsum : ∑ i : Fin n, (f i.succ - f i.castSucc) =
      ∑ i ∈ Finset.range n, (g (i + 1) - g i) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => g (i + 1) - g i) n]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [g]
    congr 2
    · apply Fin.ext
      exact (min_eq_left (Nat.succ_le_of_lt i.isLt)).symm
    · apply Fin.ext
      exact (min_eq_left (le_of_lt i.isLt)).symm
  rw [hsum, Finset.sum_range_sub]
  congr 1
  apply congrArg f
  apply Fin.ext
  exact min_self n

set_option linter.dupNamespace false in
theorem p3_2 : p3_2_stmt := by
  intro h
  unfold IsDarbouxIntegrable at h
  obtain ⟨_, _, hDarboux⟩ := h
  obtain ⟨n, s, hsm, hs0, hsn, hosc⟩ := hDarboux (1 / 24) (by norm_num)
  have hper : ∀ i : Fin n,
      ((s i.succ - 1 / 2) ^ 3 - (s i.castSucc - 1 / 2) ^ 3) / 3 ≤
        (sSup (f32 '' Set.Icc (s i.castSucc) (s i.succ)) -
          sInf (f32 '' Set.Icc (s i.castSucc) (s i.succ))) *
          (s i.succ - s i.castSucc) := by
    intro i
    have hab : s i.castSucc < s i.succ := hsm (Fin.castSucc_lt_succ (i := i))
    have ha : (0 : ℝ) ≤ s i.castSucc := by
      have h0 := hsm.monotone (Fin.zero_le i.castSucc)
      rwa [hs0] at h0
    have hb : s i.succ ≤ 1 := by
      have h1 := hsm.monotone (Fin.le_last i.succ)
      rwa [hsn] at h1
    have hsa := sq_sub_half_le_sSup ha hb hab ⟨le_rfl, le_of_lt hab⟩
    have hsb := sq_sub_half_le_sSup ha hb hab ⟨le_of_lt hab, le_rfl⟩
    have hsi := sInf_f32_image_le_zero hab
    have hw : (0 : ℝ) ≤ s i.succ - s i.castSucc := le_of_lt (sub_pos.mpr hab)
    have havg : ((s i.castSucc - 1 / 2) ^ 2 + (s i.succ - 1 / 2) ^ 2) / 2 ≤
        sSup (f32 '' Set.Icc (s i.castSucc) (s i.succ)) := by linarith
    have hmul := mul_le_mul_of_nonneg_right havg hw
    have hsw := mul_nonpos_of_nonpos_of_nonneg hsi hw
    linarith [hmul, hsw, pow_nonneg hw 3]
  have hsum_le :
      ∑ i : Fin n, ((s i.succ - 1 / 2) ^ 3 - (s i.castSucc - 1 / 2) ^ 3) / 3 ≤
        darbouxOscSum f32 s := by
    unfold darbouxOscSum
    exact Finset.sum_le_sum (fun i _ => hper i)
  have htele := fin_telescope n (fun j => (s j - 1 / 2) ^ 3)
  have hcalc :
      ∑ i : Fin n, ((s i.succ - 1 / 2) ^ 3 - (s i.castSucc - 1 / 2) ^ 3) / 3 =
        (1 / 12 : ℝ) := by
    rw [← Finset.sum_div, htele, hs0, hsn]
    norm_num
  rw [hcalc] at hsum_le
  linarith

end

end awesome_exams.ma102a.midterm.y2024_spring.p3_2
