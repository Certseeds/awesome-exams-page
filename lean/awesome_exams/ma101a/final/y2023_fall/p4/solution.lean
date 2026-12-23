module

public import awesome_exams.ma101a.final.y2023_fall.p4.statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.final.y2023_fall.p4

public section

/-! # 第 4 题解答：单位圆内接等腰三角形面积的最大值 -/

/-- 若三顶点均在单位圆上且 $AB = AC$，则三角形面积不超过 $3\sqrt3/4$。 -/
private lemma area_le_of_eq_legs {A B C : Point2}
    (hA : OnUnitCircle A) (hB : OnUnitCircle B) (hC : OnUnitCircle C)
    (heq : distSq A B = distSq A C) :
    triangleArea A B C ≤ 3 * Real.sqrt 3 / 4 := by
  have hA1 : A.1 ^ 2 + A.2 ^ 2 = 1 := hA
  have hB1 : B.1 ^ 2 + B.2 ^ 2 = 1 := hB
  have hC1 : C.1 ^ 2 + C.2 ^ 2 = 1 := hC
  set c : ℝ := A.1 * B.1 + A.2 * B.2
  have hcC : A.1 * C.1 + A.2 * C.2 = c := by
    unfold distSq at heq
    dsimp [c]
    linarith [hA1, hB1, hC1, heq,
      show (A.1 - B.1) ^ 2 + (A.2 - B.2) ^ 2 =
        (A.1 ^ 2 + A.2 ^ 2) + (B.1 ^ 2 + B.2 ^ 2) - 2 * (A.1 * B.1 + A.2 * B.2) by ring,
      show (A.1 - C.1) ^ 2 + (A.2 - C.2) ^ 2 =
        (A.1 ^ 2 + A.2 ^ 2) + (C.1 ^ 2 + C.2 ^ 2) - 2 * (A.1 * C.1 + A.2 * C.2) by ring]
  set s1 : ℝ := A.1 * B.2 - A.2 * B.1
  set s2 : ℝ := A.1 * C.2 - A.2 * C.1
  have hs1 : c ^ 2 + s1 ^ 2 = 1 := by
    calc
      c ^ 2 + s1 ^ 2 = (A.1 ^ 2 + A.2 ^ 2) * (B.1 ^ 2 + B.2 ^ 2) := by
        dsimp [c, s1]; ring
      _ = 1 := by rw [hA1, hB1]; norm_num
  have hs2 : c ^ 2 + s2 ^ 2 = 1 := by
    calc
      c ^ 2 + s2 ^ 2 = (A.1 * C.1 + A.2 * C.2) ^ 2 + (A.1 * C.2 - A.2 * C.1) ^ 2 := by
        rw [hcC]
      _ = (A.1 ^ 2 + A.2 ^ 2) * (C.1 ^ 2 + C.2 ^ 2) := by ring
      _ = 1 := by rw [hA1, hC1]; norm_num
  have hB_x : B.1 = c * A.1 - s1 * A.2 := by
    calc
      B.1 = (A.1 ^ 2 + A.2 ^ 2) * B.1 := by rw [hA1]; ring
      _ = c * A.1 - s1 * A.2 := by dsimp [c, s1]; ring
  have hB_y : B.2 = c * A.2 + s1 * A.1 := by
    calc
      B.2 = (A.1 ^ 2 + A.2 ^ 2) * B.2 := by rw [hA1]; ring
      _ = c * A.2 + s1 * A.1 := by dsimp [c, s1]; ring
  have hC_x : C.1 = c * A.1 - s2 * A.2 := by
    calc
      C.1 = (A.1 ^ 2 + A.2 ^ 2) * C.1 := by rw [hA1]; ring
      _ = (A.1 * C.1 + A.2 * C.2) * A.1 - s2 * A.2 := by dsimp [s2]; ring
      _ = c * A.1 - s2 * A.2 := by rw [hcC]
  have hC_y : C.2 = c * A.2 + s2 * A.1 := by
    calc
      C.2 = (A.1 ^ 2 + A.2 ^ 2) * C.2 := by rw [hA1]; ring
      _ = (A.1 * C.1 + A.2 * C.2) * A.2 + s2 * A.1 := by dsimp [s2]; ring
      _ = c * A.2 + s2 * A.1 := by rw [hcC]
  have hdet : (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1) =
      (c - 1) * (s2 - s1) := by
    calc
      (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)
          = (c - 1) * (s2 - s1) * (A.1 ^ 2 + A.2 ^ 2) := by
            rw [hB_x, hB_y, hC_x, hC_y]; ring
      _ = (c - 1) * (s2 - s1) := by rw [hA1]; ring
  have harea_nonneg : 0 ≤ triangleArea A B C := by
    unfold triangleArea
    positivity
  have hM_nonneg : 0 ≤ 3 * Real.sqrt 3 / 4 := by positivity
  have hM2 : (3 * Real.sqrt 3 / 4) ^ 2 = 27 / 16 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hsq : triangleArea A B C ^ 2 ≤ (3 * Real.sqrt 3 / 4) ^ 2 := by
    rw [hM2]
    have hs_eq : s2 = s1 ∨ s2 = -s1 := by
      have h : (s2 - s1) * (s2 + s1) = 0 := by
        calc
          (s2 - s1) * (s2 + s1) = (c ^ 2 + s2 ^ 2) - (c ^ 2 + s1 ^ 2) := by ring
          _ = 0 := by rw [hs1, hs2, sub_self]
      rcases mul_eq_zero.mp h with h1 | h2
      · left; linarith
      · right; linarith
    unfold triangleArea
    rw [hdet]
    rcases hs_eq with h1 | h2
    · rw [h1, sub_self, mul_zero, abs_zero]
      norm_num
    · have harea_sq : (|(c - 1) * (s2 - s1)| / 2) ^ 2 = (1 - c ^ 2) * (1 - c) ^ 2 := by
        rw [div_pow, sq_abs, h2]
        have hs1_sq : s1 ^ 2 = 1 - c ^ 2 := by linarith [hs1]
        have hstep : ((c - 1) * (-s1 - s1)) ^ 2 / 2 ^ 2 = s1 ^ 2 * (1 - c) ^ 2 := by ring
        rw [hstep, hs1_sq]
      rw [harea_sq]
      have hid : 27 / 16 - (1 - c ^ 2) * (1 - c) ^ 2 =
          (1 / 16) * (2 * c + 1) ^ 2 * ((2 * c - 3) ^ 2 + 2) := by ring
      have hterm : 0 ≤ (1 / 16) * (2 * c + 1) ^ 2 * ((2 * c - 3) ^ 2 + 2) := by
        positivity
      linarith
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg harea_nonneg, abs_of_nonneg hM_nonneg] at habs

private lemma triangleArea_perm1 (A B C : Point2) :
    triangleArea A B C = triangleArea B A C := by
  unfold triangleArea
  congr 1
  rw [← abs_neg]
  congr 1
  ring

private lemma triangleArea_perm2 (A B C : Point2) :
    triangleArea A B C = triangleArea C A B := by
  unfold triangleArea
  congr 1
  congr 1
  ring

theorem p4 : p4_stmt := by
  constructor
  · intro A B C ⟨hA, hB, hC, hiso⟩
    rcases hiso with h1 | h2 | h3
    · exact area_le_of_eq_legs hA hB hC h1
    · rw [triangleArea_perm1]
      exact area_le_of_eq_legs hB hA hC h2
    · rw [triangleArea_perm2]
      exact area_le_of_eq_legs hC hA hB h3
  · refine ⟨(1, 0), (-1 / 2, Real.sqrt 3 / 2), (-1 / 2, -Real.sqrt 3 / 2), ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, Or.inl ?_⟩
      · dsimp [OnUnitCircle]; norm_num
      · dsimp [OnUnitCircle]
        simp only [div_pow, neg_div, neg_sq]
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        norm_num
      · dsimp [OnUnitCircle]
        simp only [div_pow, neg_div, neg_sq]
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        norm_num
      · dsimp [distSq]
        ring
    · dsimp [triangleArea]
      have hval : (-1 / 2 - 1) * (-Real.sqrt 3 / 2 - 0) -
          (Real.sqrt 3 / 2 - 0) * (-1 / 2 - 1) = 3 * Real.sqrt 3 / 2 := by ring
      rw [hval, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * Real.sqrt 3 / 2)]
      ring

end

end awesome_exams.ma101a.final.y2023_fall.p4
