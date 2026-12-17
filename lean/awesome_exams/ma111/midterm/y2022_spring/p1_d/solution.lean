module

public import awesome_exams.ma111.midterm.y2022_spring.p1_d.statement

set_option linter.style.header false
set_option linter.dupNamespace false

open Matrix

namespace awesome_exams.ma111.midterm.y2022_spring.p1_d

public section

/-- **第 1 题 (1-D)**（判断题，答案“错”）：

对任意域 `K`，断言“任意同阶方阵 `A`、`B` 合同当且仅当 `rank A = rank B`”不成立。
反例取 `A = [[1, 0], [0, 0]]` 与 `B = [[0, 1], [0, 0]]`：两者的列空间都由
`![1, 0]` 张成，故秩均为 `1`；但 `A` 是对称矩阵，而若 `B = Pᵀ * A * P`，则 `B`
也应对称，与 `Bᵀ ≠ B` 矛盾。因此 `B` 不与 `A` 合同。 -/
theorem p1_d : p1_d_stmt := by
  intro K _ h
  -- 反例：`A = [[1, 0], [0, 0]]`，`B = [[0, 1], [0, 0]]`。
  let A : Matrix (Fin 2) (Fin 2) K := !![1, 0; 0, 0]
  let B : Matrix (Fin 2) (Fin 2) K := !![0, 1; 0, 0]
  have hAB := h 2 A B
  -- 第一步：`A` 与 `B` 的列空间相同（都等于 `span {![1, 0]}`），从而秩相同。
  have hcols : Set.range A.col = Set.range B.col := by
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact ⟨1, by ext j; fin_cases j <;> simp [A, B, Matrix.col]⟩
      · exact ⟨0, by ext j; fin_cases j <;> simp [A, B, Matrix.col]⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact ⟨1, by ext j; fin_cases j <;> simp [A, B, Matrix.col]⟩
      · exact ⟨0, by ext j; fin_cases j <;> simp [A, B, Matrix.col]⟩
  have hrank : A.rank = B.rank := by
    rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols, hcols]
  -- 第二步：`A` 对称而 `B` 不对称，故 `B` 不能与 `A` 合同。
  have hA : Aᵀ = A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hBne : Bᵀ ≠ B := by
    intro hB
    -- `Bᵀ 0 1 = B 1 0 = 0`，而 `B 0 1 = 1`。
    have h := congrFun (congrFun hB 0) 1
    simp [B, Matrix.transpose_apply] at h
  have hnot : ¬ AreCongruent A B := by
    rintro ⟨P, _, hB⟩
    apply hBne
    rw [hB]
    simp [hA, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  -- 由 `h` 的 `↔`，`A.rank = B.rank` 应推出 `AreCongruent A B`，与 `hnot` 矛盾。
  exact hnot (hAB.mpr hrank)

end

end awesome_exams.ma111.midterm.y2022_spring.p1_d
