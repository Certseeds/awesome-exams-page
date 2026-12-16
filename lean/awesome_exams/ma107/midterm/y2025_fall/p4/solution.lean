module

public import awesome_exams.ma107.midterm.y2025_fall.p4.statement

set_option linter.style.header false

namespace awesome_exams.ma107.midterm.y2025_fall.p4

public section

/-!
# 2025 秋 高等代数 I 期中 第 4 题：解答

在任意域 `K` 上，对同阶非零方阵 `A, B : Matrix (Fin n) (Fin n) K` 依次证明：
- `p4_1`：若 `A, B` 都可逆，则 `A * B` 与 `B * A` 都可逆（矩阵环中可逆元之积仍是可逆元）；
- `p4_2`：`rank (A * B) ≤ rank A`（`Matrix.rank_mul_le_left`）；
- `p4_3`：`rank (A + B) ≤ rank A + rank B`（由 `range (f + g) ≤ range f ⊔ range g` 及
  子空间维数不等式 `finrank (U ⊔ W) ≤ finrank U + finrank W`）。

三问的证明均不依赖 `n = 0` 的例外：所用引理对任意 `n : ℕ` 成立，而 `n = 0` 时前提
`IsNonzero` 本身不可满足，命题空真。
-/

/-- 第 4(i) 题：可逆矩阵的乘积可逆。`IsInvertible` 展开为 `IsUnit`（矩阵环中的可逆元），
由 `IsUnit.mul` 立得 `A * B` 与 `B * A` 均可逆。 -/
theorem p4_1 : p4_1_stmt := by
  intro K _ n A B _ _ hA hB
  unfold IsInvertible at *
  exact ⟨hA.mul hB, hB.mul hA⟩

/-- 第 4(ii) 题：`rank (A * B) ≤ rank A`，即 `Matrix.rank_mul_le_left`。 -/
theorem p4_2 : p4_2_stmt := by
  intro K _ n A B _ _
  simpa only [rank] using Matrix.rank_mul_le_left A B

/-- 第 4(iii) 题：`rank (A + B) ≤ rank A + rank B`。
把 `Matrix.rank` 展开为相应线性映射 `A.mulVecLin` 的像空间维数，利用
`(A + B).mulVecLin = A.mulVecLin + B.mulVecLin`、`range (f + g) ≤ range f ⊔ range g`
与 `finrank (U ⊔ W) ≤ finrank U + finrank W`。 -/
theorem p4_3 : p4_3_stmt := by
  intro K _ n A B _ _
  simp only [rank]
  rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
  calc
    Module.finrank K ↥(LinearMap.range (A.mulVecLin + B.mulVecLin))
        ≤ Module.finrank K
            ↥(LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin) :=
          Submodule.finrank_mono (LinearMap.range_add_le A.mulVecLin B.mulVecLin)
    _ ≤ Module.finrank K ↥(LinearMap.range A.mulVecLin) +
          Module.finrank K ↥(LinearMap.range B.mulVecLin) :=
          Submodule.finrank_add_le_finrank_add_finrank _ _

end

end awesome_exams.ma107.midterm.y2025_fall.p4
