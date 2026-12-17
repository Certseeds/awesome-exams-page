module

public import awesome_exams.ma111.midterm.y2020_spring.p4.defs

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2020_spring.p4

@[expose] public section

/-!
# 2020 春 高等代数 II 期中 第 4 题：命题

题面：假设 $A \in M_5(\mathbb{C})$ 在 $\mathbb{C}$ 中仅有的特征值是 $0$ 和 $1$，并且 $A$ 的
最小多项式次数是 $3$。写出 $A$ 的 Jordan 标准形所有可能的形式。
（若某些形式只有 Jordan 块排序不同，可以只写其中的一个。）

`p4_stmt` 断言“`candidate 0, …, candidate 7` 是满足题面条件（`Admissible`）的 `5 × 5` 复矩阵
按相似（即不计 Jordan 块排序）分类的全部可能形式”，由三部分合取组成：

1. `∀ i : Fin 8, Admissible (candidate i)`：`8` 个候选都确实满足题面条件，即都可能出现；
2. `∀ i j : Fin 8, i ≠ j → ¬ AreSimilar (candidate i) (candidate j)`：`8` 个候选两两不相似
   （Jordan 块排序不同但相似的矩阵不计为不同形式）；
3. `∀ A : Matrix (Fin 5) (Fin 5) ℂ, Admissible A → ∃ i : Fin 8, AreSimilar A (candidate i)`：
   任意满足题面条件的矩阵都与 `8` 个候选之一相似（没有遗漏的可能形式）。

由第 2、3 条，`8` 个候选恰为各相似类的代表元：任何 `Admissible` 的 `A` 与其中唯一一个
`candidate i` 相似；由第 1 条，这 `8` 种形式都确实可能出现。因此“所有可能的形式共 `8` 种”
（不计 Jordan 块排序）等价于 `p4_stmt`。
-/

/-- 第 4 题：`A ∈ M_5(ℂ)` 在 `ℂ` 中仅有的特征值为 `0` 和 `1`（二者都出现）且最小多项式次数
为 `3` 时，其 Jordan 标准形不计 Jordan 块排序恰有 `8` 种可能形式，即 `candidate 0, …, candidate 7`
（规范顺序为所有 `0` 特征值块在前、`1` 特征值块在后）。(1) 这 `8` 个候选都满足条件；
(2) 它们两两不相似；(3) 任意满足条件的 `A` 都与其中一个相似。 -/
abbrev p4_stmt : Prop :=
  (∀ i : Fin 8, Admissible (candidate i)) ∧
    (∀ i j : Fin 8, i ≠ j → ¬ AreSimilar (candidate i) (candidate j)) ∧
    (∀ A : Matrix (Fin 5) (Fin 5) ℂ, Admissible A → ∃ i : Fin 8, AreSimilar A (candidate i))

end

end awesome_exams.ma111.midterm.y2020_spring.p4
