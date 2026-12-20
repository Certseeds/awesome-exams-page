module

public import awesome_exams.ma103.final.y2024_spring.p2_1.defs

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2024_spring.p2_1

open scoped Matrix

@[expose] public section

/-!
# MA103 2024 春 期末 2-1

题面：设
$$A = \begin{pmatrix} a & b & -3/7 \\ -3/7 & c & 2/7 \\ 2/7 & d & e \end{pmatrix}$$
为正交矩阵，求 $a$ 与 $e$。

由正交矩阵列向量单位长：第一列范数平方给出
$a^2 + 9/49 + 4/49 = 1$，故 $a = \pm 6/7$；第三列范数平方给出
$9/49 + 4/49 + e^2 = 1$，故 $e = \pm 6/7$。
再由第一列与第三列正交：
$a(-3/7) + (-3/7)(2/7) + (2/7)e = 0$，即 $14e - 21a = 6$；
代入 $a, e \in \{\pm 6/7\}$ 得唯一解 $a = -6/7$，$e = -6/7$。
（取 $c = 6/7, b = -2/7, d = 3/7$ 可得一个具体正交矩阵，验证前提非空。）
-/

/-- 2-1：若题设形状的实矩阵 $A$ 为正交矩阵，则 $a = -6/7$ 且 $e = -6/7$。 -/
abbrev p2_1_stmt : Prop :=
  ∀ a b c d e : ℝ,
    IsOrthogonal (matA a b c d e) → a = -(6 / 7) ∧ e = -(6 / 7)

end

end awesome_exams.ma103.final.y2024_spring.p2_1
