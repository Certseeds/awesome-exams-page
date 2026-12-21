module

public import awesome_exams.ma127.final.y2020_spring.p2_3.defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Order.LocalExtr

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring.p2_3

@[expose] public section

/-!
# MA127 2020 春 期末 2-3（选择题）

原题面：若 $f(x,y)=3x+4y-ax^2-2ay^2-2bxy$ 只有局部极大值，
则 (A) $2a^2>b^2$ 且 $a<0$；(B) $2a^2>b^2$ 且 $a>0$；
(C) $2a^2<b^2$ 且 $a<0$；(D) $2a^2<b^2$ 且 $a>0$。

正确选项：(B)。

理由：$f$ 的 Hessian 矩阵为
$$H=\begin{pmatrix}-2a&-2b\\-2b&-4a\end{pmatrix}.$$
$f$ 有局部极大值当且仅当 $H$ 负定：主元 $-2a<0$（即 $a>0$）且
$\det H=8a^2-4b^2>0$（即 $2a^2>b^2$）。此时驻点唯一且为严格局部极大值；
其余情形 $f$ 或呈鞍点、或无驻点、或有局部极小值，从而没有局部极大值。

命题断言：对所有 $a,b\in\mathbb R$，$f$ 存在局部极大值且不存在局部极小值当且仅当
$2a^2>b^2$ 且 $0<a$。
-/

/-- 第 2-3 题：$f(x,y)=3x+4y-ax^2-2ay^2-2bxy$ 只有局部极大值（存在局部极大值且
不存在局部极小值）当且仅当 $2a^2>b^2$ 且 $0<a$（正确选项为 (B)）。 -/
abbrev p2_3_stmt : Prop :=
  ∀ a b : ℝ,
    ((∃ p : ℝ × ℝ, IsLocalMax (planeFunc2_3 a b) p) ∧
      ¬ ∃ q : ℝ × ℝ, IsLocalMin (planeFunc2_3 a b) q) ↔
      (b ^ 2 < 2 * a ^ 2 ∧ 0 < a)

end

end awesome_exams.ma127.final.y2020_spring.p2_3
