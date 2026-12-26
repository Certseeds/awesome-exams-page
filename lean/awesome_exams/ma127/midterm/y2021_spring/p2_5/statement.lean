module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2021_spring.p2_5

@[expose] public section

/-!
# MA127 2021 春 期中 填空题 2-5

原题面：若 $(z+y)^x=xy$，则 $\frac{\partial z}{\partial x}(1,2)=$
$\underline{\quad\quad\quad}$。

答案：$2-2\ln2$。在 $y=2$ 处方程化为 $(z+2)^x=2x$，
且 $z(1,2)=0$。两边取对数得 $x\ln(z+2)=\ln(2x)$，
对 $x$ 求导并代入 $x=1$、$z=0$：
$$\ln2+\frac{1}{2}\frac{\partial z}{\partial x}(1,2)=1
 \quad\Longrightarrow\quad
 \frac{\partial z}{\partial x}(1,2)=2-2\ln2.$$

形式化约定：
- 固定 $y=2$，用曲线 $\gamma(x)=z(x,2)$ 表示 $z$ 的可微切片；
  条件 $(z+2)^x=2x$ 写成
  $(\gamma(x)+2)^x=2x$ 且 $\gamma(x)+2>0$；
- 命题断言任意满足该关系（且 $\gamma(1)=0$）的 $\gamma$
  在 $x=1$ 处有导数 $2-2\ln2$。
-/

/-- 第 2-5 题：由 $(z+y)^x=xy$ 确定的隐函数满足
$\partial_x z(1,2)=2-2\ln2$。 -/
abbrev p2_5_stmt : Prop :=
  ∀ γ : ℝ → ℝ,
    γ 1 = 0 →
    (∀ x : ℝ, 0 < x → 0 < γ x + 2 ∧ (γ x + 2) ^ x = 2 * x) →
    HasDerivAt γ (2 - 2 * Real.log 2) 1

end

end awesome_exams.ma127.midterm.y2021_spring.p2_5
