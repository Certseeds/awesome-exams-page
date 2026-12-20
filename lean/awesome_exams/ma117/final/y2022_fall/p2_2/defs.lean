module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2022_fall.p2_2

@[expose] public section

/-!
# MA117 2022 秋 期末 第 2-2 题（填空题）的给定对象

原题面：若 $f(x)=(1+x)(1+2x)\cdots(1+10x)$，则 $f'(0)=$
$\underline{\quad\quad\quad}$。

计算：$f(0)=1$。展开乘积后，$f(x)$ 中 $x$ 的一次项系数为
$1+2+\cdots+10=55$，更高次项在 $x=0$ 处导数为 $0$，故 $f'(0)=55$。
（也可由乘积求导法则：
$f'(0)=\sum_{k=1}^{10}\prod_{j\ne k}(1+j\cdot0)=\sum_{k=1}^{10}1=55$。）

答案：55。
-/

/-- 第 2-2 题的函数 $f(x)=\prod_{k=1}^{10}(1+kx)$。 -/
noncomputable def f2_2 (x : ℝ) : ℝ :=
  ∏ k ∈ Finset.range 10, (1 + ((k : ℝ) + 1) * x)

end

end awesome_exams.ma117.final.y2022_fall.p2_2
