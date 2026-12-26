module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2018_spring_2.p7

@[expose] public section

/-!
# MA127 2018 春 期中（第 2 套）第七题的给定对象

题面：求函数 $(1+x)^{1/2}$ 的二项级数的前四项。
在 $|x|<1$ 上 $(1+x)^{1/2}=\sqrt{1+x}$，其二项级数即 $x=0$ 处的
Maclaurin/Taylor 级数
$$\sum_{k=0}^{\infty}\frac{f_7^{(k)}(0)}{k!}x^k .$$
这里定义 $f_7(x)=\sqrt{1+x}$，并取其前四项（$k=0,1,2,3$）组成的
Maclaurin 多项式 `maclaurin7`。
-/

/-- 第 7 题函数 $f_7(x)=\sqrt{1+x}=(1+x)^{1/2}$。 -/
noncomputable def f7 (x : ℝ) : ℝ := Real.sqrt (1 + x)

/-- $f_7$ 在 $0$ 处的前四项 Maclaurin 多项式
$\sum_{k=0}^{3}\frac{f_7^{(k)}(0)}{k!}x^k$。 -/
noncomputable def maclaurin7 (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 4,
    (iteratedDeriv k f7 0 / (Nat.factorial k : ℝ)) * x ^ k

end

end awesome_exams.ma127.midterm.y2018_spring_2.p7
