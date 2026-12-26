module

public import awesome_exams.ma127.midterm.y2021_spring.p2_4.defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2021_spring.p2_4

@[expose] public section

/-!
# MA127 2021 春 期中 填空题 2-4

原题面：函数 $y(x)=\sin x$ 的最大曲率 $\kappa$ 为
$\underline{\quad\quad\quad}$。

答案：$1$。曲率
$$\kappa(x)=\frac{|\sin x|}{(1+\cos^2x)^{3/2}}
  =\frac{|\sin x|}{(2-\sin^2x)^{3/2}}.$$
令 $t=|\sin x|\in[0,1]$，函数 $t/(2-t^2)^{3/2}$ 在 $[0,1]$ 上递增，
故最大值在 $t=1$（如 $x=\pi/2$）处取得，$\kappa_{\max}=1$。

形式化约定：
- `curv24` 见 `defs.lean`；
- 命题断言对一切 $x$ 有 $\kappa(x)\le1$，且在 $x=\pi/2$ 处取到 $1$。
-/

/-- 第 2-4 题：$y=\sin x$ 的最大曲率为 $1$。 -/
abbrev p2_4_stmt : Prop :=
  (∀ x : ℝ, curv24 x ≤ 1) ∧ curv24 (Real.pi / 2) = 1

end

end awesome_exams.ma127.midterm.y2021_spring.p2_4
