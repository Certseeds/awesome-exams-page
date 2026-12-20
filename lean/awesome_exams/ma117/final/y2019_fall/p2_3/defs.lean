module

public import Mathlib.Analysis.Complex.Trigonometric -- shake: keep

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2019_fall.p2_3

@[expose] public section

/-!
# MA117 2019 秋 期末 第 2(3) 题（选择题）

题面：设 $\lim_{x\to0^+}f(x)=a$，$\lim_{x\to0^-}f(x)=b$，则
$$\lim_{x\to0^-}\bigl(f(x-\sin x)+2f(x^2+x)\bigr)$$
等于多少？选项：(A) $a+2b$，(B) $b+2a$，(C) $3a$，(D) $3b$。

正确选项为 (D)。当 $x\to0^-$ 时，
$x-\sin x\sim x^3/6<0$ 且 $x^2+x=x(x+1)<0$（$x$ 接近 $0^-$），
故两个复合自变量均从左侧趋于 $0$，两项分别趋于 $b$，总和为 $3b$。

形式化约定：
- 右极限与左极限分别用滤子 `𝓝[>] 0`、`𝓝[<] 0`；
- 结论为 `Tendsto ... (𝓝[<] 0) (𝓝 (3 * b))`。
-/

/- 无额外题面对象；单侧极限、`Tendsto` 与三角、幂函数均为 Mathlib 标准定义。 -/

end

end awesome_exams.ma117.final.y2019_fall.p2_3
