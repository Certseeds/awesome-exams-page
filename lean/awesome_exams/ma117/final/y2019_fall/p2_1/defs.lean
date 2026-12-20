module

public import Mathlib.Analysis.Calculus.Deriv.Basic -- shake: keep

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2019_fall.p2_1

@[expose] public section

/-!
# MA117 2019 秋 期末 第 2(1) 题（选择题）

题面：设 $g$ 是一一映射，$g(1)=3$，$g(3)=1$，$g'(1)=4$，$g'(3)=28$，
求 $(g^{-1})'(3)$。选项：
(A) $1/4$，(B) $1/28$，(C) $1/3$，(D) $4$。

正确选项为 (A)，即 $(g^{-1})'(3)=1/4$。

形式化约定：
- 用 `Function.LeftInverse h g` 表示 $h$ 是 $g$ 在值域上的反函数
  （$h(g(x))=x$ 对所有 $x$ 成立；$g$ 单射保证其唯一性）；
- $g$ 在 $1,3$ 的导数用 `HasDerivAt` 表达，故 $g'(1)=4$ 与 $g'(3)=28$；
- 题面的 $(g^{-1})'(3)$ 以“$h$ 在 $3$ 处可微”为前提（记法本身预设导数存在），
  结论为 `deriv h 3 = 1/4`。
-/

/- 第 2(1) 题的反函数导数计算：$h$ 是 $g$ 的反函数且在 $3$ 可微。 -/

end

end awesome_exams.ma117.final.y2019_fall.p2_1
