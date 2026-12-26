module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2025_spring.p1_1

@[expose] public section

/-!
# MA127 2025 春 期中 选择题 1-1 的给定对象

题面：曲面 $2x^2+y^2=z$ 的类型（双叶双曲面 / 椭圆锥 / 单叶双曲面 /
椭圆抛物面）。

本题无答案文件，结论为主代理演算核定：曲面写成二元二次函数
$f(x,y)=2x^2+y^2$ 的图像，其二次型矩阵
$\begin{pmatrix}2&0\\0&1\end{pmatrix}$ 正定（$ac-b^2=2>0$），
故为椭圆抛物面，正确选项为 (D)。

形式化约定：
- 谓词 `IsEllipticParaboloidGraph f` 表示 $f$ 是某二次多项式
  $ax^2+2bxy+cy^2+dx+ey+k$ 且其二次型正定
  （$a>0,\ c>0,\ ac-b^2>0$），即图像经平移后为椭圆抛物面；
- 仿照 2018 春期中 1-5 的双曲抛物面谓词
  `IsHyperbolicParaboloidGraph`（不定二次型对应双曲抛物面，
  正定二次型对应椭圆抛物面）。
-/

/-- 函数 $f:\mathbb R^2\to\mathbb R$ 的图像是椭圆抛物面：
存在二次多项式表示且其二次型正定（$a>0,\ c>0,\ ac-b^2>0$）。 -/
def IsEllipticParaboloidGraph (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ a b c d e k : ℝ,
    0 < a ∧ 0 < c ∧ a * c - b ^ 2 > 0 ∧
      ∀ x y : ℝ,
        f x y = a * x ^ 2 + 2 * b * x * y + c * y ^ 2 + d * x + e * y + k

end

end awesome_exams.ma127.midterm.y2025_spring.p1_1
