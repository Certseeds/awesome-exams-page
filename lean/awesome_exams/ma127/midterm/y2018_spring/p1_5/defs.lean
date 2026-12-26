module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2018_spring.p1_5

@[expose] public section

/-!
# MA127 2018 春 期中 判断题 1-5 的给定对象

题面曲面为 $z=y^2-x^2$，即二次函数 $f(x,y)=y^2-x^2$ 的图像。

对一般二次多项式
$$f(x,y)=ax^2+2bxy+cy^2+dx+ey+k,$$
其二次型矩阵为 $\begin{pmatrix}a&b\\ b&c\end{pmatrix}$，行列式 $ac-b^2$。
当 $ac-b^2<0$ 时二次型是不定的（符号差 $(1,1)$），配方平移后
其图像仿射等价于标准双曲抛物面 $z=x^2-y^2$。因此以下谓词作为
“二次曲面图像是双曲抛物面”的代数刻画。
-/

/-- 函数 $f:\mathbb R^2\to\mathbb R$ 的图像是双曲抛物面：
存在二次多项式表示，且其二次型行列式 $ac-b^2<0$（不定型）。 -/
def IsHyperbolicParaboloidGraph (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ a b c d e k : ℝ, a * c - b ^ 2 < 0 ∧
    ∀ x y : ℝ,
      f x y = a * x ^ 2 + 2 * b * x * y + c * y ^ 2 + d * x + e * y + k

end

end awesome_exams.ma127.midterm.y2018_spring.p1_5
