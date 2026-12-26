module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Central

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2019_spring.p10

@[expose] public section

/-!
# MA127 2019 春 期中 第十题（Taylor 级数）的给定对象

题面函数
$$f(x)=\ln\left(x+\sqrt{x^2+1}\right)=\operatorname{arsinh}x.$$
其导数为 $f'(x)=(1+x^2)^{-1/2}$，二项级数给出
$$f'(x)=1+\sum_{k\ge1}\binom{-1/2}{k}x^{2k}
  =\sum_{k\ge0}\frac{(-1)^k\binom{2k}{k}}{4^k}x^{2k},$$
逐项积分并利用 $f(0)=0$ 得
$$f(x)=\sum_{k\ge0}\frac{(-1)^k\binom{2k}{k}}{4^k(2k+1)}x^{2k+1},
  \qquad |x|<1,$$
即 $x-\frac16x^3+\frac{3}{40}x^5-\frac{5}{112}x^7+\cdots$。
其中 $\binom{2k}{k}$ 在 Mathlib 中为 `Nat.centralBinom k`。
-/

/-- 第 10 题函数 $f(x)=\ln(x+\sqrt{x^2+1})$。 -/
noncomputable def f10 (x : ℝ) : ℝ :=
  Real.log (x + Real.sqrt (x ^ 2 + 1))

/-- 第 10 题 Taylor 级数的通项
$\dfrac{(-1)^k\binom{2k}{k}}{4^k(2k+1)}x^{2k+1}$。 -/
noncomputable def term10 (x : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * (Nat.centralBinom k : ℝ) /
    ((4 : ℝ) ^ k * ((2 * k + 1 : ℕ) : ℝ)) * x ^ (2 * k + 1)

end

end awesome_exams.ma127.midterm.y2019_spring.p10
