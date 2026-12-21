module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring.p3_2

@[expose] public section

/-!
# MA127 2020 春 期末 3-2 的给定对象

原题面：设 $f(x,y,z)=\left(\dfrac{x}{y}\right)^{\frac{1}{z}}$，则
$df(1,1,1)=\underline{\quad\quad\quad}$。

形式化口径：
- 将三元函数定义为 `f3_2 : (Fin 3 → ℝ) → ℝ`，其中
  `p 0 = x`、`p 1 = y`、`p 2 = z`；
- 全微分 $df(1,1,1)$ 用标准 Fréchet 导数 `HasFDerivAt` 表达。
-/

/-- 题设函数 $f(x,y,z)=\left(\dfrac{x}{y}\right)^{\frac{1}{z}}$。 -/
noncomputable def f3_2 (p : Fin 3 → ℝ) : ℝ :=
  (p 0 / p 1) ^ (1 / p 2)

end

end awesome_exams.ma127.final.y2020_spring.p3_2
