module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring_2.p2_3

@[expose] public section

/-!
# MA127 2020 春 期末（第二套）2-3 的给定对象

对二元函数 $f:\mathbb R^2\to\mathbb R$，定义其对第一、第二变量的
偏导数（分别在点 $(x,y)$ 处）。
-/

/-- 二元函数 $f$ 对第一个变量在 $(x,y)$ 处的偏导数。 -/
noncomputable def partialX (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun t : ℝ => f t y) x

/-- 二元函数 $f$ 对第二个变量在 $(x,y)$ 处的偏导数。 -/
noncomputable def partialY (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun s : ℝ => f x s) y

end

end awesome_exams.ma127.final.y2020_spring_2.p2_3
