module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic -- shake: keep

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2019_fall.p1_2

@[expose] public section

/-!
# MA117 2019 秋 期末 第 1(2) 题

题面：若 $f$ 在 $\mathbb{R}$ 上连续，则对任意实数 $a$，
$$\int_0^a f(a-x)\,dx=\int_0^a f(x)\,dx.$$

形式化约定：
- “连续”写作 `Continuous f`（对总函数 $f:\mathbb{R}\to\mathbb{R}$）；
- 定积分用 Mathlib 的区间积分 `intervalIntegral`；
- 不对 $a$ 加正性限制，因为换元 $u=a-x$ 对有向积分对任意 $a$ 成立。
-/

/- 无额外题面对象；区间积分与连续性均为 Mathlib 标准定义。 -/

end

end awesome_exams.ma117.final.y2019_fall.p1_2
