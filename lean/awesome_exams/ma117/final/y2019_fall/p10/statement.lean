module

public import awesome_exams.ma117.final.y2019_fall.p10.defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2019_fall.p10

@[expose] public section

/-!
# 第 10 题（盐量应用题）

题面：$1600\,\mathrm{L}$ 水箱半满（$800\,\mathrm{L}$ 清水），
$t=0$ 时浓度 $0.0625\,\mathrm{kg/L}$ 的盐溶液以 $16\,\mathrm{L/min}$
流入，混合液以 $8\,\mathrm{L/min}$ 流出。求装满时的含盐量。

体积 $V(t)=800+8t$，装满时 $t=100$。设含盐量 $y(t)$，则
$y'=1-\frac{y}{100+t}$，$y(0)=0$，解得
$y(t)=\frac{t^2/2+100t}{100+t}$，故 $y(100)=75\,\mathrm{kg}$。
本命题断言：装满时刻体积为 $1600$，`saltSolution` 满足该初值问题（解的存在性），
且任何满足该初值问题的 $y$ 都满足 $y(100)=75$。
-/

/-- 第 10 题命题：水箱在 $t=100$ 时装满，显式解 `saltSolution` 满足初值问题，
且任何满足初值问题的解均有 $y(100)=75$ 千克。 -/
abbrev p10_stmt : Prop :=
  tankVolume 100 = 1600 ∧
    SaltIVP saltSolution ∧
    ∀ y : ℝ → ℝ, SaltIVP y → y 100 = 75

end

end awesome_exams.ma117.final.y2019_fall.p10
