module

public import awesome_exams.ma127.final.y2020_spring.p8.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring.p8

@[expose] public section

/-!
# MA127 2020 春 期末 第 8 题

原题面：求 $f(x,y)=e^{-x^2-y^2}(x^2+2y^2)$ 在闭圆盘
$x^2+y^2\le4$ 上的绝对最大值与最小值。

答案：绝对最大值 $2e^{-1}$（在 $(0,\pm1)$ 取得），绝对最小值 $0$
（在 $(0,0)$ 取得）。

推导：令 $s=x^2+y^2\in[0,4]$，则 $f=e^{-s}(s+y^2)$。
对固定 $s$，$y^2\in[0,s]$：
- 最大值在 $y^2=s$（即 $x=0$）时取到，$f=e^{-s}\cdot2s$，其最大值在
  $s=1$ 处为 $2e^{-1}$；边界 $s=4$ 时最大为 $8e^{-4}<2e^{-1}$；
- 最小值在 $y^2=0$（即 $y=0$）时取到，$f=e^{-s}\cdot s\ge0$，仅当
  $s=0$ 时为 $0$。

命题断言：$(0,\pm1)$ 为最大点，$(0,0)$ 为最小点，函数值域在
$[0,2e^{-1}]$ 内，且等号仅分别在上述点取得。
-/

/-- 第 8 题：$f$ 在闭圆盘 $x^2+y^2\le4$ 上的绝对最大值为 $2e^{-1}$
（在 $(0,\pm1)$ 取得），绝对最小值为 $0$（在 $(0,0)$ 取得）。 -/
abbrev p8_stmt : Prop :=
  maxPointA8 ∈ disk8 ∧ maxPointB8 ∈ disk8 ∧ minPoint8 ∈ disk8 ∧
  f8 maxPointA8 = 2 * Real.exp (-1) ∧
  f8 maxPointB8 = 2 * Real.exp (-1) ∧
  f8 minPoint8 = 0 ∧
  (∀ p ∈ disk8, 0 ≤ f8 p ∧ f8 p ≤ 2 * Real.exp (-1)) ∧
  (∀ p ∈ disk8,
    f8 p = 2 * Real.exp (-1) ↔ p = maxPointA8 ∨ p = maxPointB8) ∧
  (∀ p ∈ disk8, f8 p = 0 ↔ p = minPoint8)

end

end awesome_exams.ma127.final.y2020_spring.p8
