module

public import awesome_exams.ma117.final.y2018_fall.p3_1.defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2018_fall.p3_1

open MeasureTheory
open scoped Interval

@[expose] public section

/-!
# MA117 2018 秋 期末 选择题 3-1

原题面：设
$$a=\int_{-\frac{\pi}{2}}^{\frac{\pi}{2}}\frac{\sin x}{1+x^2}\cos^4x\,dx,\quad
b=\int_{-\frac{\pi}{2}}^{\frac{\pi}{2}}(\sin^3x+\cos^4x)\,dx,\quad
c=\int_{-\frac{\pi}{2}}^{\frac{\pi}{2}}(x^2\sin^3x-\cos^4x)\,dx,$$
则
- (A) $b<c<a$；
- (B) $a<c<b$；
- (C) $b<a<c$；
- (D) $c<a<b$。

正确选项为 **(D)** $c<a<b$。

计算：区间 $[-\pi/2,\pi/2]$ 关于原点对称。
- $a$ 的被积函数 $\dfrac{\sin x}{1+x^2}\cos^4x$ 为奇函数，故 $a=0$；
- $b$ 中的 $\sin^3x$ 为奇函数、积分贡献 $0$，而 $\cos^4x$ 在 $[-\pi/2,\pi/2]$ 上连续非负且在开区间
  $(-\pi/2,\pi/2)$ 内严格为正，故 $b=\int_{-\pi/2}^{\pi/2}\cos^4x\,dx>0$；
- $c$ 中的 $x^2\sin^3x$ 为奇函数、积分贡献 $0$，而 $-\cos^4x$ 在 $[-\pi/2,\pi/2]$ 上连续非正且在开区间
  $(-\pi/2,\pi/2)$ 内严格为负，故 $c=-\int_{-\pi/2}^{\pi/2}\cos^4x\,dx<0$。

因此 $c<0=a<b$，即 $c<a<b$。

形式化约定：积分 $a,b,c$ 定义在 `defs.lean` 中；命题直接断言正确选项 (D)
的排序结论 `c < a ∧ a < b`。
-/

/-- 第 3-1 题（正确选项 D）：$c<a<b$。 -/
abbrev p3_1_stmt : Prop :=
  c < a ∧ a < b

end

end awesome_exams.ma117.final.y2018_fall.p3_1
