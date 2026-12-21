module

public import awesome_exams.ma127.final.y2020_spring.p2_1.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring.p2_1

@[expose] public section

/-!
# MA127 2020 春 期末 2-1（选择题）

原题面：设 $R:(x-1)^2+y^2\le1$，则二重积分
$\iint_R f(x,y)\,dA$ 不等于下列哪一个？
(A) $\int_0^2\int_{-\sqrt{2x-x^2}}^{\sqrt{2x-x^2}}f(x,y)\,dy\,dx$
(B) $\int_{-1}^1\int_{1-\sqrt{1-y^2}}^{1+\sqrt{1-y^2}}f(x,y)\,dx\,dy$
(C) $\int_0^{2\pi}\int_0^1f(1+r\cos\theta,r\sin\theta)\,r\,dr\,d\theta$
(D) $\int_0^{2\pi}\int_0^{2\cos\theta}f(r\cos\theta,r\sin\theta)\,r\,dr\,d\theta$

正确选项：(D)。

理由：圆盘 $R$ 以 $(1,0)$ 为圆心、半径 $1$。选项 (A)、(B) 是圆盘的
直角坐标切片，(C) 是以 $(1,0)$ 为极点的极坐标参数化，均等于
$\iint_R f\,dA$。选项 (D) 使用的是以原点为极点、$0\le r\le 2\cos\theta$ 的
极坐标区域；当 $\theta\in(\pi/2,3\pi/2)$ 时上限 $2\cos\theta<0$，
且 $r\ge0$ 仅能覆盖 $\cos\theta\ge0$ 的部分，整周积分还带反向符号贡献，
因此不恒等于 $\iint_R f\,dA$。例如 $f\equiv1$ 时 (D) 的值为
$\int_0^{2\pi}2\cos^2\theta\,d\theta=2\pi$，而 $R$ 的面积为 $\pi$。

形式化说明：
- 对任意连续函数 $f$，选项 (A)、(B)、(C) 的迭代积分均等于圆盘 $R$ 上的
  二维 Lebesgue 积分 `diskIntegral2_1 f`（其中 (A)、(B) 为直角坐标切片，
  (C) 为以 $(1,0)$ 为极点的极坐标变换）；
- 选项 (D) 不是恒等公式：存在连续函数 $f$ 使其迭代积分不等于
  `diskIntegral2_1 f`（取 $f\equiv1$ 即可验证）。
-/

/-- 第 2-1 题：对任意连续 $f$，选项 (A)、(B)、(C) 的迭代积分都等于圆盘
$R$ 上的二重积分；而存在连续 $f$ 使选项 (D) 的迭代积分不等于该积分
（正确选项为 (D)）。 -/
abbrev p2_1_stmt : Prop :=
  (∀ f : ℝ → ℝ → ℝ, Continuous2_1 f →
    optionA2_1 f = diskIntegral2_1 f ∧
      optionB2_1 f = diskIntegral2_1 f ∧
      optionC2_1 f = diskIntegral2_1 f) ∧
    (∃ f : ℝ → ℝ → ℝ,
      Continuous2_1 f ∧ optionD2_1 f ≠ diskIntegral2_1 f)

end

end awesome_exams.ma127.final.y2020_spring.p2_1
