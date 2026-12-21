module

public import awesome_exams.ma127.final.y2023_spring.p1_5.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2023_spring.p1_5

@[expose] public section

/-!
# MA127 2023 春 期末 选择题 1-5

题面：
$\displaystyle\int_{0}^{\frac{\pi}{4}}
 \int_{0}^{2\cos\theta} f(r\cos\theta,r\sin\theta)\,r\,dr\,d\theta=$

- (A) $\int_{0}^{1}\int_{y}^{\sqrt{2y-y^{2}}}f(x,y)\,dx\,dy$
- (B) $\int_{0}^{1}\int_{1-\sqrt{1-y^{2}}}^{y}f(x,y)\,dx\,dy$
- (C) $\int_{0}^{1}\int_{-x}^{x}f(x,y)\,dy\,dx
       +\int_{1}^{2}\int_{-\sqrt{2x-x^{2}}}^{\sqrt{2x-x^{2}}}f(x,y)\,dy\,dx$
- (D) $\int_{0}^{1}\int_{0}^{x}f(x,y)\,dy\,dx
       +\int_{1}^{2}\int_{0}^{\sqrt{2x-x^{2}}}f(x,y)\,dy\,dx$

区域 $0\le\theta\le\pi/4$、$0\le r\le2\cos\theta$ 即圆盘
$(x-1)^2+y^2\le1$ 在直线 $y=x$ 下方、$x$ 轴上方的部分；
按 $x\in[0,1]$ 与 $x\in[1,2]$ 切片分别得 $0\le y\le x$ 与
$0\le y\le\sqrt{2x-x^2}$，即选项 (D)。
取 $f\equiv1$ 可算出极坐标积分值为 $\pi/4+1/2$，
而 (A)、(B)、(C) 分别为 $\pi/4-1/2$、$\pi/4-1/2$、$1+\pi/2$，均不相等。
-/

/-- 1-5 题：对任意连续 $f$，极坐标积分等于选项 (D) 的表达式；
且 (A)、(B)、(C) 均不恒等于该积分（正确选项为 (D)）。 -/
abbrev p1_5_stmt : Prop :=
  (∀ f : ℝ → ℝ → ℝ, Continuous2_15 f →
    polarIntegral15 f = optionD15 f) ∧
    ¬ (∀ f : ℝ → ℝ → ℝ, Continuous2_15 f →
      polarIntegral15 f = optionA15 f) ∧
      ¬ (∀ f : ℝ → ℝ → ℝ, Continuous2_15 f →
        polarIntegral15 f = optionB15 f) ∧
        ¬ (∀ f : ℝ → ℝ → ℝ, Continuous2_15 f →
          polarIntegral15 f = optionC15 f)

end

end awesome_exams.ma127.final.y2023_spring.p1_5
