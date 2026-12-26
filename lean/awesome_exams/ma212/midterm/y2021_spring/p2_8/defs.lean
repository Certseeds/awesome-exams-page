module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2021_spring.p2_8

open MeasureTheory

@[expose] public section

/-!
# MA212 2021 春 期中 填空题 2-8 的给定对象

原题面：设 $(X,Y)$ 的联合密度函数为
$$f(x,y)=\begin{cases}\frac12,&x\in[0,1],\ y\in[0,2],\\0,&\text{其它}.\end{cases}$$
则事件 $\{X\le0.5\}$ 与 $\{Y\le0.5\}$ 至少一个发生的概率为
$\underline{\quad\quad\quad}$。

独立核算与答案：矩形 $[0,1]\times[0,2]$ 面积为 $2$，密度为 $1/2$，
总概率为 $1$。对立事件为 $\{X>1/2,\ Y>1/2\}$，其区域面积为
$\frac12\cdot\frac32=\frac34$，概率为 $\frac12\cdot\frac34=\frac38$。
故所求概率为 $1-\frac38=\frac58$。

建模约定：`joint28` 为密度 $\frac12\mathbf 1_{[0,1]\times[0,2]}$
关于平面 Lebesgue 测度 `volume` 的加权限制测度。
-/

/-- 联合密度测度：在 $[0,1]\times[0,2]$ 上密度为 $1/2$。 -/
noncomputable def joint28 : Measure (ℝ × ℝ) :=
  ENNReal.ofReal ((1 : ℝ) / 2) • volume.restrict
    (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 2)

end

end awesome_exams.ma212.midterm.y2021_spring.p2_8
