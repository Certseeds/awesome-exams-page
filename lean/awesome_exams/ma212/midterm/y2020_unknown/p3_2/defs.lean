module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2020_unknown.p3_2

@[expose] public section

/-!
# MA212 2020 期中 解答题 3-2 的给定对象

题面：猎人在距猎物 $100$ m 处第一次射击，命中概率为 $0.5$；若第一次未中，
在 $150$ m 处第二次射击；若仍未中，在 $200$ m 处第三次射击；若第三次仍未中，
猎物逃脱。已知命中概率与距离成反比 $P(\text{命中 at }x)=k/x$，
求猎物被击中的概率。

答案：$3/4$。由 $k/100=1/2$ 得 $k=50$。三次射击的命中概率依次为
$50/100=1/2,\ 50/150=1/3,\ 50/200=1/4$。各次射击条件独立
（仅在未中后继续），三次均未中的概率为
$$(1-\tfrac12)(1-\tfrac13)(1-\tfrac14)
=\tfrac12\cdot\tfrac23\cdot\tfrac34=\tfrac14,$$
故猎物被击中（至少命中一次）的概率为 $1-\frac14=\frac34$。
-/

/-- 距离 $x$ 处的命中概率 $k/x$。 -/
noncomputable def hitProb32 (k x : ℝ) : ℝ :=
  k / x

/-- 三次射击全部未中的概率（各次未中条件概率的乘积）。 -/
noncomputable def missAll32 (k : ℝ) : ℝ :=
  (1 - hitProb32 k 100) * (1 - hitProb32 k 150) * (1 - hitProb32 k 200)

end

end awesome_exams.ma212.midterm.y2020_unknown.p3_2
