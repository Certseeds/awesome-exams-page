module

public import awesome_exams.ma212.midterm.y2020_unknown.p3_2.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2020_unknown.p3_2

@[expose] public section

/-!
# MA212 2020 期中 解答题 3-2

原题面：猎人在距猎物 $100$ m 处第一次射击，命中概率为 $0.5$。
若第一次未中，在 $150$ m 处第二次射击；若第二次仍未中，
在 $200$ m 处第三次射击；若第三次未中则猎物逃脱。
已知命中概率与距离成反比 $P(X=x)=k/x$（$x$ 为距离，$k$ 为常数），
求猎物被击中的概率。

答案：$\frac34$。由第一次命中率 $k/100=1/2$ 解得 $k=50$，
故三次命中率依次为 $\frac12,\frac13,\frac14$，全部未中概率为
$(1-\frac12)(1-\frac13)(1-\frac14)=\frac14$，
从而至少命中一次的概率为 $1-\frac14=\frac34$。
-/

/-- 解答题 3-2：由 $k/100=1/2$ 推出 $k=50$，三次命中率分别为
$1/2,1/3,1/4$，且猎物被击中的概率为 $1-\mathrm{missAll32}=3/4$。 -/
abbrev p3_2_stmt : Prop :=
  ∀ k : ℝ, hitProb32 k 100 = 1 / 2 →
    k = 50 ∧ hitProb32 k 150 = 1 / 3 ∧ hitProb32 k 200 = 1 / 4 ∧
      1 - missAll32 k = 3 / 4

end

end awesome_exams.ma212.midterm.y2020_unknown.p3_2
