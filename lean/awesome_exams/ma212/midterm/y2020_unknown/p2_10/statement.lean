module

public import awesome_exams.ma212.midterm.y2020_unknown.p2_10.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2020_unknown.p2_10

open MeasureTheory

@[expose] public section

/-!
# MA212 2020 期中 填空题 2-10

原题面：设随机变量 $X$ 服从均匀分布 $X\sim U(a,b)$（$a>0$），且
$P(0<X<3)=\frac14$、$P(X>4)=\frac12$（原题写 $P(x>4)$，视为 $P(X>4)$），
则 $P(1<X<5)=\underline{\quad\quad\quad}$。

答案：$\frac34$。设 $X$ 在 $(a,b)$ 上均匀分布，由 $P(X>4)=1/2$ 得
$(b-4)/(b-a)=1/2$，即 $a+b=8$。又 $a>0$，$P(0<X<3)=\frac14$ 给出
$(3-a)/(b-a)=\frac14$（需 $a<3<b$），代入 $b=8-a$ 得
$4(3-a)=8-2a$，故 $a=2,\ b=6$。于是 $(1,5)\cap(2,6)=(2,5)$，
$$P(1<X<5)=\frac{5-2}{6-2}=\frac34.$$
注：此处的数学真值为 $\frac34$；若回忆版参考答案记作 $1$，
则疑为题干区间笔误（如 $P(1<X<7)$ 或 $P(0<X<6)$ 才是 $1$），
本形式化以题面数据推出的 $\frac34$ 为准。
-/

/-- 填空题 2-10：由 $U(a,b)$ 的两个给定概率推出 $a=2,b=6$，且
$P(1<X<5)=3/4$。 -/
abbrev p2_10_stmt : Prop :=
  ∀ a b : ℝ, 0 < a → a < b →
    (uniformMeasure210 a b).real (Set.Ioo (0 : ℝ) 3) = 1 / 4 →
    (uniformMeasure210 a b).real (Set.Ioi (4 : ℝ)) = 1 / 2 →
    a = 2 ∧ b = 6 ∧ (uniformMeasure210 a b).real (Set.Ioo (1 : ℝ) 5) = 3 / 4

end

end awesome_exams.ma212.midterm.y2020_unknown.p2_10
