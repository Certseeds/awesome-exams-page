module

public import awesome_exams.ma212.final.y2020_spring.p1_4.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2020_spring.p1_4

@[expose] public section

open MeasureTheory ProbabilityTheory

/-!
# MA212 2020 春 期末 选择题 1-4

原题面：设随机变量 $X$ 和 $Y$ 相互独立，且都服从正态分布 $N(0,3^2)$，
设 $X_1,X_2,\cdots,X_9$ 和 $Y_1,Y_2,\cdots,Y_9$ 分别是来自两总体的简单随机样本，
则统计量
$U=\frac{\sum_{i=1}^{9}X_i}{\sqrt{\sum_{i=1}^{9}Y_i^2}}$
服从分布是( )。
- (A) $t(9)$；
- (B) $t(8)$；
- (C) $N(0,81)$；
- (D) $N(0,9)$。

独立核算：
设 $Z_i=X_i/3$、$W_i=Y_i/3$，则 $Z_i,W_i$ 独立同分布于 $N(0,1)$。
于是
$\sum_{i=1}^9 X_i=3\sum_{i=1}^9 Z_i\sim N(0,9\cdot 9)=N(0,81)$，
且
$\sum_{i=1}^9 Y_i^2=9\sum_{i=1}^9 W_i^2\sim 9\chi^2(9)$，并且与分子独立。
因此
$$
U=\frac{\sum X_i}{\sqrt{\sum Y_i^2}}
=\frac{3S}{\sqrt{9V}}
=\frac{S}{\sqrt V}
=\frac{S/3}{\sqrt{V/9}}.
$$
记 $S=\sum_{i=1}^9 Z_i\sim N(0,9)$、$V=\sum_{i=1}^9 W_i^2\sim\chi^2(9)$，
则 $U=\frac{3S}{\sqrt{9V}}=\frac{S/3}{\sqrt{V/9}}$。
由于 $S/3\sim N(0,1)$ 且与 $V$ 独立，按 Student $t$ 分布定义
$t(9)=\frac{Z}{\sqrt{V/9}}$（$Z\sim N(0,1)$ 与 $V\sim\chi^2(9)$ 独立），
故 $U\sim t(9)$。
（检验正确选项 (A)。）

答案：(A) $t(9)$。
-/

/-- 第 1-4 题：统计量 $U$ 的分布等于自由度为 $9$ 的 Student $t$ 分布
（显式密度测度 `studentTMeasure14`）。 -/
abbrev p1_4_stmt : Prop :=
  (sampleMeasure14).map U14 = studentTMeasure14

end

end awesome_exams.ma212.final.y2020_spring.p1_4
