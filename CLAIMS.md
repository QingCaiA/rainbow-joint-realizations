# 定理到形式证明的对应表

[论文](PAPER.md) · [查新](PRIORITY.md) · [类型与公理摘要](verification/summary.txt) · [逐项声明及证明打印](verification/check.txt) · [来源](NOTICE.md)

除特别注明外，下列声明在 Rainbow.Joint 命名空间。表中同一行可以包含引理和主定理。源代码的全称命题优先于简称。具名公开定理和引理由 [Audit.lean](Audit.lean) 逐项检查类型、传递公理和证明项。私有声明、定义及生成的辅助声明一并进入全库公理审计和重放。

## 原题接口

| 论文记号 | 源码 | 检查要点 |
|---|---|---|
| 指定向量与回避 $U_H(k,N)$ | [Graph.Universal](Rainbow/Graph.lean)、[Tiers.Exact](Rainbow/Template.lean) | $n$ 从 $N$ 起全称量化。配额为 Fin k 到自然数的函数，总和为二项式。边用有序对计两次，对角线不计，故每色质量等于配额的两倍 |
| 彩虹副本、森林、冲突标签 | [Tiers.Copy、HasCycle、Split](Rainbow/Transfer.lean#L16) | 嵌入在顶点集上单射。相等颜色只能来自同一边或其反向。非边无条件。标签数按像集计 |
| 线性、超线性、精确 $k^{4/3}$ 阶 | [Linear8](Rainbow/JointRoot.lean#L31)、[ThetaLinear、Superlinear](Rainbow/Threshold.lean#L82)、[Routes.Middle](Rainbow/Orders.lean) | 分别给显式上常数 8、通常的双边线性常数、超过每个常数倍和 $k^{4/3}$ 双边界。各自涉及合格起点集的最小元。不存在最小元时不把无穷当成通过 |
| 全体合格起点下界 | [CubeLower、AboveLinear](Rainbow/Triple.lean#L23) | 不要求起点存在，故另用 cyclic_upper 和 least_orders 闭合。只在有边且满足覆盖条件的双向定理中主张最终存在 |
| 基图及边索引 | [Routes.Adj](Rainbow/Subdivide.lean)、[Bip、Dense](Rainbow/Dichotomy.lean)、[Parallel、Multiplicity、Triple](Rainbow/Triple.lean#L12) | 端点函数定义在边编号上。反向也计入重数。新点与原点为不交和。二部性只问原点 |

## 新证明及直接推论

| 论文位置 | 主声明与证明 | 结论的范围 |
|---|---|---|
| §2 | [reserve](Rainbow/Mirror.lean#L47)、[staircase](Rainbow/Staircase.lean#L56)、[synchronize](Rainbow/Sync.lean#L52) | 每个 $k\ge1$、每个 $n\ge8k$ 及每份合法向量。互补切点按色守恒，主次两种位置共用一个次序 |
| §3 | [pull_slot](Rainbow/Sync.lean#L79)、[joint、five_necessary、upper、linear、cutoff](Rainbow/JointRoot.lean#L39) | 同一反例向量作用于两个实现。给出所有正整数的保证起点和最终最小元上下界 |
| §3 | [local_of_slot](Rainbow/JointRoot.lean#L13)、[peel、five_rows、five_split](Rainbow/Five.lean#L21) | 每点见证并集计数。任意二元行系统，首点的冲突度数至多一或二。得到五标签只需弱划分和 Local |
| §3 | [realize_slot、model_iff](Rainbow/Model.lean#L54) | 先选一个有限色数，所有更大阶数各自存在一份配额和一个含彩虹目标的同步染色。这里不要求对所有配额或所有染色成立 |
| §4 | [Sharp.slots、binary、needs_five](Rainbow/Sharp.lean#L59) | 普通五点团的一重细分，指定行系统时的下限 |
| §4 | [Sharp.pin_slots、no_four](Rainbow/Sharp.lean#L137)、[ordered、sharp、sizes、degeneracy](Rainbow/Sharp.lean#L368) | 109 点见证在两项检验下允许重选森林仍需五标签。没有给实际强迫下界 |
| §5 | [static_iff、two_forests](Rainbow/Unification.lean#L12)、[Defect.uniform_account](Rainbow/Deficit.lean#L377)、[same_set、density_tests、recovers](Rainbow/Unification.lean#L40) | 等价于逐行相同的标记。两片边森林。固定一个集合同时满足全部不可剥空子图的预算。收回旧端点计数、一般嵌套预算及两个稠密边界的必要性 |
| §6 | [local_iff_layered](Rainbow/Double.lean#L42)、[lift_layered、slots_iff_layered、ordered_subdivision、joint_iff_layered、layered_upper](Rainbow/Lift.lean#L44) | 任意重数下的精确有限检验。逆向通过插入中点构造次序。没有反向强迫结论 |
| §6 | [layered_colourable、chromatic_test、chromatic_obstruction、six_clique、double_clique](Rainbow/Double.lean#L151) | 计重数后分别得到五、三、二色必要条件。普通六点团和二重四点团可以是较大底图的一部分 |
| §6 | [triple_obstruction、triple_dichotomy](Rainbow/Triple.lean#L151) | 仅三重支撑已非二部即足以给线性。所有正重数至少三时，含合格起点下界的双向判据 |
| §6 | [check_slot、check_failure、forced_roles、glued](Rainbow/RoutesTest.lean#L68) | 任意有限简单图按直边与二步路数量的必要条件。对共点判据只假设六个点对的路径数下界 |
| §6 | [direct、chain、rectangle_rule_forced、covered_forces、legal_of_slots、mixed、covered_dichotomy](Rainbow/RoutesTest.lean#L104) | 二重对配合强制异侧的边。给直接可查的覆盖条件及较弱的逻辑假设 |
| §6 | [bipartite_lower、beyond_linear](Rainbow/Triple.lean#L43)、[degree_two、four_cycle](Rainbow/Threshold.lean#L13)、[cyclic_upper、least_orders、triple_orders](Rainbow/Threshold.lean#L89) | 二部下界取已有矩形输入。对至少有一条边且覆盖的底图，在实际最小起点上得线性与超线性等价。精确中间阶另有密度假设 |
| §7 | [Three.axis、old_copy、separation](Rainbow/Three.lean#L45)、[Three.moving、strict](Rainbow/Unification.lean#L86) | 三重三角形的细分通过旧有序划分、旧端点限制与旧嵌套标记，失败于新检验。有限颜色表使用内核归约 |
| §7 | [Petals.slots、no_split、no_labels、separated](Rainbow/Petals.lean) | 每个中心有 $t\ge3$ 个私有三角形，任取 $p<t$。单实现能容纳，联合检验排除 |

## 继承的输入和验收

* [不等行扣账](Rainbow/Unequal.lean)、[付费](Rainbow/Payments.lean)、[矩形赋色](Rainbow/RowShares.lean)、[有序划分实现](Rainbow/Frame.lean)及[一般线性下界](Rainbow/LinearLower.lean)是既有定理。
* [矩形供给](Rainbow/Orders.lean)、[短路容量](Rainbow/PackingLaw.lean)、[二部稠密分支](Rainbow/Dichotomy.lean)、[零列等通用上界](Rainbow/Upper.lean)已在前作证明。一般嵌套标记、[饱和判据](Rainbow/Saturation.lean#L147)、[清除边判据](Rainbow/Clearing.lean#L188)及[旧预算](Rainbow/Deficit.lean#L315)均有公开来源。
* 数值例子是对程序的测试，未用作未证明的假设。日志最后列出全体核验输入的 SHA-256。重放器从只含外部依赖的环境开始，检查同名重复项、拒绝项目公理与不安全或部分声明并核对每个名称已写入内核环境。详见 [Replay.lean](Replay.lean) 和 [verify.py](verify.py)。
