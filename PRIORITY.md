# 查新记录与结果边界

核查日期为北京时间 2026 年 12 月 13 日。比较基准为[独立论文](PAPER.md)和[形式声明](CLAIMS.md)。这里的“新增”只描述相对于下列可核对版本的增量。文献检索、数学证明、内核验收、独立同行评议分别回答不同问题。

## 1. 公开问题和时间

* [Gyárfás、Pálvölgyi、Patkós、Wales](https://arxiv.org/abs/1903.04380) 于 2019-03-11 公开三角形配额问题。[Feffer、Fu、Yan](https://arxiv.org/abs/1910.13623) 于 2019-10-30 公开改进。[Yan 的单作者预印本](https://arxiv.org/abs/2303.10748) 于 2023-03-19 提交，2023-09-12 撤回，未用该稿作为有效证明来源。
* [Jun Yan 的 Warwick 讲义](https://warwick.ac.uk/fac/sci/maths/people/staff/yan/distribution_of_colours_in_rainbow_h-free_colourings.pdf#page=31)署期 2023-05-19。[报告目录](https://warwick.ac.uk/fac/sci/maths/people/staff/yan/)也列出这次 Warwick 讨论班。讲义先以连通图引题，末页明确问所有退化度二目标的增长阶。报告日期不足以证明文件最早的上线时间。
* [Wu、Yan 的 arXiv 记录](https://arxiv.org/abs/2309.05606)载明 2023-09-11 提交。[v1 第 1–2 页](https://arxiv.org/pdf/2309.05606v1#page=2)定义 1.3 对一般图取最小起点。固定目标和正整数色数后，先对全部更大阶数和全部带编号非负配额取全称量词，再对染色取存在量词。副本只要求子图同构。引理 1.4 为子图单调性，问题 1.5 问有限性与数量级，定理 1.7–1.9 给森林、高退化图和退化度二的一般结论。本文聚焦最后一类的线性分界。没有查到原作者单列五标签、七标签或本文的混合重数条件。它们是沿母题提出的具体子问题。

## 2. 最接近的公开结果与逐项区别

本节时间为北京时间，链接锁定公开提交。下表前作在 2026-12-13 已有公开版本。早期背景另见第 3 节。重新核对了最近的定理、证明条件和反例。随本库重编的源码以[来源表](NOTICE.md)为限。

| 本文主张 | 最近的来源 | 旧方法断点和本次可验增量 |
|---|---|---|
| 任意配额上的单一次序 [synchronize](Rainbow/Sync.lean#L52) | [端点配额与七标签](https://github.com/QingCaiA/rainbow-quota-obstructions/tree/4ba894334073863bfe1d67983500446f28618f86)、[共脊书图配对](https://github.com/QingCaiA/rainbow-book-quotas/tree/63770dba3aa99f14d206d3d3ae99503dfb4b5ed1)、[有序行](https://github.com/QingCaiA/rainbow-quota-separations/tree/6eb414e5caa0d1c5fb2df77e5ce1b7cbe0cc10ae) | 已有方法能逐个分配两个标签，交叉边可从任一端付款。逐对任意填位置不能保证按一条次序付款。这里用反射行共色、互补长度、按切点同步排序，取得后邻槽位限制。一般两色扣账、内部星和按秩付费都沿用旧方法。较强约束从 $8k$ 起，旧模型从 $4k$ 起 |
| 逐点并集与五标签 [five](Rainbow/Five.lean#L103) | [两种实现联合、总量上限与七标签](https://github.com/QingCaiA/rainbow-quota-obstructions/tree/4ba894334073863bfe1d67983500446f28618f86) | 联合两份实现的量词已有。旧证按同侧整个集合总量估计平均度，分配三加四。新证保留次序，在每个同侧子集的首点计不同见证并集，得到二加三。仅这一步需要二元行和 Local，未要求有序剥点。最小起点的线性下界沿用既有计数 |
| 有限结构的锐性 [sharp](Rainbow/Sharp.lean#L388) | [固定列层的私有三角形](https://github.com/QingCaiA/rainbow-quota-obstructions/tree/4ba894334073863bfe1d67983500446f28618f86)、[普通五点团细分与列模板](https://github.com/QingCaiA/rainbow-clique-subdivisions/tree/eb2b867ae4748f3f492f00cb0a43c9bb68e7aee9) | 钉住原点的办法已有。旧的高重数方案会触犯新端点限制。新增步是用四个跨侧中点把五个原点串成路径，再固定整条路径。十条原始二步路只用一次，且能安排付款次序。109 点例证排除了重新选择森林后降至四的可能，仅在 $J$ 意义下。没有断言 109 最小 |
| [单染色等价](Rainbow/Model.lean#L99)、[双向分离](Rainbow/Petals.lean#L110)和 [12 点反例](Rainbow/Unification.lean#L99) | [严格列模板的自由配额实现](https://github.com/QingCaiA/rainbow-quota-obstructions/tree/4ba894334073863bfe1d67983500446f28618f86)、[早期 Split 障碍](https://github.com/QingCaiA/split-obstructions/tree/dba6fbaf930cb03f786b8169257bb1891f3916f7) | 先染再统计向量、用三角形固定根均有前例。现在刻画单次序模型，自选配额时同一有限色数可在所有更大阶上使用。挂三角形族表明单次序不能给任意有限的冲突标签上限。12 点例证显式通过旧端点模型和可变标记，却不满足新条件 |
| [固定集合](Rainbow/Deficit.lean#L377)和[密度边界归并](Rainbow/Unification.lean#L40) | [嵌套标记](https://github.com/QingCaiA/rainbow-cone-obstruction/tree/e19cdb01e460b471b49c12adf6e275c7af6a5a81)、[缺口与清除边](https://github.com/QingCaiA/rainbow-defect/tree/b2be428c3744b266f1b0236a9518311f728040b3)、[2-树全分类](https://github.com/QingCaiA/rainbow-two-tree-orders/tree/50e6d74f98c8a4d3db984a2d5ae6671891903315) | 前作允许标记随行增长，故不同子图可以选不同的链上切集。本文的同一个集合在所有不可剥空的诱导子图上有效，连低于平均度二的含环限制也节省两个单位。原来的饱和全邻点、无三角形删边、旧缺口预算无需本方法即可得到，旧起点常数更好。反向强迫与精确幂次不由此重证 |
| [多重底图的精确结构投影](Rainbow/Lift.lean#L143)、[三层支撑](Rainbow/Double.lean#L182) | [四重支持线性](https://github.com/QingCaiA/rainbow-quota-obstructions/tree/4ba894334073863bfe1d67983500446f28618f86)、[三重与普通五点团的改进上界](https://github.com/QingCaiA/rainbow-clique-subdivisions/tree/eb2b867ae4748f3f492f00cb0a43c9bb68e7aee9) | 原来同侧一对最多容纳三路。后者把三重非二部支撑的上界降到 $131(k^4/\ln k)^{1/3}$，未给线性。这里同侧只容一或二路。必要性同时计平行边，充分性把中点插在两原点之间或置于所有原点之前。等价的是通过联合检验。普通六点团、二重四点团、三重奇圈的线性结论及其一般色数版本不依赖高重数底图分类 |
| [二重配对及双向分类](Rainbow/Threshold.lean#L109)、[直边与共同邻点](Rainbow/RoutesTest.lean#L68) | [短路径容量](https://github.com/QingCaiA/rainbow-short-paths/tree/5c91f6319f5fa8799efec52144fe3c017304b102)、[矩形强迫](https://github.com/QingCaiA/rainbow-rectangle-forcing/tree/fb01d80b9f96a39d7b8598a333d893428f4b7fbe)、[多路径](https://github.com/QingCaiA/rainbow-theta-quotas/tree/a79b93ea0daff5dfdb3e7b793969c2c1be15ecea)、[共点书图](https://github.com/QingCaiA/rainbow-book-gluing/tree/25b90c5021e0eb97e23fdc9f39512eaf35f11d05) | 早期路径容量由全体端点合计，给出 $k^{4/3}$ 级别的上界。此处将直边和二步路在同侧较早端合计，导出具体的布尔约束、相对二重边传播及共点冲突。循环小部件单独有何阶并未由共点结论决定。二部的矩形强迫下界和有密度证据的精确阶已经公开，未列为新方法。新贡献集中在相反分支和更大范围内的等价性 |

## 3. 其他相关图族

以下结果用来检查范围和常见误读。2026-12-12 已有[四圈及含环伪森林](https://github.com/QingCaiA/rainbow-cycle-budgets/tree/f1f600d2068642ab07b578e3c26c176befe33749)、[早期风车](https://github.com/QingCaiA/rainbow-windmill-budgets/tree/45f0090aa2c9331c2f289942dd245c82855d8043)、[退化度二划分](https://github.com/QingCaiA/rainbow-degeneracy-two/tree/a07deded2c46a91e369bf4df8b7b286421236b9c)、[一般风车](https://github.com/QingCaiA/rainbow-friendship-order/tree/706e1e1bccb0d3ab5ae3b02979e114d9d438e67c)、[九点障碍](https://github.com/QingCaiA/split-obstructions/tree/dba6fbaf930cb03f786b8169257bb1891f3916f7)。2026-12-13 继续有以下工作。

* [书图](https://github.com/QingCaiA/rainbow-book-quotas/tree/63770dba3aa99f14d206d3d3ae99503dfb4b5ed1)、[三角形树](https://github.com/QingCaiA/rainbow-triangle-trees/tree/154a10f63f0315b2ee85d79184d6afc6b8335e7e)、[有序划分反例](https://github.com/QingCaiA/rainbow-quota-separations/tree/6eb414e5caa0d1c5fb2df77e5ce1b7cbe0cc10ae)及[共脊端点粘合](https://github.com/QingCaiA/rainbow-book-gluing/tree/25b90c5021e0eb97e23fdc9f39512eaf35f11d05)区分了多种配额强迫现象。相同粗划分不保证相同阶。本文给共点角色冲突的充分条件，未重证书族的阶，也没有得出任意粘合的最小律。
* [树锥](https://github.com/QingCaiA/rainbow-cone-trees/tree/5447fd8bfdf435a73db15936f04dc81cf409de5e)、[2-树分类](https://github.com/QingCaiA/rainbow-two-tree-orders/tree/50e6d74f98c8a4d3db984a2d5ae6671891903315)中，满边数无全邻点已知线性。有全邻点时底树的四点路径及其公共边能区分 $k^{5/4}$ 与 $k^{4/3}$ 等情形。本文解释必要条件，不将其当成全体稀疏图的双向判据。
* [二部图与多路径](https://github.com/QingCaiA/rainbow-biclique-quotas/tree/29be077db100d260a7fe0ee16b21e1c094341501)给出 $K_{2,3}$ 的三角形阶，$K_{2,t}$ 在 $t\ge4$ 时为 $k^{4/3}$ 阶。[有根路径转移](https://github.com/QingCaiA/rainbow-path-transfer/tree/34757c4be5f19607a01bd9df0a77bd94a26bc66a)有额外的根、距离与避让条件。这些结果限制了从纯重数推出精确阶的范围。
* [仙人掌](https://github.com/QingCaiA/rainbow-cactus-order/tree/6e25c994b5a5d3b9dc554a45c0556e3dd7b4a233)、[七点三角形链](https://github.com/QingCaiA/rainbow-cactus-chains/tree/c63e5d4c37aa4b33aa83ae88769b9818a56e77d0)、[环链及双花束](https://github.com/QingCaiA/rainbow-cycle-corridors/tree/ca5cbb778cd7c2cc741b6fe204103fc8d966ec11)明确显示不能预设只有三种增长阶。[多级配额覆盖](https://github.com/QingCaiA/quota-staircases/tree/6a5905791a0aa7bbe87cc65040032f61ff816db0)进一步处理一重细分星森林挂环和 $\Theta((k^4/\ln k)^{1/3})$，并研究允许重叠的单色覆盖尺寸。这里处理的同步次序没有给出那种尺寸数的渐近常数。
* [固定列层成本](https://github.com/QingCaiA/rainbow-quota-packing/tree/65ba1bdd7866e1f1e13b2dc4117be87e38bd6e1b)有严格的模板阶。目标只要能在某种自选配额下出现，就不能据此断言有一份向量会强迫所有实现出现它。本文未用模板的下界替代固定图下界。

## 4. 外部方法近邻

* [Hahn、Kratochvíl、Širáň、Sotteau，2002](https://www.sciencedirect.com/science/article/pii/S0012365X01004666)研究邻域内颜色互异的可注入着色。这里的冲突着色只给选定的列点集着色，见证来自指定行。冲突图的定义和退化序贪心是标准工具。本次的工作是由任意精确配额得到能同时控制所有二元行系统的见证上限。
* [Ehrenborg、van Willigenburg，2007-06-20](https://arxiv.org/abs/0706.2918)讨论 Ferrers 图。本文的跨部主色区域在列排序后具有嵌套邻域，可有空行列。阶梯形状本身已有大量研究。这里还要实现精确的颜色总数，并把区域次序用于两部内部的颜色。
* [Streinu、Theran，2007-03-31](https://arxiv.org/abs/0704.0002)讨论稀疏图、定向及边集分解。[Yang、Yuan，2006](https://www.sciencedirect.com/science/article/pii/S0012365X0600104X)讨论顶点分成独立集和诱导森林。本文的同侧二重边条件与后一结构相近。数边的稀疏性和任意两片森林分解不能直接代替本题要求的共同次序、两类付款及配额全称量词。布尔二元子句及沿奇数长度链传递异侧均为基本推理。
* [Jiang、Letzter、Methuku、Yepremyan，2021-08-19，2023-09-01 修订](https://arxiv.org/abs/2108.08814)研究正常边染色下团的彩虹细分。这里的宿主为完全图，但实现可以在单点大量重色，且边长与多重度固定。其强迫量词和假设不同。
* [Google DeepMind 的原文形式化项目](https://github.com/google-deepmind/formal-papers-2023/tree/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606)已经有[阈值定义](https://github.com/google-deepmind/formal-papers-2023/blob/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606/Papers/arxiv_2309_05606/Defs.lean#L317)和[退化度二一般定理](https://github.com/google-deepmind/formal-papers-2023/blob/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606/Papers/arxiv_2309_05606/DegeneracyTwo.lean#L1408)。本库以全称起点谓词、合格起点集的最小元以及显式有限标签集表达。没有导入该项目代码，也没有证明两个软件库的接口同构。

## 5. 检索路径、复查和局限

开始时先核对原文、已公开端点构造和缺口判据。得到五标签、三重、混合重数及固定标记命题后，按结论用中英文题名、作者、编号、拼写变体和等价形式复查。一般网页与论文全文检索的组合包括 rainbow H-free、colour distribution sequence、prescribed color class sizes、Gallai、rainbow subdivision、2-degenerate、linear threshold、common order、five labels、common neighbour、multiplicity、ordered split、injective colouring、strictly f-degenerate、near-bipartite、Ferrers graphs、彩虹禁图、逐色配额、退化度二与细分图。复查了原作者页面和最接近的同题 GitHub 公开提交。

[OpenAlex 记录](https://openalex.org/W4386655748)本次返回的被引数字段为零。其引文列表请求和 Semantic Scholar 论文接口均返回 429。Crossref 按完整题名检索的首四条未发现可核对的同题刊本。不能由此断定没有引用或未正式出版。

GitHub 官方代码搜索采用以下复查口径。限定 Lean 文件时，rainbowColorThreshold 命中 5 个文件，论文编号及短语 rainbow H-free 各命中 6 个，短语加 quota 命中 1 个，均在上述 DeepMind 项目。rainbow 与 triple_dichotomy、OrderedSplit 的组合未命中。限定 TeX 文件时将 rainbow H-free 分别与 subdivision、linear 联查，及限定 thy、v 扩展名检索该短语，均未命中。索引也未稳定返回已知的同题仓库，所以另按公开版本直查。上述计数记录检索观察，不计入数学证据。

**查新结论**　未检出直接涵盖共同次序配额引理、五标签及联合检验锐性、三重及配对二重双向分类、固定集合统一预算或两种分离的更早外部同题证明。未排除其他术语、未索引代码、未公开或付费文献及同期工作。未核定全球首创或首次形式化。数学主张的验收范围见[对应表](CLAIMS.md)。
