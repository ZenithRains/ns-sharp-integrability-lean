# 公开 v1 证明依赖图

本图描述论文的数学依赖。箭头指向使用该输入的步骤。Lean 中的完成情况以公理输出为准。没有记录证明的节点一律待证。定义、外部背景定理和待证命题分开列出。仅供比较的其他论文不作为本论文已证结论。

```mermaid
flowchart TD
  D[环面和分布解] --> B[误差对偶和归一化]
  B --> K[引理 2.2]
  H[引理 2.3] --> P[引理 2.4 和单涡冲量]
  K --> O[引理 2.5 和备选项]
  P --> O
  K --> T[引理 3.1]
  R[引理 3.2] --> S[引理 3.3]
  T --> S
  S --> C[命题 3.4]
  O --> A[第一套数据与时间修正]
  C --> A
  A --> F[引理 4.1 和相互作用]
  F --> I[命题 2.1]
  I --> L[极限和正则性]
  F --> Q[逐时峰值与尾项]
  Q --> M[定理 1.1]
  L --> M
  I --> V[重核参数的命题 4.2]
  Q --> V
  B --> U[引理 5.1]
  U --> Z[引理 5.2]
  Z --> G[旋转和重新中心化]
  O --> G
  G --> W[局域修正和换序误差]
  C --> W
  W --> J[第二套迭代与支撑]
  J --> N[定理 1.2]
  N --> CN[中文任意半径推论]
  D --> E[零模与负阶能量]
  D --> Y[弱三乘积估计]
  E --> X[命题 1.3]
  Y --> X
```

## 逐项清单

表中为英文和中文 TeX 行号。英文范围覆盖第 85 至 3336 行。中文范围用于查找相应推导，参数和证明顺序可能不同。每个编号公式和编号结果的精确英文位置见 [源码索引](INDEX.md)。前置列列出直接数学输入，空白用 0 表示。通用引理的使用与具体参数的实例化分开。不同构造共用的分析推导按引理复用，不假定先有另一套构造的最终解。

|节点|英文|中文|数学内容|前置|
|---|---|---|---|---|
|D|85:113|113:135|方程、测试、能量、局部 L²、压力与均值约定|0|
|REST|98:113|126:155|零场，常场能量，速度零集和时间支撑，零迹能量不等式的推论|D|
|MAIN|114:132|136:149|定理 1.1，同一解逐时满足 (1.3) 至 (1.6)|LIMIT PEAK REST|
|BUMP|133:145|150:153|显式光滑能量，T/2 的值，非唯一性，违反零迹能量不等式|MAIN REST|
|ORBIT|146:147|153:155|平移不变性，L² 连续轨道，连通性与不可数个解|MAIN|
|ROOT|148:149|155:156|非负紧支撑光滑函数的平方根 Lipschitz，闭区间反例|0|
|LOCAL|150:161|157:169|定理 1.2，有小量条件，逐时空间分布涡量支撑|LOCALEND REST|
|ANY|150:163|157:172|缩小系数推出中文定理，由光滑紧支撑推出 Lipschitz|LOCAL|
|INTERVAL|162:163|171:175|闭区间两端线性延拓，零初值与两端静止，球外调和|LOCAL REST|
|UNIQUE|164:175|176:200|命题 1.3，区间包含端点|CONTINUE|
|END|176:182|201:211|强 L³ 与临界 W 的端点推论，(1.8) 与 (1.9)|UNIQUE REG|
|SCALE|183:199|211:276|欧氏缩放，混合范数，弱三与 L² 插值，逐时弱三界|D|
|SMOOTH|200:214|211:276|正时间光滑时能量等式与强零迹排除非平凡解|REST|
|CL|215:232|211:276|所述猜想的周期零迹应用，固定区间解|BUMP|
|TUBE|233:249|211:296|横截面径向积分和归一化代价|0|
|IDEA|250:300|277:411|长轨道比较中的指数算术，短轨道分部积分与总变差，尺度说明|PULSE GAINS|
|MEASURE|301:308|412:449|时变有限测度的弱可测性与时间积分，放大环面不归一化|D|
|DUAL|309:349|412:500|两种误差、零模投影、Hahn Banach 延拓及向量测度表示，中文命题 2.1|MEASURE|
|PARAM|350:376|501:537|初始量、递推、频率比与对数阶，统一常数|0|
|IND|377:455|508:647|归纳输入，时间导数公共满测集，单位转换，保留旧窗|PARAM DUAL|
|STEP|456:502|648:762|公开命题 2.1，对应中文命题 2.2，含全部输出及常数一致性|ASSEMBLE GAP|
|KERNEL|503:579|763:1159|引理 2.2，频带分解、势、热核、高低频及对偶估计|DUAL|
|HILL|580:682|1160:1349|引理 2.3，球内外剖面、界面迹、行波恒等式、冲量、能量和张量积分|0|
|PERIOD|683:778|1350:1688|引理 2.4，磨光、周期化、Green 核比较、尾部和误差张量|HILL|
|PULSE|779:816|1689:1788|真实和理想轨道，单涡方程、端点消失、冲量散度公式|PERIOD|
|STRESS|817:843|1789:1830|时间格、平均力、逐带对称应力及两种代表元|IND KERNEL|
|POS|844:939|1831:1933|引理 2.5，九方向、正包络、短轨道平均逆算子及尾估计|KERNEL|
|PRIMARY|940:987|1831:1933|主涡参数、概率质量和期望冲量，活动窗的能量门槛|STRESS POS PULSE|
|FILL|988:1060|1934:2090|旧场及缺口导数、平方根、补能分配、名义能量及条件期望|PRIMARY ROOT|
|OPTIONS|1061:1112|2091:2156|全窗源项及中心化，有限矩匹配，离散化后保留全部要求|FILL MEASURE|
|GRID|1113:1120|2157:2185|有效格子和支撑假设，原目标与局域目标接口|IND|
|DRIFT|1121:1179|2186:2755|漂移分带、短波余项、形变主控和阻尼输运算子|KERNEL IND|
|DAMP|1180:1218|2756:3129|引理 3.1，特征线、保体积、加权导数和两个端点|DRIFT|
|PAIR|1219:1240|3130:3307|阻尼项配对及长波统一性|DRIFT|
|ROUND|1241:1265|3308:3652|引理 3.2，有限组舍入的精确 2Λ 界，含 Λ 为零|0|
|CHOOSE|1266:1393|3653:3971|引理 3.3，列界、网格、连续指标区间、两个演化时间、后选权重|ROUND DAMP KERNEL|
|JUMP|1394:1448|3972:4061|短原函数、热输运长项、中点跳量消去|GRID KERNEL|
|TWOTIME|1449:1509|4062:4105|双时间求和，L¹ 绝对值和、上确界和及旋度|CHOOSE JUMP|
|COMM|1510:1596|4106:4212|热扩散和输运的交换子，时间截断导数|TWOTIME PAIR|
|POT|1597:1645|4213:4261|势的时间分布导数，短项、误差求和|COMM JUMP|
|CURL|1646:1706|4262:4320|取旋度、线性和二次交叉项、细波长乘积|POT PAIR|
|CORRECTION|1707:1751|4321:4384|命题 3.4，时间修正的方程、导数、两个对偶误差|CURL TWOTIME|
|FIRST|1710:1754|4321:4394|为第一套构造实例化时间修正并取时间截断|CORRECTION OPTIONS|
|PATH|1752:1816|4385:4470|旧涡半径速度，宽漂移与实际中心偏移|IND PULSE|
|PLACE|1817:1836|4471:4492|引理 4.1，时窗相交的排除体积与同时分离|PATH|
|CROSS|1837:1930|4493:4583|脉冲范数、宽漂移抵消、旧小涡和新涡交叉、能量内积|PLACE PERIOD|
|ASSEMBLE|1931:2059|4629:4737|方程汇总、调制点力之差、黏性及新误差预算|FIRST CROSS PULSE|
|GAP|2060:2106|4584:4628|能量误差、过渡区间、零集时间余量及下一步缺口|CROSS FIRST FILL|
|BUDGET|2107:2131|704:762|物理单位转换、起始零场、同一个 N 的归纳预算|STEP PARAM|
|GAINS|2132:2157|4740:4774|速度和梯度插值、四次对数增长、任意固定次临界指数可和|BUDGET|
|LIMIT|2158:2181|4774:4794|同一极限，弱导数、可测性、时空局部 L²、非线性极限、能量与支撑|GAINS DUAL REST|
|PRESSURE|2175:2180|4791:4794|零均值压力的恢复及带压力方程|LIMIT|
|CORE|2182:2197|4795:4818|固定正能量时刻，充分晚步的补能振幅、核内下界、其他涡及旧场抵消控制|FILL PERIOD PLACE FIRST BUDGET|
|REMAINDER|2198:2204|4819:4822|L² 尾和，峰值平方乘球体积的量纲|GAINS|
|SURVIVE|2205:2216|4822:4830|坏集 Chebyshev 界，严格超水平集至少保留半球测度|D|
|PEAK|2217:2222|4830:4836|公开 (4.26) 与 (4.27)，固定时刻后移及下界发散|CORE REMAINDER SURVIVE|
|FOURIER|2223:2238|4837:4848|空间均值守恒，弱三嵌入 L² 和 L^(12/5)，模态方程与截断测试|D|
|NEG|2239:2249|4838:4853|紧像上一致收敛、Sobolev、逆拉普拉斯及 (4.28)|FOURIER|
|PRODUCT|2250:2279|4854:4873|分布函数积分、二进截断、梯度区间与高度平方求和，(4.29)|D|
|ABSORB|2278:2287|4873:4882|链式法则与 Parseval，非线性估计及小区间吸收|PRODUCT NEG|
|CONTINUE|2286:2287|188:200|强连续与最大静止区间，含 T|ABSORB|
|REG|2288:2317|4883:4909|频带卷积，Hˢ 求和，时间两区间求和，指数严格端点|KERNEL D|
|SLOW|2318:2390|4910:4977|改用慢参数，逐项重核常数、K 选择及对数等价|ASSEMBLE GAP|
|TAIL|2391:2414|4978:5004|命题 4.2，最小步选取、一致上界和依时刻序列下界|SLOW SURVIVE|
|INPUT|2415:2482|5005:5075|旋转群、紧输入与半径余量，能量 Lipschitz 在正能区的应用和原始残差|IND|
|CUTOFF|2483:2541|5076:5131|在无散测试上截断，等变平均、局部恒等与误差范数|INPUT DUAL|
|SEGMENT|2542:2600|5132:5180|引理 5.1，线段核、散度、支撑与 L¹ 和 L∞ 估计|INPUT|
|COST|2601:2640|5181:5208|尺度导数、空间交换子和拉普拉斯换序|SEGMENT CUTOFF|
|COMPACT|2641:2755|5209:5291|引理 5.2，紧支撑等变对称应力，二次散度修正和再投影|SEGMENT CUTOFF STRESS|
|TRUNC|2756:2843|5292:5357|再分带、截去远处起点，缺失平均应力的两种误差|COMPACT POS|
|GROUP|2844:2891|5358:5418|整组旋转，补能，重新中心化和离散选项的投影矩|TRUNC PRIMARY PULSE|
|ROTATE|2892:2918|5419:5445|无时间截断的修正，旋转轴内外的分离、位移与支撑|GROUP CORRECTION PLACE|
|LCOST|2919:3021|5446:5530|随时间的空间截断、非局部投影代价与逐带求和|ROTATE COST|
|LINEAR|3022:3065|5531:5556|时间微分和扩散误差，正半径正则化及过渡区|LCOST COST|
|OUTER|3066:3106|5557:5592|旧场的紧拉普拉斯、矩抵消、球内外与调和估计|INPUT|
|INNER|3107:3141|5593:5616|局域与未局域修正的内球投影差|LCOST SEGMENT|
|ADVECT|3142:3222|5617:5683|输运换序、两种波长范围、逐时能量配对|OUTER INNER|
|LSTEP|3223:3313|5684:5782|新局域残差，滤波顺序，等变源项，过渡区与新能量缺口|ADVECT LINEAR CROSS GROUP|
|LOCALEND|3314:3336|5783:5827|保留紧输入及时间正则性，局域迭代重用极限和峰值估计，逐时涡量及平移|LSTEP ROTATE SURVIVE REST|

## 已验证的替代路线

原图保留 v1 的章节顺序。实际的 Lean 证明用 `IterateStep`、`IterateConstruction` 和 `Existence` 组成一套局域迭代。LOCAL 直接推出 MAIN。SLOW 在同一个局域迭代中改用慢频率并重做单格概率、预算和可和性，由 `Quantitative` 推出 TAIL。两条路径均绕开 STEP 的一般输入。STEP 已在 `DampedSingleIteration` 中独立完成，局域迭代和它共用脉冲、阻尼修正及物理恢复。`PlainDriftPrice` 中的 `lemma41` 对任意旧历史给出闭窗位移和分离。REG 由 `RegularityHs` 和 `RegularityHolder` 从最终解的性质得到，PRESSURE 由 `PressureEquation` 与 `PressureDistribution` 从无散测试恢复。

引言的 SCALE 用 `EuclideanScale`、`EuclideanEquation`、`WeakInterpolation` 和 `WeakTime`，SMOOTH 由 `SmoothEnergyBalance`、`SmoothEnergyTrace` 直接从分布方程给出。CL 的一对连续路径及能量不等式失效见 `PeriodicApplication`。IDEA 的冲量和尺度分别见 `PulseImpulse`、`ImpulseBudget` 和 `TravelScale`。

KERNEL 在 `HeatTensor` 允许任意有限变差的向量测度或张量测度，另见 `ResidualBands`、`ResidualCutoff` 和 `HighStress`。DUAL 的两种表述见 `ProjectedMeasure`。SEGMENT 和 COMPACT 的补充核验见 `SegmentAdjLog` 和 `ActualLayerStress`。

POS 的一般 L¹ 输入见 [PositiveGeneral](Hexagon/PositiveGeneral.lean)，逐点式取频带连续代表，给定输入保留几乎处处式。CORRECTION 见 [GlobalCorrection](Hexagon/GlobalCorrection.lean)。先由同一组离散选择得到全部有限环境窗上的结果，再用 [CorrectionPatching](Hexagon/CorrectionPatching.lean) 的窗口一致性拼接，故全过去和各组截断共享选择。实际步骤验证漂移和源项条件，独立命题将这些作为输入。

IDEA 的实际向量测度见 [PathIdentity](Hexagon/PathIdentity.lean) 和 [HillPathTest](Hexagon/HillPathTest.lean)，主脉冲与填充脉冲的单项预算见 PathPrimary 和 PathCell。REG 另有同一组梯度代表 CommonGradient。PRESSURE 另见逐时分布 PressureAt 和 PressurePath。引言的平移轨道由 TranslationOrbit 处理。整个区间的强连续嵌入见 SobolevContinuity，弱三拟范数对照见 WeakSize。

SCALE 的欧氏弱三缩放不变性与有限区间无穷端点控制另见 [EuclideanWeak](Hexagon/EuclideanWeak.lean)。FOURIER 与 NEG 由 [NegativeOperator](Hexagon/NegativeOperator.lean)、[IntervalEvolution](Hexagon/IntervalEvolution.lean) 和 [NegativeBalance](Hexagon/NegativeBalance.lean) 完成，PRODUCT 由 [WeakProduct](Hexagon/WeakProduct.lean) 的光滑二进跃迁层和低通逼近给出，ABSORB、CONTINUE、UNIQUE 与 END 的端点零迹唯一性推论汇集于 [EndpointUniqueness](Hexagon/EndpointUniqueness.lean)。

## 实例化时必须重查的边

1. STEP 的上界不能推出 CORE。保留补能涡的振幅、位置和旧场估计。先固定正能量时刻，再选起始步。
2. LOCALEND 使用与 GAINS、LIMIT、CORE、REMAINDER 相同的分析推导，输入改由 LSTEP 和旋转组提供。不可引入 ROOT 对全局平方根的要求。GROUP 在有效窗内单独核对补能导数与名义能量。
3. SLOW 需重跑 BUDGET、GAINS、LIMIT 和峰值推导。原参数的结论无法直接给出任意慢尺度。TAIL 的上界统一于时间，下界的序列在固定正能量时刻选取。
4. REG 作为适用于任一满足相应空间条件的紧时间支撑解的推论，再分别用于 MAIN 和 LOCAL。PRESSURE 另外证明，避免对 UNIQUE 引入独立压力正则性。
5. UNIQUE 不调用存在性构造。若采取更短的零迹唯一性证明，标明被替代的步骤。PRODUCT 等具有独立内容的估计单列。
