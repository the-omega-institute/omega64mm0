# Omega64mm0 原生证明内核

[K0 候选规格](spec/judgments.md)规定后继内核的判断规则、33 条操作和 §38.25 的两路证明。选定可信提交后，在仓库根目录用 `sha256sum -c spec/K0.sha256` 核对输入。下文的运行命令对应现有原型。

修改内核前请先读[冻结与授权规则](FREEZE.md)。原型尚未冻结。冻结后的旧版永久只读，未经明确授权不得改动内核。获授权的变更须另发新版，重新完成 [K5 验收](https://github.com/the-omega-institute/omega64mm0/issues/10)。

[English](README.md) · [操作码表](spec/catalog.json) · [MM0 定义](spec/genesis.mm0)

用 `target/release/omega64mm0-cli --selectors SOURCE.o64 TARGET.goal SPEC.mm0 PROOF.mmb`
验证[选择器子集](spec/judgments.md#mm0-selector-computations)。[八组真值表与 64 个转置投影](spec/selectors.mm0)
固定在 MM0 中。验证器从程序重建接线，读取标准精简 MMB，核对每个位置的定义展开。
标准 MM0 转换保留固定的全 ok 前提。Rust 还[从空环境独立归约](spec/judgments.md#ground-normalization)
所有结论位，要求每位都化为 ok。两项都通过才接受选择器证据。仍须独立检查原生闭合推导。
其中 step 和 hit 用 MM0 的和位、借位与进位表计算。Rust 另验六个通道的输入合法性和命中后的溢出。
目前 33 条操作都有具体输入的转换。另有 16 个固定四参数定义同时核对结果位和进借位。
Rust 按输入重建运算步骤，核对引用和原命题，分别报告转换数与程序行数。
[证明检查器](crates/omega64mm0-core/src/machine.rs)逐条读取 MMB 指令。
Verus 已检查单条声明从初始化到结束的全部指令，并将证明结果、声明匹配与独立归约绑定到同一组节点。
[文件检查器](crates/omega64mm0-core/src/file.rs)验证精简 MMB 的分区、顺序和声明关联。
[表达式检查器](crates/omega64mm0-core/src/text.rs)按声明顺序核对 MM0 正文与证明节点，要求每个名字、变量、括号和分隔符匹配。
核心固定两种类型、三个基础名称、board 的 64 个有序形参和全 ok 前提。定义名必须是一个标识符，不能占用类型、基础名称或形参名，row、link 和 calc 前缀留给定理。
命令行按名称的字节序提交项号。核心证明每个项号恰好出现一次且所有项名互异。声明和证明仍按原顺序核对。命令行重建完整规格，逐字节比对提交的 MM0。
核心另行逐字节核对 [selectors.mm0](spec/selectors.mm0) 的 25,993 字节，要求项号 128 恰好在此结束。三个基础项和 126 个固定定义都必须保留，包括程序没有引用的定义。

从项号 129 起，[核验器](crates/omega64mm0-core/src/board.rs) 根据已解析的程序图和目标核对声明顺序与结果定理的 64 个应用。它检查三个输入槽的引用。仅当 meet、and、or、xor 的两个输入都是字面量且结果没有被引用时，直接使用固定表。其余各行都要给出 64 个具名输出。最后一行必须恰好用完定义表。
核心按项号检查形参和类型，按原图核对输出定理编号、操作及实参。引用名必须指向对应前行，算术名的余数按加减重算。
[辅助证明检查器](crates/omega64mm0-core/src/witness.rs)核对引用顺序、逐行算术编号和每条辅助结论的实际 64 列。十种带算术步骤的运算均按原输入检查递推。mod 和 crt 取倒数第二步的余数，其余取末步。每个结果位都要核对实际引用和对应定义体。

命令行按参数顺序读完四份文件，检查源码和目标的 UTF-8 编码。若多份文件同时出错，读文件失败可能先于语法错误。[核心入口 verify_request](crates/omega64mm0-core/src/file.rs) 直接接收四份字节。[输入解析器](crates/omega64mm0-core/src/input.rs) 在核心内产生节点和目标，外部重建程序只能借用它们。核心先将候选 MM0 和提交的 MM0 逐字节比对，再用提交的 MM0 核对实际 MMB。成功时同一份证据同时约束四份输入，转换数等于程序行数加辅助定理数。

同一份源码和目标的解析结果唯一。在核验成功且源程序接线与相应路线一致的前提下，`section_38_25` 逐地址证明两条双向等价，推出两张完整单点表。二进制路线的禁邻条件包括高低块交界。去方向保留 21、42，反向只留 21。弱化例子多出 40，右移后仍为 1。

Verus 还证明了一个可独立表述的结果。按提交的 MM0 定义[逐层展开](crates/omega64mm0-core/src/conversion.rs)，每条结论的 64 位都归约到 `ok`，包括引用和算术辅助定理。展开规则不读取缓存的参数编号。这个结论限于选择器子集中的封闭位表达式。MM0 定理仍以全为 `ok` 的板为前提。

Verus 契约 [established](crates/omega64mm0-core/src/derivation.rs) 覆盖 33 项，保证每行操作号、输入绑定、参数约束和 K0 结果正确。六通道单独核对接线，从 MM0 定义体读取真值并逐位计算。文件选择、读取、UTF-8 检查、重建程序的完备性、一般 MM0 可靠性和完整资源界仍须核对。MM0 定理本身保留全 ok 前提。

## K1 原生推导

构建后用 `target/release/omega64mm0-cli --closed SOURCE.o64 TARGET.goal SPEC.mm0 PROOF.o64p` 核验。独立选定源码和目标。源码每行操作名加三个槽，可用十进制、0x 十六进制和 $ 加从零起算的十进制节点序号，# 后是注释。空行和纯注释不占节点序号。目标每行操作名、三个已解析实参和结果，数字为十进制，目标数字允许前导加号。两文件各限 512 KiB。证明按小端序读取。规范文件须逐字节符合创世定义和全部行的固定展开，容量上限为 1024 + 5200n 字节。

只核对同假设转换用 `target/release/omega64mm0-cli --conditional TARGET.goal SPEC.mm0`。通过时每行仍有一个开放假设。即使写出 0+0=1 并同步改掩码，条件转换也可能通过，闭合入口报 Rule(0)。两个模式的失败均以非零退出，资源超限另报 resource limit。

[check_closed](crates/omega64mm0-core/src/derivation.rs) 接收调用者独立指定的 Node 数组、Goal 数组和待查的 u64 证明。数组下标是零基行号。调用者固定 K0 版本、程序和目标，负责源码与节点的对应关系。证明自身没有选择规则、增加假设或提供外部目标的权限。

首两字为 CLOSED 和行数 n。每行六字依次为操作码、引用位图、x、y、z、变化掩码。位图低三位分别对应三个槽，置位表示严格更早的行号，否则为字面量。未用槽必须为字面零。每行先比较原接线，再从已核对的目标前缀取值并逐槽比对。独立规则检查目标值，最后验算已解析的 x 与变化掩码异或恰为该值。

按 K0 逐项核对 33 条规则，未知操作拒绝。1 ≤ n ≤ 4096，位板检查至多 64 个点，通道检查六次，欧氏时钟每步严格减小除数，连续两步至少减半。核心不分配堆内存。超过上限返回 Limit。空证明、错误头、截断或尾随字返回 Shape。其余错误给出首个失败行号与 Graph、Premise、Rule 或 Conclusion。参见[接线反例和两路推导](crates/omega64mm0-core/tests/cases.rs)。

## K2 生产证明

[生产根](crates/omega64mm0-core/src/lib.rs)通过 [derivation](crates/omega64mm0-core/src/derivation.rs) 暴露 check_closed。用仓库登记的 `mise exec -- chrono-harness check` 检查候选。核对报告中实际验证根、源提交、Verus 版本、--no-cheating 与 --no-external-by-default。规则来源为 [K0](spec/judgments.md)。[闭合路径测试](crates/omega64mm0-core/tests/cases.rs) 中 literal 构造独立目标，每条规则至少核对一次正确值及 64 次同步翻错答案和变化掩码。

```text
program + goals + proof -> check_closed (长度、头和界限)
  前缀 i -> resolves -> inputs (三个槽均来自字面量或 j<i)
         -> rule -> arity + meaning (下表)
         -> x XOR mask 等于目标 -> 归纳到 i+1
  恰好走完全部行 -> 对每个位置同时成立
  任一步失败 -> Err，调用仅借用不可变切片，没有可写的跨调用前提
```

表中每行的调用者均为 check_closed → rule，最终关系为 meaning。直接运算在 rule 内完成。对每个接受结果证明必要条件，拒绝路径核对容量、错误位置和相应测试。这里未主张所有数学真命题都有可接受的证书。

| 编号与操作 | 生产函数 | 验证关系和边界 |
|---|---|---|
| 1 pinch | points | board 在每格保留原有对角 |
| 2 coherence | points | board 在每格保留原有非对角 |
| 3 transpose | points | at 和 transpose_cell 对任意位板交换行列 |
| 4 count | occurrences | digits 统计 64 位的一 |
| 5 zoom | rule | zoom_view 翻头，低六位插入，九槽上移 |
| 6 eyes | occurrences | digits 在低 30 个四进制位计零 |
| 7 step | step | lanes 对六个输入逐个验域，任一缺项保持原字，命中逐槽重建 |
| 8 hit | step | 全局命中才检查六个和的上界，溢出不能作为失配 |
| 9 dot | component | hamilton 共轭积的标量，arity 固定 k=0 |
| 10 spin | component | 左共轭改变向量的符号，检查四个分量索引 |
| 11 quot | divide | quotient_pair 给出正余商 |
| 12 rem | divide | 同一重建关系，1 ≤ r ≤ y |
| 13 crt | rule | 输出小于 60，分别满足模 3、4、5 的三个余数 |
| 14 tick | ticks | divisions 按除数递降，计入余数首次为零的步 |
| 15 plane | points | board 对全部六位地址判断掩码相等，拒绝域外目标 |
| 16 cell | rule | field_views 给出 B(r,c)=8(r XOR c)+r |
| 17 shell | occurrences | field_views 统计商块三位的重量 |
| 18 conj | rule | inverse_cell 和 field_views 对应 B(c,r) |
| 19 no11 | points | at 逐一排除五个相邻双一窗口 |
| 20 shadow | shadow | projected 对十槽清低三位，字头为零 |
| 21 meet | rule | 两活集逐位取交 |
| 22 plus | rule | 精确和模 2^64 |
| 23 times | wide | 128 位无溢出乘积模 2^64 |
| 24 minus | rule | 逆加法还原模差 |
| 25 and | rule | 逐位与 |
| 26 or | rule | 逐位或 |
| 27 xor | rule | 由异或逆律得逐位异或 |
| 28 shl | rule | 移位量小于 64，结果限于一个字 |
| 29 shr | rule | 移位量小于 64，无符号右移 |
| 30 div | divide | quotient_pair 重建普通商 |
| 31 mod | divide | 普通余数 0 ≤ r < y |
| 32 neg | rule | 模加法逆元 |
| 33 mulq | component | Hamilton 基元表的四项和，保留乘法顺序 |

coordinates 和 inverse_cell 给出双向置换。8r+c 的主对角换址后恰为 0xff。转置证明无需 π³=1。radix_four 证明两张交织平面的交等价于三位均为 2。binary_blocks 对 no11 的输出证明互补约束先留 21 和 42，方向分别选出一个。两者只在证明期使用。collision 核对输入 0 和 2^54 追加 21 后相同，原眼数为 30 和 29。sign_extend 对照低 16 位和有符号解释，exact_square 区分自点积 2^32、精确平方 2^64 和模字零。

可信边界含外部版本选择、K0 文字到数学关系的人工对应、Verus 和 SMT 的语义与实现、Rust 工具链和硬件。运行时规则无递归，循环有下降量，栈只保存定长局部值。实际栈容量、操作系统、内存分配、文件读取、文本解析、字节解码、MM0 规范化和标准 MMB 复核均在上述切片级证明之外。命令行的旧原型分支、生成 Rust 和实际机器码分别验收。

### 两路唯一性的程序证明

[程序证明](crates/omega64mm0-core/src/derivation.rs) 使用调用方给定的指令图与 boards 契约。check_closed 和 file::verify 成功均给出该契约，原生入口另保留全部 33 条的 established。行号从零开始。位置可以整体平移，引用须随之平移。图只规定操作、实参和边，不给定中间答案。

| 科研程序行号 | 定理 | 推出完整位板 |
|---|---|---|
| 49 至 59 | interleaved_mask | 六张平面逐步交成偶位 0、奇位 1，三个四进制位都为 2，恰为 1 左移 42 位 |
| 60 至 72 | complement_mask | 三对互补的并集再相交等价于高低三位块之和为 7，加上 no11 后保留 21 和 42 |
| 73、74 或补验 79、80 | directed_mask | 取第 72 行与方向平面相交，高块大时只留 42，反向只留 21 |
| 40 至 46 | shifted_counterexample | 将第 41 行的掩码与目标从 42 一起改为 40，移位前多出 40，右移 42 位后仍为 1 |

matching_suffix 从最高位向最低位证明逐点一致推出整字相等。上述证明只在 Verus 验证时使用。输入证明另见 input.rs。固定样例与全域前提的对应、MM0 文本接线及 MMB 可靠性仍须分别核对。

### MM0 生产路径

每个表项都走 [Target::new](crates/omega64mm0-cli/src/selector.rs)。binds 核对实参与前行目标，最后用同一个全 ok 位板前提分别核对输出、引用及中间步骤。原生 check_closed 的证明范围见上表。

| 操作编号 | 固定 MM0 和接线 | 生产证明范围 |
|---|---|---|
| 1、2、3、5、16、18、20 | 转置逐列核对固定投影名、定义所选变量和 64 个顺序输入，其他操作逐位检查接线、选表或补零 | 由 64 位推导对角与非对角、转置、变焦、坐标、共轭、投影的 K0 关系，含输入域、头部翻转和 54 个保留位 |
| 4、6、17 | tally 从输入位、union 与成对零位构造计数 | zero_pairs 核对 30 组零检测，tree 绑定计数定义的两臂，counter_digit 按剩余长度归纳证明所选分支，occurrences 核对整字结果 |
| 7、8 | 每个引用先用 link 核对前行的全部 64 位，lanes 对绑定实参用 sum、carry、borrow 和 union 组合六通道 | channel_gates 和 channel_route 核对接线，read_tables 绑定 30 个定义，ripple 逐位查表，table_lanes 验输入域、缺项、命中溢出和整字结果 |
| 9 至 14、23、30、31、33 | Trace 选取移位乘积、试减恢复、CRT、时钟或有符号步骤，arithmetic 用 add 和 sub 四选一定义 | file::verify 的 judgments 契约从选中步骤推出 K0 的 meaning，覆盖四分量符号与范围、两种商余、三项同余、欧几里得轮数和模乘 |
| 15、19、21、25 至 29 | [位板检查器](crates/omega64mm0-core/src/board.rs) 从实际应用核对筛选链、逐位选表、移位和补零，动态距离附 link | 64 列均核对原位接线、实参和结果，组合推出 K0 整字结论。固定表体与名称编号的对应另有测试 |
| 22、24、32 | 核对每列的 inv、par、carry 和输出，取负使用零减输入 | 证明逐位选择与 word 的标志一致，减法将借位取反作为进位，从整字关系推出模加、模减和取负 |

[整字契约](crates/omega64mm0-core/src/conversion.rs) 把两输入与结果按位异或，得到每列的输入进借位。最低位为零，后续各位等于前一列输出的标志。最高位的输出标志给出相差的 2^64 倍数。任意合法列选择结果位乘二加输出标志的位置，超出 63 返回空。该证明覆盖生产 Trace::push 和 Target::arithmetic 调用的计算，格式化和内存分配仍在边界外。

[二进制读取](crates/omega64mm0-core/src/reader.rs)用于声明、证明和统一指令。Verus 核对小端数字、最短编码、声明边界与剩余字节。读取失败时游标保持在本次读取起点。

[参数与前缀统一](crates/omega64mm0-core/src/unify.rs)先从栈尾按序核对完整参数，再由核心写入节点。声明核对与定义展开复用同一块工作区，每次只开放本次实参。引用必须指向同一分配编号。前提最多转入一次，未处理的前提和节点都必须在结束前清空。Verus 证明成功返回的前缀满足这些约束。

[MMB 读取器](crates/omega64mm0-cli/src/mmb.rs) 提供存储和重建的 MM0 文本。核心从空定义表开始，每条声明只能使用已检查的定义和投影。[证明核心](crates/omega64mm0-core/src/machine.rs) 的 execute 验证从首条指令到 End 的完整状态变化。bind 对同一结论和可选前提核对声明前缀。对同一批应用节点，declare 逐一定义检查参数编号，substitution 证明任意布尔实参代入后结果等于所选参数。close_board 在空环境中检查全部 64 个结论位。即使把前提和结论同时改为全 bad，自反转换仍成立，独立归约在第 0 位拒绝。归约与原检查共用预算。文件末尾要求两个目录及其正文恰好读完，证明区只剩五个零字节。核心核对固定前缀后逐项匹配定义名、正文、定理前提和结论。输出定理名逐行匹配传入的源节点。每个引用位必须指向对应前行的同一位。每个算术列按输入位和传入标志检查项号，按结果位与传出标志核对四个实参，包含最高位。原生闭合证明及标准 C 复验继续独立保留。

对每一条输出、前行引用和算术定理，[前提证明](crates/omega64mm0-core/src/text.rs) 沿实际 MMB 表达式编号和逐个匹配的文本，推出位板的 64 个参数都是原始常量 ok。即使 low ok bad 能归约到 ok，也不能替换前提中的常量。[文件证明](crates/omega64mm0-core/src/file.rs) 在同一组应用节点上核对接线，证明结论的每一位按已检查的定义展开后等于前提的对应位。MM0 命题仍有一个显式前提。

## K3 原生变异

[固定语料生成器](crates/omega64mm0-core/tests/cases.rs) 随登记的 omega-certificate 测试运行。unique_native_mutations 依次取 s=0..63。四步对照为 plus(s,0)、plus(64,0)、plus(0,s)、plus($0,$1)，第三槽均为字面零。先核对该对照。每个完整变体按小端字节与自身对照比较。测试对全部错误证书逐字去重，同时断言拒绝层和行号。若放过任何一个错误或提前在无关层拒绝，测试失败。

| 每个 s 的变更，b=0..63 | 总数 | 首差字节，零基 | 拒绝原因 |
|---|---:|---|---|
| 第一行证书原参的第 b 位 | 4096 | 32+⌊b/8⌋ | Graph(0) |
| 末行图及证书同步改接第 3+b 行 | 4096 | 176 | Premise(3) |
| 末行输出及掩码同翻第 b 位 | 4096 | 200+⌊b/8⌋ | Rule(3) |
| 只改末行掩码，翻 b 与 (b+1) mod 64 | 4096 | 200+⌊b/8⌋，b=63 时 200 | Conclusion(3) |
| 末行 $0 接成同值 $2 | 64 | 176 | Graph(3) |
| 将加法换成减法并按差重新出证 | 64 | 160 | Graph(3) |

共 16,512 份互异的完整原生变体。末两类均先用替换后的目标成功验过，只有错配计入拒绝。首差字节是证书相对对照的差异位置，检查器报告的是首个失败步骤。上述数量不含下列各项。

- exact_prefix_and_capacity_boundaries 核对四步对照的 26 个严格字前缀，首个缺失字节为 8 倍前缀字数。合法的 4096 步递推再增加一条完整递推为 Limit，头部计数首差字节为 8。原型合法转换直接送入闭合格式只计 Shape。
- coherent_weaker_set_is_not_the_same_theorem 用 plane(61,40) 与 no11 交出 {40,42}。它和单点表右移 42 后均为 1。错配原图报 Graph(0)，原始目标配弱化图报 Premise(0)，保留弱化图但强称单点并重写掩码报 Rule(2)，后者首差字节为 157。
- 原生语料不涉及外部命令。共同 MM0 命题的 Rust 与 C 对照和 MMB 专属变异须各自取证。超时、崩溃或工具缺失不能算作规则拒绝。

## 原型重放

运行 `sh verify.sh` 构建并测试。核验一次观测用
`target/release/omega64mm0-cli expected.goal program.mm0 program.o64p`。
[omega64lang](https://github.com/the-omega-institute/omega64lang) 生成程序和证书，[omega64mmX](https://github.com/the-omega-institute/omega64mmX) 提供独立目标并重放。用户应独立选择认可的目标。

原生证书按小端 u64 排列。首字为 `0x0134364f304d4d4f`，次字为 1 到 4096 的行数。每行五字为操作码、x、y、z 和变化掩码 m。目标文件每行写助记符、三个十进制无符号输入和预期值，空闲参数填零。任何一字不符、指令非法、结果错误、截短或多余数据均拒绝。

| 节 | 指令与边界 |
| --- | --- |
| 38.20 | pinch、coherence、transpose、count 处理位板。zoom 追加六位叶，eyes 计数。step 和 hit 对应状态、分子、分母，超出九位拒绝。dot、spin 和 mulq 计算点积、共轭积、普通积，积的分量号为 0 到 3，保留 i64 补码 |
| 38.21 | quot、rem 对正数作正余除法。64 除以 8 得 7 余 8 |
| 38.22 | crt 重构模 3、4、5 的三个余数。tick 计欧氏除法步数，div、mod 使用普通除法 |
| 38.23 | plane 枚举六位中满足 i & x = y 的所有位，meet 求集合交。顺序效应用 mulq |
| 38.24 | cell 从行列映射到 [行异或列，行]，shell 计算上三位权重，conj 对合，shadow 保留十代的上三位 |
| 38.25 | no11 枚举无相邻 11 的六位状态，结合 plane 独立求交 |
| 通用 | plus、times、minus、neg 按模 2^64 运算。and、or、xor、shl、shr 按字操作，移位量小于 64 |

四个 MM0 定义按输入位和变化位展开。每条定理用一个显式假设，把预期值转换为逐位表达式。原生检查同时要求 x XOR m、指令复算值和预期值相等，并逐字节匹配规范 MM0。只接受这个有限子集。内核从头编写，无运行时依赖。标准 MM0 工具在科研重放中另行检查同一规格。

Verus 检查原生安全、部分运算契约及通过时的逐行绑定。旧版 MM0 排版与文件读写在证明之外。MM0 转换只覆盖具体位变化，无法单独证明指令的数学语义。书中物理解释与开放问题不在证明范围内。

[模板命令](.chrono-harness/USAGE.md)沿用 omegamm0 的 35e5fed。启动器按固定提交和摘要取回工具。
