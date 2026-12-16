# Omega64mm0 原生证明内核

[K0 候选规格](spec/judgments.md)规定后继内核的判断规则、33 条操作和 §38.25 的两路证明。选定可信提交后，在仓库根目录用 `sha256sum -c spec/K0.sha256` 核对输入。下文的运行命令对应现有原型。

修改内核前请先读[冻结与授权规则](FREEZE.md)。原型尚未冻结。冻结后的旧版永久只读，未经明确授权不得改动内核。获授权的变更须另发新版，重新完成 [K5 验收](https://github.com/the-omega-institute/omega64mm0/issues/10)。

[English](README.md) · [操作码表](spec/catalog.json) · [MM0 定义](spec/genesis.mm0)

## K1 原生推导

构建后用 `target/release/omega64mm0-cli --closed SOURCE.o64 TARGET.goal SPEC.mm0 PROOF.o64p` 核验。独立选定源码和目标。源码每行操作名加三个槽，可用十进制、0x 十六进制和 $ 加十进制行号，# 后是注释。目标每行操作名、三个已解析实参和结果，数字为十进制。两文件各限 512 KiB。证明按小端序读取。规范文件须逐字节符合创世定义和全部行的固定展开，容量上限为 1024 + 5200n 字节。

只核对同假设转换用 `target/release/omega64mm0-cli --conditional TARGET.goal SPEC.mm0`。通过时每行仍有一个开放假设。即使写出 0+0=1 并同步改掩码，条件转换也可能通过，闭合入口报 Rule(0)。两个模式的失败均以非零退出，资源超限另报 resource limit。

[check_closed](crates/omega64mm0-core/src/derivation.rs) 接收调用者独立指定的 Node 数组、Goal 数组和待查的 u64 证明。数组下标是零基行号。调用者固定 K0 版本、程序和目标，负责源码与节点的对应关系。证明自身没有选择规则、增加假设或提供外部目标的权限。

首两字为 CLOSED 和行数 n。每行六字依次为操作码、引用位图、x、y、z、变化掩码。位图低三位分别对应三个槽，置位表示严格更早的行号，否则为字面量。未用槽必须为字面零。每行先比较原接线，再从已核对的目标前缀取值并逐槽比对。独立规则检查目标值，最后验算已解析的 x 与变化掩码异或恰为该值。

按 K0 逐项核对 33 条规则，未知操作拒绝。1 ≤ n ≤ 4096，位板检查至多 64 个点，通道检查六次，欧氏时钟每步严格减小除数，连续两步至少减半。核心不分配堆内存。超过上限返回 Limit。空证明、错误头、截断或尾随字返回 Shape。其余错误给出首个失败行号与 Graph、Premise、Rule 或 Conclusion。参见[接线反例和两路推导](crates/omega64mm0-core/tests/cases.rs)。

Verus 当前核对访问界限、接线与输出掩码的逐行绑定、引用解析、乘积范围和部分规则的后置条件。全规则语义与前缀归纳的完整保真性仍待证明。文本、外部解码及标准 MMB 复核在此证明之外。下方原型命令使用旧格式，不能签发 K1 结论。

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

Verus 检查原生安全、部分运算契约及通过时的逐行绑定。文本解析与文件读写在证明之外。MM0 转换只覆盖具体位变化，无法单独证明指令的数学语义。书中物理解释与开放问题不在证明范围内。

[模板命令](.chrono-harness/USAGE.md)沿用 omegamm0 的 35e5fed。启动器按固定提交和摘要取回工具。
