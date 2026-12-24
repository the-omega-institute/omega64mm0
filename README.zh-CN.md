# Omega64mm0

0.2.0 候选版沿用原项目的分层。[创世规格](spec/genesis.mm0)定义 64 位基础运算，
[目标规格](tests/smoke.mm0)在相同前缀上声明八条定理。
[证明脚本](tests/smoke.mm1)由 mm0-rs 编成精简 MMB。
[命令行](crates/omega64mm0-cli/src/main.rs)负责文件读写，
[核心库](crates/omega64mm0-core/src/lib.rs)只检查内存中的规格和证明。

```text
固定 genesis.mm0 ── 核对前缀 ──┐
当次 target.mm0  ── 声明 ──────┼──> verify_strict ──> 通过的转换条数及前提
当次 proof.mm1   ── mm0-rs ──> proof.mmb ──┘       └─> 失败或资源不足则未证
```

按[构建与复验命令](README.md)运行示例。示例验算 56 + 8、最大无符号 64 位数加一、64 − 8 和 0 − 1，包含最高位的进位与借位。预期八条转换都通过，前提是 64 格均为 ok。
这项检查只说明每条结论按所给定义展开后与前提相符。程序是否对应原题、业务约束是否成立、
Rust 是否保持程序语义，仍须逐项验证。

[原定义乘法复验](spec/GENESIS_CONTRACT.md#inline-multiplication-with-the-fixed-genesis)只用创世规格的 126 个定义，核验三行共六条转换。
前两行都得到 42，第三行必须引用第一行。[现行接收端](https://github.com/the-omega-institute/omega64mmX)接受这三行。

作为对照，[扩展乘法表](spec/GENESIS_CONTRACT.md#multiplication-column-candidate)检查 16 种输入与各自 4 种候选输出，并核验 6×7 的两条转换。
[整字定理](spec/GENESIS_CONTRACT.md#from-columns-to-a-product)覆盖全部 64 位因数对，前提是两张表的应用和接线满足契约。
生产接收端仍在第 25,993 字节拒绝新增定义，实际接线证明、生产采用和全域资源上界仍待验证。

[创世契约](spec/GENESIS_CONTRACT.md) · [架构](spec/ARCHITECTURE.md) ·
[33 条指令和双路 42 原验收](spec/judgments.md) ·
[三仓路线图](https://github.com/the-omega-institute/omega64mm0/issues/22)。
当前候选未冻结，三仓验收仍在进行。
