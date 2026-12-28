# 实正交矩阵最大元素绝对值的锐下界与 conference 矩阵刚性

**在先成果与归属更正（2026年12月29日）。** 发布后，我们发现 [Lluis Eriksson 于2026年11月27日公开的预印本](https://airr.science/papers/ARR-2026-5Y9MGC61VC8XTT4G/versions/v1/)。其定理1–2已陈述本文的核心偶数阶锐界、conference 矩阵刚性、基本奇数阶界与等号障碍。重合部分为独立复证，不再主张首创。保留矩阵层级 Lean 认证与附加应用；额外推论的优先权尚未确认。[完整归属说明](ATTRIBUTION.md)。

设 $u(n)=\min_{O\in O(n)}\max_{i,j}|O_{ij}|$。本文独立复证在先结论：若 $n\equiv2\pmod4$ 且 $n\ge6$，则 $u(n)\ge1/\sqrt{n-1}$。等号成立当且仅当存在相应阶数的对称 conference 矩阵；全部极值矩阵都可通过独立的行列符号变换与置换归一化至此类矩阵。由经典 Paley 构造，若 $q\equiv1\pmod4$ 为奇素数幂，则 $u(q+1)=1/\sqrt q$。

证明的核心是符号舍入不等式：把正交矩阵缩放至最大元素绝对值为 1，设各行平方模之和为 R，亏损为 $d=n-R$，则任意两行的符号向量内积绝对值不超过 $2d$。当 $n\equiv2\pmod4$ 时，不存在三条两两正交的符号行，必有一对符号内积绝对值至少2，因此 $d\ge1$。再分析等号即可得到 conference 刚性。

- [英文论文](paper/main.pdf)；[英文 LaTeX 源码](paper/main.tex)
- [完整中文论文](paper/main.zh-CN.pdf)；[中文 LaTeX 源码](paper/main.zh-CN.tex)
- [定理与形式化源码对应关系及复现说明](VERIFICATION.md)
- [核心 Lean 证明](Lean/Coherence.lean)、[刚性与奇数阶下界](Lean/Rigidity.lean)、[conference 等价刻画](Lean/Conference.lean)
- [验证方法与日志](verification/local-audit.txt)、[整数算术复核](reproduction/orthogonal-coherence-replay.mjs)

这是对 conference 阶数的条件等号存在性刻画，不是证明所有 $n\equiv2\pmod4$ 都存在 conference 矩阵，也不宣称解决 Hadamard 猜想。本文由 AI 实质性辅助研究与撰写，尚未获得独立人类同行评审。研究来源与文献见英文论文和 [PROVENANCE](PROVENANCE.md)。


## 发表与复现

- [正式版本](https://github.com/Quantum4242/orthogonal-matrix-coherence/releases)；[原始完整 CI 验证](https://github.com/Quantum4242/orthogonal-matrix-coherence/actions/runs/52088708708)。
- Lean 共 3 个模块、703 行，11 项标准公理审计。锐下界、等号存在性及极值刚性、奇数阶基本下界已形式化；Paley 经典构造、奇数阶强化以及二部量子行走与采样熵的应用为解析结果。
- Monterde 已经证明加权二部图全局近似均匀混合的定性阶数限制；Balani 对实二部循环哈密顿量证明了定量界。本文基于在先矩阵界给出相应阶数上更强的单侧定量界，覆盖一般二部哈密顿量，不宣称解决所有阶数或每个指定起点的局部混合。
- 下载版本后，可依次运行 `sha256sum -c SHA256SUMS`、`node reproduction/orthogonal-coherence-replay.mjs`、`bash scripts/verify-lean.sh`。
- [版本记录](CHANGELOG.md)。目前未授予项目整体许可，未经过独立人类同行评审。
