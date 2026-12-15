# A Synchronized Inverse Family for Collatz

**Ilakkuvaselvi Manoharan**  
Independent Researcher, Naperville, Illinois, USA  
[ORCID 0009-0008-8073-5416](https://orcid.org/0009-0008-8073-5416)

For the ordinary Collatz map $C$, an even input $n$ goes to $n/2$ and an odd input goes to $3n+1$. The shortcut map $T$ combines the latter move with the following halving. Let $O_j(n)$ count the odd inputs to the first $j$ shortcut steps from $n$, with $O_0(n)=0$.

The construction starts at $5$ and assigns a seed $s(u)$ to every finite word $u$ on three letters. Write $d=|u|$ and let $w$ count its two letters for the branches that use an odd step. Every letter contributes six shortcut steps on the way back to $5$.

| Lean declaration in `CollatzQuota` | Result |
| --- | --- |
| `shortcut_clock` | The seed reaches $5$ in $6d$ shortcut steps with exactly $w$ odd inputs. |
| `six_step_quota` | For every $k\ge0$, $O_{6k}(s(u))\le3k$. The bound covers prefixes beyond the first visit to $1$. |
| `odd_step_quota` | For every $k\ge0$, $O_{1200k}(s(u))\le600k$. This implies the $756k$ quota used in the earlier finite descent criterion. |
| `exact_stopping_time` | The ordinary orbit first reaches $1$ at time $6d+w+5$. |
| `seeds_distinct` | Two words of equal length with the same seed coincide. Thus the $3^d$ words of length $d$ give $3^d$ distinct seeds. |
| `weighted_size` | The seed satisfies $3^w s(u)\le5\cdot64^d$. |
| `lower_size` | The seed satisfies $5\cdot16^d\le s(u)$. |
| `stopping_time_bound` | Some ordinary iterate at a time at most $7d+5$ equals $1$. |

## Construction and proof

Each parent $x$ in the construction satisfies $x\ge5$ and $3\nmid x$. One child is $64x$, which returns to $x$ by six halvings. For each such parent there are two exponents $p\in\{1,\ldots,6\}$ with $2^p x\equiv4$ or $7\pmod9$. The six pairs of exponents, in residue order $1,2,4,5,7,8$ modulo $9$, are $(2,4),(1,3),(2,6),(3,5),(4,6),(1,5)$. Put $m=(2^px-1)/3$. This is a positive odd integer prime to three. The corresponding child is $2^{6-p}m$. Its first $6-p$ shortcut inputs are even, its next input is $m$, and the remaining shortcut steps halve $2^{p-1}x$ down to $x$. The exponent check is finite modular arithmetic in Lean. The block proof verifies the endpoint, the odd-input count, preservation of the size and residue conditions, and the identities used for injectivity and the size bounds.

The all-even child has zero odd inputs in its six-step block. Each of the other two children has one odd input, at a different position. This recovers the outermost letter from the first six shortcut inputs, and the endpoint recovers the parent. Induction gives the clock and same-length injectivity. For the quota, take either complete six-step blocks alone or concatenate them with a prefix of the orbit from $5$. That orbit is $5,8,4,2,1,2,1,\ldots$, so its six-step prefixes use at most three odd inputs per six steps. These statements count prefixes starting at the seed.

The ordinary orbit from $5$ is $5,16,8,4,2,1$. A shortcut prefix of length $j$ takes exactly $j+O_j$ ordinary steps. Each coded prefix reaches $5$ after $6d+w$ ordinary steps. The cycle $1,4,2$ is closed, so an earlier visit to $1$ would prevent reaching $5$ at that time. The explicit suffix then gives the exact first hit. The numerical upper bound follows from $w\le d$.

For an odd branch, $3\cdot2^{6-p}m=64x-2^{6-p}$, which gives the upper bound with a factor of three per odd branch. Since $x\ge5$ and $2^{6-p}\le32$, the same identity gives a lower bound of $16x$ for the child. The even branch is $64x$. Multiplying the bounds over a word gives the two growth statements.

The depth $d$ is arbitrary. The proved size bounds and injectivity give an infinite family with at least $3^d$ distinct qualifying seeds at most $5\cdot64^d$ for each $d$. The Lean targets state same-length injectivity and the seed-size inequalities. The cardinality count follows by counting words on three letters. Universal odd-step quotas and convergence for all positive seeds remain open.

## Provenance

The two inverse exponents among every six consecutive exponents are classical. Crandall uses the same modulo-nine calculation for inverse words. Lyapunov Weaver records the six residue pairs explicitly and develops stationary inverse laws. Cassian Mahler gives power-law bounds on valuation-restricted odd inverse trees using the same two legal odd branches at cap six. This package uses both branches padded to the same shortcut length and adds a third branch of six halvings. The verified claims concern this synchronized construction, its exact clocks and size bounds, and its odd-input quotas. Priority for the synchronized construction is unknown. [Crandall, §4 and Lemma 5.2](https://www.ams.org/mcom/1978-32-144/S0025-5718-1978-0480321-3/S0025-5718-1978-0480321-3.pdf) · [Lyapunov Weaver, §2](https://rstation.ai/problems/collatz/papers/127/v1) · [Cassian Mahler, Theorem 3](https://rstation.ai/problems/collatz/papers/342)

The earlier finite descent result assumes an odd-input budget on a window, then deduces descent by an integer product estimate. The present Lean development proves the budget for this family and obtains its stopping times from the inverse construction. The cited prior formalization provides the original quota and uses the same ordinary and shortcut conventions. [Earlier preprint](https://sci-layer.vercel.app/articles/analytic-collatz-reductions) · [Pinned Lean source and audit](https://github.com/ilakkmanoharan/open-math-agents/tree/7c0a1aeb430f197a16e53803c454eecb03b96148/research/collatz-odd-window)

## Verification

Run the following commands in GitHub Codespaces with the committed Lean 4.36.0 toolchain.

```sh
lake build
lake comparator --paranoid
```

`Challenge.lean` uses the fixed definitions and eight statement placeholders. `Solution.lean` supplies the eight proofs. See [AXIOMS.txt](AXIOMS.txt) for the kernel dependencies of each declaration. OpenAI Codex assisted mathematical exploration, Lean proof development, drafting, and packaging. The repository is licensed under [Apache-2.0](LICENSE).
