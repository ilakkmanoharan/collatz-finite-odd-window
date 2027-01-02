---
title: "CSAD-18.R3.H3.R1.H1 | Bounded replay certificate"
author: "Ilakkuvaselvi Manoharan; substantial AI assistance"
date: "29 December 2026"
geometry: margin=0.9in
---

## Certificate claim and dependency

Assume the parent cycle gap, two minimum-state caps and minimum residue 7 or 11 modulo 12. We check every possible minimum of a nontrivial simple shortcut cycle of period at most 40,000.

For each integer $k$ from 1 to 40,000 choose the largest nonnegative $o_k$ satisfying $3^{o_k}<2^k$. Compute the two exact cap quotients, intersect them, then round down to residue classes 7 or 11 modulo 12. The worst rounded cap over those periods is 285,794,183. Neither a real logarithm nor a floating-point division is used.

## Exact run

The verifier enumerates the integers in each interval of the table satisfying the two residue classes. For each candidate $n$, it iterates the shortcut map until the first state strictly below $n$, or until 10,000 steps have elapsed. The process records the counts, maximum descent and failures.

| Interval | Checked candidates | Descent steps | Maximum |
|:--|--:|--:|--:|
| [2, 67108864) | 11,184,810 | 111,519,074 | 305 |
| [67108864, 285794184) | 36,447,554 | 363,402,333 | 368 |
| Both | 47,632,364 | 474,921,407 | 368 |

Zero failures; the maximum witness is 95,592,191 (368 steps). The disjoint intervals cover all admissible integers through the largest cap. Six unit tests passed.

## Reproduce and interpret

Run the three exact commands in CHECKER_STATUS.md.

The analytic caps and successful finite replay exclude cycles in this bounded range (subject to replay correctness). The global conjecture and the kernel-verified finite certificate remain open. No official checker receipt.

This component is a reproducibility and finite-scope review companion of the one parent publication, not a separate venue submission or new record claim.
