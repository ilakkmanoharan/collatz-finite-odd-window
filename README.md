# Finite Odd-Count Criteria for Collatz Descent

**Ilakkuvaselvi Manoharan**  
Independent Researcher, Naperville, Illinois, USA  
[ORCID 0009-0008-8073-5416](https://orcid.org/0009-0008-8073-5416)

The shortcut Collatz map (T) sends an even natural number (y) to (y/2)
and an odd one to ((3y+1)/2). Let (O_j(x)) count the odd inputs to the
first (j) shortcut steps from (x), starting with (x) if (j>0).

- `CollatzOddArithmetic.dyadic_window_forces_below` proves that if
  (x<500cdot2^k) and (O_{1200k}(x)le756k), some (jle1200k) has
  (T^j(x)<500). The statement allows (k=0), in which case the size
  hypothesis already gives the conclusion at (j=0).
- `CollatzOddArithmetic.positive_window_forces_descent` proves that if
  (xge500), (k>0), and (O_{1200k}(x)le756k), some (jle1200k) has
  (T^j(x)<x). The strict inequality also implies (j>0).

For any positive cutoff (M), if every preceding orbit state (y) is at
least (M), an odd step satisfies (2M T(y)le(3M+1)y). The even-step
identity is (2T(y)=y). Multiplying those integer inequalities through the
window gives a bound in terms of its odd count. At (Mge500), the exact
comparison (2(3M+1)^{756}le2^{1200}M^{756}) makes the bound strong enough
to contradict the starting size if every state stays at least (M). The
two claims use (M=500) and (M=x), respectively.

The theorems require a qualifying finite window. Whether all positive seeds
have such a window, and the full Collatz conjecture, remain open. The product
estimate is the proof method for this bounded certificate. The submission
covers the two stated cutoff theorems. The other results in the paper are
outside this package.

The statement surface and proved declarations are separate Lean modules.
The only permitted proof dependencies are `propext`, `Classical.choice`,
and `Quot.sound`. The integer comparison uses kernel-evaluated `decide`.
Use the pinned `lean-toolchain` with `lake build` and Palomar’s Comparator
preflight. OpenAI Codex assisted exploration, proof development, formalization,
drafting, and the port to the module system.

The statements and proof adapt the finite orbit results in the paper's odd-count
section and their previously checked Lean development. [Paper](https://sci-layer.vercel.app/articles/analytic-collatz-reductions) · [Pinned Lean and axiom report](https://github.com/ilakkmanoharan/open-math-agents/tree/7c0a1aeb430f197a16e53803c454eecb03b96148/research/collatz-odd-window) · [Supporting Left to Solve PR](https://github.com/lefttosolve2/open-math-agents/pull/289230)
