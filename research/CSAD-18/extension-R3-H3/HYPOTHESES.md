# CSAD-18.R3.H3 — extension register

Canonical paper ID CSAD-18.R3.H3-v0.1. Related older hypotheses CSAD-18.R4.H2 (original 18A-H1) and R4.H3 (original 18B-H1) remain open.

- CSAD-18.R3.H3.R1: analytic reduction under a hypothetical positive distinct simple shortcut cycle with minimum n≥2 and period k>0: n mod 12∈{7,11}, 3^o<2^k, and (n−4)((2^k)^9−(3^o)^9)≤3o(3^o)^9. Proof is the coherent wheel/telescope argument in the manuscript and modular proof appendix; Lean R1 kernel PASS 2026-12-30: simple_cycle_ninth_cap.
- CSAD-18.R3.H3.R1.H1: all possible minima for periods 1–40000, using both caps and admissible minimum residues, are below 285794184 and have a strict descent within 10000 shortcut steps. Computation passed on 47,632,364 candidates; no kernel enumeration.
- Global exclusion of arbitrary periods and unbounded orbits, uniform drift ceiling, formal finite replay remain OPEN. Not submitted to an official venue; no registered target demonstrated.

## 2026-12-30 verification update (supersedes the prior unexecuted status)

- **R1 analytic cap: Lean kernel PASS.** Exact `CSAD18Wheel.simple_cycle_ninth_cap` in `lean/WheelCycle.lean` proves the residue condition, strict cycle gap and ninth-power cap from the paper's finite-period assumptions, actual shortcut orbit, pairwise distinctness and minimum. The source reuses and replays the historical DistinctCorrection module at the same pinned Lean 4.19.0 Std toolchain (commit 6caaee842e94). 17 helper and 9 cycle integration theorems accepted, 27 original dependency declarations replayed. Axiom output only propext, Classical.choice, Quot.sound or subsets; no sorryAx in accepted output. Two original proof errors repaired; earlier failed attempts are preserved in `evidence/lean-repair-history-20261230.log`.
- Exact checked source commit: `3d37423c010dba4a20b70d777b2f26b22687c855`; [compiler/axiom log](https://github.com/ilakkmanoharan/FractalDynamicsAtlas/blob/3d37423c010dba4a20b70d777b2f26b22687c855/research/CSAD-18/extension-R3-H3/evidence/lean-final-20261230.log); dated [verification addendum](LEAN_VERIFICATION_ADDENDUM.md) and [PDF](LEAN_VERIFICATION_ADDENDUM.pdf) supplement the immutable original v0.1 paper. No hosted CI or independent review claimed.
- **R1.H1 bounded enumeration remains Python, not Lean.** Six existing tests replayed and passed; previous 47,632,364 candidate minima and 474,921,407 steps remain historical exact computational evidence. Full kernel replay and universal Collatz/open drift/repeat exclusions remain open.
- No eligible exact registered upstream target or verified official receipt identified. Do not merge independently of #61 and current review/security/CI/branch controls. Historical component heads remain ancestors; this parent-side proof repair preserves them.
