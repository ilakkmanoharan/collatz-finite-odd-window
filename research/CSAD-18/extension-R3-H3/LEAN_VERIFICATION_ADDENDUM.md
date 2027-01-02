# CSAD-18.R3.H3 — Lean verification addendum (30 December 2026)

Ilakkuvaselvi Manoharan | ORCID 0009-0008-8073-5416 | substantial AI assistance.

This is a dated verification addendum to the existing v0.1 manuscript and companion proof, not a new scholarly record or an independent peer review. It supersedes the statement that the Lean candidates had not been executed. Original manuscript, PDF, component ancestors and original evidence remain immutable.

## Exact analytic result

For the actual shortcut Collatz orbit of n >= 2 with a positive period k, return to n, a minimum at n over its first k inputs, and pairwise distinct inputs, let o be the number of odd inputs. The checked theorem CSAD18Wheel.simple_cycle_ninth_cap proves:

- n mod 12 = 7 or 11;
- 3^o < 2^k;
- (n - 4) * ((2^k)^9 - (3^o)^9) <= 3*o*(3^o)^9.

This exactly formalizes the analytic residue-wheel and ninth-power necessary cap in R1, not the global Collatz conjecture. The original historical cycle-product and strict-gap theorems are imported and rechecked, not postulated. The proof derives the finite-period minimum extension, residue constraint, sorted odd-state lower envelope, exact denominator-cleared reverse Bernoulli inequality, finite product telescope and the cap.

## Reproducibility and scope

Lean 4.19.0 Std, compiler commit 6caaee842e94. 17 helper declarations and 9 cycle integration declarations passed; replay of the imported historical DistinctCorrection module gave 27 more theorem-specific axiom prints. Only propext, Classical.choice, Quot.sound or subsets; no sorryAx in accepted output. Original candidate errors and bounded repairs are retained in the dated repair-history log.

Compile in an isolated directory with the exact pinned source files: copy research/CSAD-18/lean/DistinctCorrection.lean, and extension-R3-H3/lean/WheelHelpers.lean and WheelCycle.lean into one directory. Run:

    lean -o DistinctCorrection.olean DistinctCorrection.lean
    lean -o WheelHelpers.olean WheelHelpers.lean
    LEAN_PATH=. lean WheelCycle.lean

See evidence/lean-final-20261230.log and verification matrix for source hashes and scope; no hosted CI or official target acceptance is claimed. The six existing Python regressions passed again locally. The full bounded period scan and replay covering 47,632,364 candidate minima and 474,921,407 steps remains historical exact computational evidence, rather than a kernel-checked enumeration. The unbounded arithmetic escape/repeat exclusion and universal descent conjecture remain open. No independent review, novelty, publication, or official submission receipt is claimed.
