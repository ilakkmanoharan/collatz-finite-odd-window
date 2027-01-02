# CSAD-18.R3.H3 archive-local verification index

Predecessor historical audit: [public staged CSAD-18 archive #83](https://github.com/ilakkmanoharan/ilak-conjectures/pull/83). This branch carries the extension only; prior local predecessor files are not presumed integrated. Review/check outstanding.

## CSAD-18.R3.H3 — extension review registration (2026-12-29)

Source: [initial public staged archive](https://github.com/ilakkmanoharan/ilak-conjectures/blob/fa3bf297e613cc2feb8ca174fdba97392ef8f9b8/research/CSAD-18/extension-R3-H3/lean/WheelHelpers.lean), `extension-R3-H3/lean/WheelHelpers.lean`, Git blob 1dffd73db8c9c7381b3e72f3c24562d8d5fd2101, SHA256 e6cbd864ce2c2c631eca3887271dee049461c7ec2fa2bac75d17ace31a5d638f, pinned Lean 4.19.0 Std. No compiler available in current worker; no kernel or axiom verdict. Reproduction from extension-R3-H3/lean with pinned compiler: `lean WheelHelpers.lean` (five print-axiom requests). No unsupported Lean proof or claim of verification.

| ID | Claim, assumptions and dependency | Candidate declaration / status |
|---|---|---|
| CSAD-18.R3.H3.R1.a | Odd natural n has nonzero T(n) mod 3; shortcut definition. | CSAD18Wheel.odd_step_not_three; unexecuted. |
| CSAD-18.R3.H3.R1.b | If n mod 3≠0, then T(n) mod 3≠0; relies on the shortcut parity cases. | CSAD18Wheel.step_preserves_not_three; unexecuted. |
| CSAD-18.R3.H3.R1.c | If n>1, n mod 3≠0, n≤T n and n≤T(T n), then n mod12 is 7 or 11. | CSAD18Wheel.minimum_residue; unexecuted, full orbit-to-minimum setup not encoded. |
| CSAD-18.R3.H3.R1.d | For naturals y≤x, (3x+1)y≤(3y+1)x. | CSAD18Wheel.correction_ratio_antitone; unexecuted. |
| CSAD-18.R3.H3.R1.e | n mod6=1 or5; ordered wheel arithmetic lower bound n−1+3i. | CSAD18Wheel.lower_wheel_formula; unexecuted. |
| CSAD-18.R3.H3.R1 | Positive simple cycle with n≥2 minimum and k>0, o odd inputs: n mod12∈{7,11}, (n−4)((2^k)^9−(3^o)^9)≤3o(3^o)^9; relies on original cycle product/gap, sorted distinct wheel and positive denominator telescope. | Complete analytical derivation in extension-R3-H3/companion/proof.md; full Lean theorem and axiom audit OPEN. Candidate helper declarations do not prove whole inequality. |

All five candidate helpers need actual elaboration and permitted axiom audits at the same pinned source; then formalize sorted distinct odd-list bound, cycle-to-wheel link and product telescope. No official target or accepted verdict.

| CSAD-18.R3.H3.R1.H1 | For shortcut periods 1–40000 intersect the cubic/ninth-power caps, take maximum admissible odd count and restrict minima to 7/11 mod12; finite replay candidates below 285794184 descend within 10000 steps. | Exact Python 6 tests, 47,632,364 candidate minima, 0 nonclearing; NOT Lean. Source extension-R3-H3/experiments/wheel.py blob 080cb9ea2889936efd12588aa995e6a4ef043aeb, SHA256 dcb2702224db55af8c3e99a8b80813f72c74ca281f8c662b89331606e0308f4f; two aggregate JSON result files and CHECKER_STATUS.md. Full formal certificate OPEN. |

## 2026-12-30 correction — supersedes unexecuted extension status

Exact R1 analytic cap is locally kernel-verified at canonical [PR #64](https://github.com/ilakkmanoharan/FractalDynamicsAtlas/pull/64), head `592d3c455452fcd27aa08b739b9502c401d5cdb0`. `CSAD18Wheel.simple_cycle_ninth_cap` derives the residue, strict gap, and ninth-power cap, with 26 extension declarations passing Lean 4.19.0 Std and 27 historical dependency declarations replayed. See [verification addendum](extension-R3-H3/LEAN_VERIFICATION_ADDENDUM.md) and exact compiler/axiom log. The R1.H1 finite screen is not kernel-verified; global Collatz remains open. No official target or submission receipt.
