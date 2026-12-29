# Per-component matrix

| ID | Precise scope and dependency | Evidence | Verdict / next action |
|---|---|---|---|
| CSAD-18.R3.H3.R1 | Positive simple periodic shortcut orbit with minimum n≥2, k>0 and o odd inputs; n mod 12=7 or 11, 3^o<2^k and (n−4)((2^k)^9−(3^o)^9)≤3o(3^o)^9. Depends on original CSAD-18.R3.H1–H2 for cubic intersection and cycle gap. | manuscript.md §§1–3, companion/proof.md; lean/WheelHelpers.lean (Std 4.19.0) only five helpers: odd_step_not_three, step_preserves_not_three, minimum_residue, correction_ratio_antitone, lower_wheel_formula. | Analytical proof, exact Lean unexecuted; axioms unobserved. Formalize sorted list, cycle-to-wheel link and telescope. |
| CSAD-18.R3.H3.R1.H1 | For fixed periods 1–40000 use exact maximal odd count and minimum of two monotone caps; replay allowed minima 7/11 mod 12 up to exclusive 285794184. | companion/finite-certificate.md; experiments/wheel.py, tests/test_wheel.py, evidence/results.json, evidence/extension-results.json; 6/6 actual tests and 47,632,364 exact seed checks. | Bounded Python computation only; no Lean verdict. Full formal certificate open. |
| CSAD-18.R4.H2 and R4.H3 (historical IDs) | Universal arithmetic drift and repeat exclusions for unbounded period, arbitrary seeds. | Prior staged public CSAD-18 source and audit. | OPEN; neither finite replay nor this conditional reduction proves them. |

Exact file SHA256 values in SHA256SUMS and MANIFEST.json; immutable source commits and component review receipts are recorded in the enclosing batch registration; no raw confidential logs. Human review and independent reproduction remain outstanding; paper claims limited accordingly.
