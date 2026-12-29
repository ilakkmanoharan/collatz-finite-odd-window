# Verification status — 2026-12-29

- Analytic manuscript and modular proof appendix reviewed for the stated positive simple-cycle assumptions. This is a scoped analytic result, not a formal Lean proof.
- Actual local Python integer runs (cloud worker, December 29): `python -m unittest discover -s tests -v` passed 6/6 on the final experiment source. Exact interval runs:
  - `python experiments/wheel.py --start 2 --cutoff 67108864 --periods 40000`
  - `python experiments/wheel.py --start 67108864 --cutoff 285794184 --periods 40000`
  Aggregate outputs: evidence/results.json and evidence/extension-results.json; only summarized mathematical results, no raw private logs. Total 47,632,364 candidate minima and 474,921,407 shortcut descent steps; zero nonclearing candidates.
- Lean tooling: pinned `leanprover/lean4:v4.19.0`, Std bundled with toolchain; no external Mathlib dependency. From lean/ with the pinned runner available, execute `lean WheelHelpers.lean`; it requests theorem-specific axiom reports. **No Lean executable available in this worker; candidate not executed**, no kernel or axiom verdict, no hosted Actions dispatch. The five helper declarations are only a subset of the full analytic claim; full cycle-to-wheel and telescoping proof still open in Lean. No official registered target or permitted submission established.
- Original CSAD-18 restricted results retain their historical acceptance only; prior public audit at https://github.com/ilakkmanoharan/ilak-conjectures/pull/83. No fresh verification asserted.
- No fees, paid Actions, social messages, DOI, official upstream send, merge or publication acceptance. Author and independent review remain outstanding.
