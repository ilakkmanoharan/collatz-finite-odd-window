# Repository role and research lifecycle — 2026-12-30

**Repository:** collatz-finite-odd-window

**Role:** specialized-proof

Specialized formal challenge and exact proof repository. Preserve challenge constraints and proof checker interfaces; no generic topic queue. Parent topic lab owns research orchestration.

## Repository architecture and invariant

The topic owns the research lifecycle. The archive is a concept-organized, book-ready knowledge base; the lab owns execution. A private backup is passive; a separately authorized private intake branch, if present, is an isolated namespace and not an independent backup writer or a second execution queue. In a topic with only one primary repository, separate these roles by namespace rather than create or rename repositories: `catalog/` for chapter navigation and `lab/` for execution navigation. Existing proof packets remain at their original paths.

**Archive hierarchy:** theory → concept chapter → paper → mathematical objective → numbered reduction → numbered hypothesis → exact Lean declaration/proof and audit → integration/component PRs and venue receipts. Paper PDF and editable source, exact proof scope, dependencies, open obligations, source commit/blob, and actual publication/PR links are required; missing receipt or proof remains explicitly pending/open. A paper may be cross-referenced by multiple chapters, but has one stable primary ID and canonical location. Keep the substantive two-level atomic batch protocol and one designated official writer unchanged.

**Execution hierarchy:** approved prompt (private original retained only in the verified intake namespace) → daily objectives → queue/tasks → experiments/proof attempts → exact verification → papers and batch PRs → publication and review receipts → research handoff. Public main contains only authorized sanitized deliverables; never include private prompts, private logs, credentials, or private metadata. Keep blocked and failed objectives rather than silently marking them complete.

**Promotion:** handoff records identify topic, stable paper/objective/reduction/hypothesis IDs, immutable source and verification evidence, scope/status, PRs, real submission/publication receipts, blockers, dependencies and destination concept. Review and validate before archive promotion; open hypotheses are not solved. Update the global catalog and LemmaPilot typed mathematical graph only with authorized material. No duplicate upstream claims, separate scheduled worker, paid overage, or new authority over existing leases.

**Migration:** preserve old paths, refs, paper bytes, timestamps, PR numbers and DOI/receipts; add indexes and forward references first. Copy or move only after exact-head inventory, destination read-back, proof/publication link checks and single-writer cutover. Legacy tasks stay authoritative in the current verified route until a recorded migration. Do not rewrite history, force push, delete branches or expose private state. Backups compare approved paths and hashes; differences are reported, not silently overwritten.


## Implementation phase

The role contract is effective for new organization and documentation. The operational queue/write cutover remains gated; this design does not claim a transferred lease, matched backup, new Lean proof, accepted submission or live automation run. Existing research packets and workflows remain intact.
