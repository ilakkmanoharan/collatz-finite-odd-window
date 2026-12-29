---
title: "CSAD-18.R3.H3 | Modular proof appendix"
author: "Ilakkuvaselvi Manoharan; substantial AI assistance"
date: "29 December 2026"
geometry: margin=0.9in
---

This is a review component of the same canonical manuscript, not a second scholarly record. Adopt the positive simple cycle assumptions in the parent.

**Wheel.** An odd input maps outside multiples of 3. Thereafter even halving and odd steps preserve that property. Cyclicity brings all inputs into this residue restriction. Minimality forces an odd minimum $n$, and $n\equiv1\pmod4$ would give $(3n+1)/4<n$. Hence $n\equiv7,11\pmod{12}$.

**Sorted lower comparison.** The two admissible odd classes mod 6 alternate gaps 2 and 4. Distinct odd inputs sorted increasingly satisfy $s_i\ge n-1+3i=:q_i$, since the $i$th entry of the full admissible list equals $n+6\lfloor i/2\rfloor$ if $i$ is even and adds either 2 or 4 if odd.

**Local inequality and telescope.** For $q_i>3$, apply the derivative identity
$$\frac{d}{dt}[(1+t)^9(1-9t)]=-90t(1+t)^8$$
at $t=1/(3q_i)>0$. This gives $(1+1/(3q_i))^9\le q_i/(q_i-3)$. The factors are decreasing in their input. The exact product identity on a cycle, $2^k/3^o=\prod_{i<o}(1+1/(3s_i))$, implies
$$ (2^k/3^o)^9\le(n-4+3o)/(n-4). $$
Multiply positive denominators to get the parent cap. The earlier cubic cap is intersected with this one; the quotient for each increases with the odd count for fixed period. The explicit bounded scan is separately documented in the parent.

**Scope.** These are analytical deductions, not executed Lean. WheelHelpers.lean is a partial candidate for residue and monotonicity helpers only; it does not verify this whole proof. The sorted product and full cycle theorem remain to be formalized. The global conjecture remains open.
