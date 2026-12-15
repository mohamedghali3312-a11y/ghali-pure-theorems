# `ghali-pure-theorems` — Lean 4 Formalization of Primorial Wheel Symmetry & Projective Coherence

[![Verify Official Mathlib Bridge](https://github.com)](https://github.com)

A pure, axiom-free **Lean 4** formalization of fundamental modular arithmetic invariants underlying primorial wheel sieves ($V_n = \prod_{i=1}^n p_i$). All proofs in this repository are purely deductive (no external C execution or `printf` certificates) and rely solely on Lean 4's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## Core Deductive Theorems (`Theorems/`)

| Module | Formalized Result | Mathematical & Algorithmic Role |
| :--- | :--- | :--- |
| **`PureMirrorSymmetryTheorem.lean`** | $\gcd(V, r) = \gcd(V, V - r)$ and $\text{Coprime}(V, r) \iff \text{Coprime}(V, V - r)$ for all $r \le V$ | Proves universal reflection symmetry of coprime residues, halving the memory footprint of wheel generation. |
| **`EulerTotientEvenFromMirror.lean`** | For $V \ge 3$, $r \mapsto V - r$ is a fixed-point-free involution on $\{r < V \mid \gcd(V, r) = 1\}$ | Establishes exact pairwise grouping in $(\mathbb{Z}/V\mathbb{Z})^\times$ and the parity of Euler's totient $\varphi(V)$. |
| **`ProjectiveWheelRefinement.lean`** | $V_1 \mid V_2 \land \text{Coprime}(V_2, x) \implies \text{Coprime}(V_1, x \bmod V_1)$ | Guarantees projective coherence across primorial towers $V_{n+1} = V_n \cdot p_{n+1}$. |

---

## Motivation & Context

While the underlying modular identities belong to classical elementary number theory (Euler, Gauss), formalizing them directly in Lean 4 provides a rigorous foundation for cache-resident segmented primorial sieves (such as $V_8 = 9\,699\,690$ in [`robin-v8-zone-engine`](https://github.com)), ensuring that bit-level mirror initialization and wheel projections are mathematically sound.

## Verification

Every commit is automatically audited via GitHub Actions using Lean 4 (`#print axioms` checked with zero `sorry` or custom axioms). To verify locally:

```bash
lean Theorems/PureMirrorSymmetryTheorem.lean
lean Theorems/EulerTotientEvenFromMirror.lean
lean Theorems/ProjectiveWheelRefinement.lean
```
