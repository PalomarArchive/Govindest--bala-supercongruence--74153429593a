# Bala’s full generalized supercongruence

## Statement

For each \(m\in\mathbb Z\) and \(k\in\mathbb Z_{>0}\), define
\[
u_{m,k}(n)=\binom{(m+2)n}{(k+1)n}-\binom{m}{k}\binom{(m+2)n}{n}.
\]
For every prime \(p\ge5\) and integer \(r\ge2\),
\[
u_{m,k}(p^r)\equiv u_{m,k}(p^{r-1})\pmod{p^{3r+3}}.
\]
The binomial has its falling-product interpretation on integer upper indices, including negative ones. The Lean proof also covers \(k=0\), when \(u\) vanishes, and identifies the specialization \(m=2,k=1\) with the exact expression in the accepted LeftToSolve statement. [OEIS statement](https://oeis.org/A357508) · [Accepted specialization, PR #55834](https://github.com/lefttosolve2/open-math-agents/pull/55834)

## Proof

The uniform block estimate uses midpoint pairing of units and a quadratic product truncation. The quadratic error vanishes even for \(p=5,r=2\), because each nonzero residue mod \(p\) has exactly \(p\) lifts to units mod \(p^2\). The estimate yields one coefficient \(C\) annihilated by \(p^3\) in the target residue ring, for which the correction to each scaled binomial is its previous value times \(C AB(A-B)\). The modulo-\(p^3\) base congruence lets us replace that previous value by \(\binom AB\) within the correction. Then \(B(A-B)\binom AB=A(A-1)\binom{A-2}{B-1}\) cancels the two corrections in Bala’s expression.

For negative upper indices, Lean transports the ordinary binomial identity using the positive proxy \(B-A\). It cancels that integer before entering the residue ring. The paper proof uses a signed falling-product block factorization directly. Both avoid division by a potentially nonunit binomial residue. [Complete elementary proof](math/GENERAL_PROOF.md) · [Domain and exceptional-case analysis](domain/DOMAIN.md)

## Reproduction

Run `bash verify.sh` from this directory. For a different existing Formal Conjectures installation, set `OMA_FC` to its absolute path. The verified environment is Lean 4.33.1, Formal Conjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53, and Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474. The script checks the complete Lean file’s SHA-256, compiles it with `lake env lean`, and checks axiom outputs for `BalaGeneral.scaled_choose_expansion`, `BalaGeneral.bala_conjecture`, and `BalaGeneral.special_a357508`. Each uses only `propext`, `Classical.choice`, and `Quot.sound`. A separate rebuild verified the same file by its hash and compiled an independent expansion of the exact OEIS statement. [Lean source](BalaSupercongruence.lean) · [Verification script](verify.sh) · [Checksums](SHA256SUMS) · [Build log](VERIFICATION.log) · [Independent audit](review/ADVERSARIAL_REVIEW.md)

The exact arithmetic regression script checks 1,764 signed parameter combinations and 371 signed block values, with 252 tests at the prime-five boundary. Within those 252 tests, twelve differences attain valuation 9. [Exact arithmetic script](domain/check_signed.py) · [Recorded results](domain/exact-results.txt)

## Priority and contributions

Peter Bala posed the full family. The earliest verified published antecedent is Morita’s 1975 Taylor expansion. Robert–Zuber’s 1995 binomial quotient expansion and the July 30, 2026 public lemma in `rbajaj5/a183068-supercongruence` also give the required common correction. The signed reduction and the binomial identity turn these into the full family. The contribution here is an independently developed finite-ring derivation and a Lean formalization of the full domain. PR #55834 is the earliest located public explicit and kernel-checked proof of the named \(m=2,k=1\) statement within the audit’s search scope.

Govindest directed the research. Codex coordinated and assembled the proof. The mathematical, exceptional-case, literature, and formalization subagents supplied the elementary derivation, signed transport, priority evidence, and modular block proof. A separate Codex subagent evaluated the argument and rebuilt the integrated formalization. Claude/Opus supplied the factorial-block formalization for PR #55834, from which the general factorial identity here was adapted. [Priority report](../NOVELTY_AUDIT.md) · [Pre-1984 sources and reduction](literature/PRE_1984_AND_PRIORITY.md)

PR #55834 covers the registered specialization. This repository publishes the full generalized proof.
