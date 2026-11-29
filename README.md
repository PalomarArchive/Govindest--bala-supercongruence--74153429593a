# Bala’s generalized binomial supercongruence

This repository formalizes Peter Bala’s complete prime-power conjecture from OEIS A357508. Set
\[
u_{m,k}(n)=\binom{(m+2)n}{(k+1)n}
 -\binom{m}{k}\binom{(m+2)n}{n}.
\]
For every \(m\in\mathbb Z\), \(k\in\mathbb Z_{>0}\), prime \(p\ge5\), and \(r\ge2\), the formalization proves
\[
u_{m,k}(p^r)\equiv u_{m,k}(p^{r-1})\pmod{p^{3r+3}}.
\]
The signed binomial coefficient uses the falling-product convention. The proof covers the whole parameter domain, including \(p=5,r=2\). The accepted LeftToSolve proof concerns \(m=2,k=1\). [Original conjecture](https://oeis.org/A357508) · [Accepted specialization](https://github.com/lefttosolve2/open-math-agents/pull/55834)

## Reproduce

With Elan and Git installed, run the following at the repository root. The included Lean toolchain and Lake manifest pin the dependencies.

```sh
lake exe cache get
(cd general && shasum -a 256 -c SHA256SUMS)
lake env lean general/BalaSupercongruence.lean
python3 general/domain/check_signed.py
python3 general/review/adversarial_check.py
```

A successful Lean run lists only `propext`, `Classical.choice`, and `Quot.sound` for the uniform expansion, main result, and specialization identity. The file is byte-identical to the source rebuilt during the independent audit. To check the independently transcribed statement, concatenate the proof and `general/review/ExactStatement.lean` into a scratch Lean file and run the same command on it. The existing Formal Conjectures environment can also run `general/verify.sh`. [Lean proof](general/BalaSupercongruence.lean) · [Verification record](general/STATUS.md) · [Independent review](general/review/ADVERSARIAL_REVIEW.md)

## Attribution and prior work

Peter Bala posed the conjecture. The result follows from Yasuo Morita’s 1975 log-gamma expansion and from Alain Robert and Maxime Zuber’s 1995 binomial-quotient expansion. The 2026 quotient lemma by GitHub contributor `rbajaj5` also implies it. The audit gives the reductions and discusses Schikhof, Granville, Jacobsthal–Kazandzidis, Sun–Wan, Helou–Terjanian, and Aidagulov–Alekseyev. The contribution of this repository is the exact full-domain Lean proof and its elementary finite-ring argument. [Complete mathematical proof](general/math/GENERAL_PROOF.md) · [Priority and citation audit](NOVELTY_AUDIT.md)

Govind Ramanan (Govindest) directed the research and maintains the release. OpenAI Codex coordinated the derivation, literature and domain review, modular proof, and integration. A separate Codex subagent reproduced and challenged the full proof. Anthropic Claude Opus contributed the factorial-block proof and review for PR #55834, on which the generalized development builds. The verification record distinguishes model-assisted review from the Lean kernel checks. [Contribution record](general/STATUS.md)
