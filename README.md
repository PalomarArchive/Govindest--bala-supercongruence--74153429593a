# Bala’s generalized binomial supercongruence

For integer \(m\), positive \(k\), and nonnegative \(n\), put
\[
u_{m,k}(n)=\binom{(m+2)n}{(k+1)n}-\binom{m}{k}\binom{(m+2)n}{n}.
\]
For every prime \(p\ge5\) and integer \(r\ge2\), Lean proves
\[
u_{m,k}(p^r)\equiv u_{m,k}(p^{r-1})\pmod{p^{3r+3}}.
\]
If the upper index is negative, \(\binom{a}{b}=(-1)^b\binom{b-a-1}{b}\).
The same proof gives a uniform correction for all signed binomial indices when passing between adjacent prime-power scales. Its polynomial factor is \(AB(A-B)\), and a binomial identity cancels that correction between the two terms in Bala’s sequence. The prime and exponent bounds include \(p=5, r=2\). [OEIS A357508](https://oeis.org/A357508) · [Mathematical proof](MATHEMATICAL_PROOF.md)

## Lean verification

Install Elan and Git, then run this from the project root.

```sh
lake exe cache get
./verify.sh
```

The project pins Lean 4.36.0 and Mathlib’s matching canonical commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. `Challenge.lean` imports only Mathlib, defines the signed sequence and its cubic correction explicitly, and gives the three statements checked by Comparator. Lean emits three expected `sorry` warnings for these statement stubs. `Solution.lean` has no stubs. Each of the three proof declarations uses only `propext`, `Classical.choice`, and `Quot.sound`.

On Linux with Bubblewrap installed, run `PATH="$(lean --print-prefix)/bin:$PATH" lake comparator` to compare the Challenge and Solution and replay the exported proof in Lean and NanoDa. Palomar’s verifier performs its own isolated builds and adds a con-ron replay. [Comparator configuration](comparator.json) · [Port verification record](VERIFICATION.md) · [Palomar verification policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)

The Lean 4.33.1 release remains pinned at commit `99ff2f4de79a9ebe9fa315fc612185d463c07b37`. The port adds module visibility and exports the bodies of the three definitions duplicated in the Challenge. `audit/PORT.diff` gives the complete change to the proof source. [Prior release](https://github.com/Govindest/bala-supercongruence/tree/99ff2f4de79a9ebe9fa315fc612185d463c07b37) · [Original independent review](audit/original-proof-audit.md) · [Exact port diff](audit/PORT.diff)

## Attribution

Peter Bala posed the full signed family. The congruence follows from Yasuo Morita’s 1975 Taylor expansion, the 1995 quotient expansion of Alain Robert and Maxime Zuber, and the 2026 universal quotient cancellation lemma published by GitHub contributor `rbajaj5`. The contribution here is an elementary finite-ring proof in Lean covering all parameters. The earlier accepted LeftToSolve proof concerns \(m=2,k=1\). [Priority and reductions](NOVELTY_AUDIT.md) · [Accepted specialization](https://github.com/lefttosolve2/open-math-agents/pull/55834)

Govind Ramanan directed the research and maintains the release. OpenAI Codex and its subagents developed and checked the mathematical proof, conducted the literature and domain audits, built and reviewed the Lean proof, and ported the project. Anthropic Claude Opus formalized factorial blocks and reviewed the earlier specialization. [Structured provenance and AI disclosure](formalization.yaml)
