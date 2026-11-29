# Independent review of the signed Bala supercongruence

## Statement and source

The prime-power conjecture asks for every \(m\in\mathbb Z\), positive integer \(k\), prime \(p\ge5\), and integer \(r\ge2\) that
\[
u_{m,k}(p^r)\equiv u_{m,k}(p^{r-1})\pmod{p^{3r+3}},\qquad
u_{m,k}(n)=\binom{(m+2)n}{(k+1)n}-\binom mk\binom{(m+2)n}{n}.
\]
The standard falling product defines the binomial coefficient for integral upper and nonnegative lower indices. The quantifiers match the October 2022 OEIS comments, including the unrestricted sign of \(m\). The additional \(k=0\) case is identically zero. At \(m=2,k=1\), the expression equals the previously registered specialization for every \(n\in\mathbb N\). [OEIS history](https://oeis.org/history?seq=A357508) · [Accepted specialization](https://github.com/lefttosolve2/open-math-agents/pull/55834)

## Algebraic audit

The proof in `../math/GENERAL_PROOF.md` passes on independent reconstruction. Fix \(q=p^r\), let \(d_i=(i(q-i))^{-1}\) on the units \(1\le i<q\), and write \(S=\sum_i d_i\), \(V=\sum_i d_i^2\), \(T=q^2S\). Pairing \(i\) with \(q-i\) gives the exact squared product with factors \(1+t(t+1)q^2d_i\). For \(p\ge5\), doubling units modulo \(p^r\) annihilates the inverse-square sum, since \(3\) is a unit. For \(p\ge7\), the inverse-fourth sum vanishes for the same reason with \(15\). For all odd primes the inverse-fourth sum has valuation at least \(r-1\). Indeed, a lift \(i=v+jp^{s-1}\) contributes \(v^{-4}-4jp^{s-1}v^{-5}\pmod{p^s}\), and the second summand disappears over all \(j\) since \(p\mid\sum_jj\). This also proves the stated paper-only precision \(h=5r-1\) for \(p=5\), and \(h=5r\) for \(p\ge7\), for every integer \(t\).

In the boundary \(p=5,r=2\), the 20 unit representatives have exactly 5 lifts of each of the 4 nonzero residues. Thus \(V=0\pmod5\) with no restriction on \(t\). In the paired product, cubic and higher terms have valuation at least \(6r\). The quadratic contribution is \(t^2(t+1)^2q^4(S^2-V)/2\), which vanishes at precision \(h\). Both square roots reduce to 1 modulo \(p\), so their sum is a unit. The sign choice in the square-root step is therefore justified, including the exceptional prime.

The exact falling-product splitting is valid in \(\mathbb Q\), including vanishing binomial coefficients. Only factors \(i\) and normalized unit blocks are divided out. For negative upper index \(A\), put \(C=B-A\). At every positive odd scale \(n\),
\[
C\binom{An}{Bn}=(-1)^B(-A)\binom{Cn}{Bn}.
\]
This follows from \(\binom{-a}{b}=(-1)^b\binom{a+b-1}{b}\) and \(u\binom{u-1}{v}=(u-v)\binom uv\), applying the latter at \(u=Cn,v=Bn\) and dividing both sides by \(n\) in \(\mathbb Z\). In the Lean signed transport, first multiply the positive cross-product identity by \((-1)^B(-A)\) and cancel \(C>0\) in \(\mathbb Z\). Reducing to \(\mathbb Z/p^h\mathbb Z\) after cancellation is necessary when \(p\mid C\). The cubic correction is preserved by \(CB(C-B)=AB(A-B)\). The Lean domain split also handles \(0\le A<B\) by exact zero at the two positive scales, and allows \(B=0\).

Summation over the blocks gives the factor \(AB(A-B)\). At the final precision, \(p^3T=0\) permits replacing the lower-scale binomial by its base value only in the correction. The balance identity
\[
B(A-B)\binom AB=A(A-1)\binom{A-2}{B-1}
\]
is exact for all \(A\in\mathbb Z, B\ge1\) by comparing falling products after multiplication by \((B-1)!\). With \(A=m+2,B=k+1\), it cancels both cubic corrections. The stronger first-step congruences in the paper follow from the higher block precision at \(r=1\), using the base values directly.

## Deterministic checks

Run `python3 adversarial_check.py` from this directory. The script uses exact signed binomials, integer products and modular inversions. It passed 60 exact signed cross-product checks with \(p\) or \(p^2\) dividing \(B-A\), 594 signed block checks at the stronger paper-only precision, 766 signed scaled-binomial checks, and 766 checks of the Bala conclusion and the sharper first-level congruences. The tests include \(p=5,r=2\), zero and endpoint cases, and selected positive and negative binomial indices.

## Priority checks

Bajaj's Lemma 4 at commit `bed021c42fcc6daa3e936d413575679bb23c5b4b` directly implies the signed result with the exact block split and factorial balance above. Taking its second parameter as 1 gives \(P_r(t)-1\equiv t(t+1)(P_r(1)-1)/2\). The lower-scale replacement follows from Bajaj's equation (13) at all relevant levels. His PR #72 opened July 30, 2026 at 05:52:52 UTC and merged at 05:53:32 UTC. Both Git timestamps for the immutable head are 05:52:36 UTC. The accepted LeftToSolve A357508 PR #55834 opened November 29, 2026 at 02:50:24 UTC and merged at 04:34:35 UTC. These timestamps were checked independently against the GitHub API. Bajaj's note applies the lemma to other sequences. [Exact Bajaj lemma](https://github.com/rbajaj5/a183068-supercongruence/blob/bed021c42fcc6daa3e936d413575679bb23c5b4b/related-results/BinomialQuotientCancellation.md#lemma-4-universal-quadratic-quotient-cancellation) · [Bajaj PR #72](https://github.com/rbajaj5/a183068-supercongruence/pull/72) · [LeftToSolve PR #55834](https://github.com/lefttosolve2/open-math-agents/pull/55834)

Robert–Zuber's 1995 positive-binomial quotient expansion suffices. Its quintic term includes an exact factor 5 from the difference of fifth powers, so the lower bound on the valuation of its coefficient is \(-1\), including \(p=5\). With the factor \(q^5\) this yields precision \(5r-1\ge3r+3\). For a term of odd degree \(d\ge7\), the bound \(dr-1-v_p(d(d-1))\ge dr-1-d/4\ge5r-1\) follows from \(r\ge2\) and Legendre's factorial valuation. To transfer the quotient argument from positive indices to \(A<0\), use the same exact signed identity above at both adjacent odd scales. This gives equality of the adjacent signed quotient with the positive proxy quotient, with identical cubic factors, and extends the telescoping congruence as well. The transfer also applies to Granville's positive-factorial expansion. These older results provide prior mathematical implications. The priority of an explicit proof or a formalization under the specific OEIS statement remains qualified by the scope of the searches. [Robert–Zuber, pp. 235–238](https://www.numdam.org/item/RSMUP_1995__94__235_0/) · [Granville, Proposition 4 and equation (38)](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/granville.pdf)

## Lean component checks

Compiled `core/GeneralBlocks.lean`, `lead/NatTower.lean`, `math/Algebra.lean`, and `domain/Domain.lean` independently with `lake env lean` from the pinned Formal Conjectures tree and Lean 4.33.1. All four component builds exited zero. The component axiom prints for the two modular block theorems and the signed transport report only `propext`, `Classical.choice`, and `Quot.sound`.

## Final independent Lean verdict

The frozen `BalaSupercongruence.lean` with SHA-256 `427286a735a2dccc7029f47b195891e7049f4506adfc03626b7bd6d242f72795` passed a clean build from a fresh copy using Lean 4.33.1 and Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. `scaled_choose_expansion`, `bala_conjecture`, and `special_a357508` each depend on `propext`, `Classical.choice`, and `Quot.sound` only. A source scan for proof placeholders, custom axioms, and native decision procedures returned no matches.

The literal OEIS definition and conclusion are reproduced directly in `ExactStatement.lean`. Appending this wrapper to the verified snapshot also compiled without warnings and with the same three axioms. The kernel thus checks that the stated sequence and quantifiers match the generalized formal theorem. The archived signed component and the final proof also establish the modular block identity uniformly for the exceptional prime and level.

I further checked the original 1992 Zuber thesis in the university archive. Section 4.3 invokes the classical Kazandzidis valuation in the proof of a Legendre-polynomial congruence. The generic coefficient expansion used in the 1995 route remains supported by Schikhof's 1984 expansion and Robert–Zuber's explicit 1995 computation. [Zuber thesis, §4.3](https://libra.unine.ch/server/api/core/bitstreams/638bdced-4fc1-4f06-ba2c-f876813b695b/content#page=104)
