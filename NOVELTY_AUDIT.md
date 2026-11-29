# A357508 novelty and priority audit

## Findings

- PR #55834 is the earliest public, explicit proof **of the named prime-power statement at \(m=2,k=1\)** located in this audit. It is also the earliest public kernel-checked proof of that exact statement located. The GitHub code search, Palomar search, upstream submission history, indexed literature and OEIS history do not establish an absolute worldwide first.
- Bajaj's publicly dated July 2026 universal quotient lemma already implies the exact statement and Bala's full family by the reduction below. Morita's Taylor expansion, published on **30 July 1975**, is the earliest verified published antecedent and yields the full family with elementary unit-sum estimates. Schikhof's 1984 expansion, Robert–Zuber's 1995 quotient expansion and Granville's 1997 factorial expansion provide other routes. Each includes \(p=5,r=2\). [Morita's original paper and date](https://repository.dl.itc.u-tokyo.ac.jp/records/39763) · [Full 1975 reduction and pre-1984 audit](audit/pre-1984-and-priority.md)
- The accepted Lean proof is a formalization and an independently developed finite-ring proof of the OEIS specialization. The mathematical congruence and the generalization are corollaries of older results. The core midpoint pairing also appears in Aidagulov–Alekseyev's earlier interpolation argument. A first-explicit-specialization or first-formalization claim should be qualified by the search scope. [Accepted PR #55834](https://github.com/lefttosolve2/open-math-agents/pull/55834) · [Bajaj's fixed lemma revision](https://github.com/rbajaj5/a183068-supercongruence/blob/bed021c42fcc6daa3e936d413575679bb23c5b4b/related-results/BinomialQuotientCancellation.md#lemma-4-universal-quadratic-quotient-cancellation) · [Robert–Zuber](https://www.numdam.org/item/RSMUP_1995__94__235_0/)

## Dated public evidence

All exact clock times in this table are UTC. The GitHub pull-request timestamps are server records independent of the time embedded in an author's Git commit.

| Event | Date and evidence |
|---|---|
| Earliest verified analytic antecedent | Morita's *A p-adic analogue of the Γ-function* was received **1975-03-25**, published **1975-07-30**, and gives the relevant Taylor formula on p. 261. [Publisher record](https://repository.dl.itc.u-tokyo.ac.jp/records/39763) · [Original article](https://repository.dl.itc.u-tokyo.ac.jp/record/39763/files/jfs220209.pdf) |
| Bala first enters A357508 | OEIS attributes the sequence to Peter Bala on **2022-10-01**. Revision #16 adds the generalized prime-power conjecture at **2022-10-13 11:26:57**. Revision #18 by N. J. A. Sloane is **2022-10-13 16:58:24**. [OEIS entry](https://oeis.org/A357508) · [OEIS revision history](https://oeis.org/history?seq=A357508) |
| Bala adds the Helou–Terjanian note | Revision #19, **2022-10-22 10:33:38**, marks the earlier one-level assertion as following from Helou–Terjanian §3, Proposition 2. The separate \(r\ge2\) conjecture stays in the entry. [OEIS revision history](https://oeis.org/history?seq=A357508) |
| Bajaj's two specific quotients | Commit c176f6a1 has author time **2026-07-30 03:54:48**, committer time **03:59:07**. PR #65 opened **03:55:44**, merged **04:00:01**. Its published Lemma 4 relates \(P_r(2)\) and \(P_r(1)\). The proof method is generalizable. [Commit](https://github.com/rbajaj5/a183068-supercongruence/commit/c176f6a1a96a814cb2c16d4b77828a7406101933) · [PR #65](https://github.com/rbajaj5/a183068-supercongruence/pull/65) |
| Bajaj's universal version | Commit bed021c4 has both Git times **2026-07-30 05:52:36**. PR #72 opened **05:52:52** with that head and merged at **05:53:32**, merge b1b3514b. Its Lemma 4 quantifies over all integer block parameters. The applications in the note are A357509, A357568 and A364506. The publication identified here is a public GitHub proof note. [Commit](https://github.com/rbajaj5/a183068-supercongruence/commit/bed021c42fcc6daa3e936d413575679bb23c5b4b) · [PR #72](https://github.com/rbajaj5/a183068-supercongruence/pull/72) |
| LeftToSolve registration | #23436 opened **2026-11-28 08:12:25** as a statement submission. #49515 opened **2026-11-29 00:12:59** and merged **02:01:10**, registering only \(m=2,k=1\). [PR #23436](https://github.com/lefttosolve2/open-math-agents/pull/23436) · [PR #49515](https://github.com/lefttosolve2/open-math-agents/pull/49515) |
| Exact Lean proof | Signed commit ed44c5a2 authored and committed **2026-11-29 02:50:20**. PR #55834 opened **02:50:24**, CI succeeded **03:04:22**, and it merged **04:34:35** as 886f78c4. The checker accepted propext, Classical.choice and Quot.sound. These events were on November 28 in California. [PR #55834](https://github.com/lefttosolve2/open-math-agents/pull/55834) · [Signed proof](https://github.com/Govindest/open-math-agents1/commit/ed44c5a22750e8caf634731a9357e11493b2be48) · [Verdict](https://github.com/Govindest/bala-supercongruence/blob/99ff2f4de79a9ebe9fa315fc612185d463c07b37/checker-verdict.json) |

The public repository history was searched for the exact sequence identifier, and the July lemma was read at both immutable revisions. No explicit A357508 application appeared in the Bajaj file or the repository text/history searched. The July theorem is prior art even though it was presented through other applications.

## Exact implication from Bajaj

Use \(\binom ab=\frac1{b!}\prod_{i=0}^{b-1}(a-i)\) for \(a\in\mathbb Z\), \(b\in\mathbb N\). This includes the ordinary zero convention if \(0\le a<b\). Take \(q=p^r\), \(N=q/p\), \(M=3r+3\) and define
\[
P_r(t)=\prod_{\substack{1\le i<q\\p\nmid i}}(1+tq/i),\quad E_r(t)=P_r(t)-1.
\]
Bajaj's Lemma 4, taking its second parameter equal to 1 and dividing by the unit 2, yields \(E_r(t)\equiv t(t+1)E_r(1)/2\pmod{p^M}\). Equation (13) gives \(E_r(t)\equiv0\pmod{p^{3r}}\). Thus products and inverses of these units linearize at precision \(M\), since \(6r\ge M\). Put \(C=E_r(1)/2\), so that \(p^3 C\equiv0\pmod{p^M}\). [Bajaj, (13) and Lemma 4](https://github.com/rbajaj5/a183068-supercongruence/blob/bed021c42fcc6daa3e936d413575679bb23c5b4b/related-results/BinomialQuotientCancellation.md#3-the-cancellation-quotient)

Splitting the exact numerator and denominator of the binomial coefficient into indices divisible by \(p\) and the remaining \(q\)-blocks gives the equality
\[
\binom{Aq}{Bq}=\binom{AN}{BN}
  \prod_{j=0}^{B-1}\frac{P_r(A-B+j)}{P_r(j)}\qquad(A\in\mathbb Z,\ B\in\mathbb N).
\]
It holds when the binomial coefficient vanishes because no division by it has occurred. For the \(p\)-divisible indices \(i=p\ell\), the ratio of the factors is precisely \(((A-B)N+\ell)/\ell\). The other ratios have \(i=jq+u\) with \(u\) a unit. The sum of differences of the quadratic coefficients is \(AB(A-B)\), since the summand is \((A-B)(A-B+2j+1)\). Therefore
\[
\binom{Aq}{Bq}\equiv \binom{AN}{BN}(1+CAB(A-B))\pmod{p^M}. \tag{1}
\]
Equation (13) at every level \(\ge1\) also implies \(\binom{AN}{BN}\equiv\binom AB\pmod{p^3}\) by telescoping. This replaces the lower-scale binomial **inside the correction term** at no loss of precision. Equation (1) applies even when \(p\mid \binom AB\).

Take \(A=m+2\), \(B=k+1\) and \(D=\binom{A-2}{B-1}\). The adjacent difference of \(u(n)=\binom{An}{Bn}-D\binom{An}{n}\) is congruent mod \(p^M\) to
\[
 CA\bigl[B(A-B)\binom AB-D(A-1)A\bigr]=0.
\]
The zero follows from \(B(A-B)\binom AB=A(A-1)\binom{A-2}{B-1}\), a polynomial identity in \(A\). One can multiply both sides by \((B-1)!\) and compare falling products. For \(A=4,B=2\), the two multipliers of \(C\) are \(16\cdot6=96\) and \(2\cdot12\cdot4=96\); this is the registered A357508 specialization. Hence Bajaj's lemma proves the full tower on the entire signed domain. When only ordinary binomials are used, the principal domain is \(m\ge1,\ 1\le k\le m\); the same proof covers the vanishing and endpoint cases.

## Implications of earlier publications

### Morita (1975)

Morita's remark after Theorem 3, p. 261, applied with \(q=p\), gives the coefficient of \(z^d\), for \(d\ge 2\), in \(F(z)=\log_p\langle\Gamma_p(z+1)\rangle\) as
\[
\frac{(-1)^d}{d(d-1)}L_{d-1},\qquad
L_s=\lim_{j\to\infty}p^{-j}\sum_{\substack{1\le u<p^j\\p\nmid u}}u^{-s}.
\]
Write \(S_s(j)\) for the numerator. Lifting the residues one digit gives \(S_s(j+1)\equiv pS_s(j)\pmod{p^{j+1}}\), since the linear term sums to a multiple of \(p^{j+1}\). Consequently \(pL_s\in\mathbb Z_p\). Doubling units gives \(L_2\in\mathbb Z_p\), since 3 is a unit. For odd \(s\), reflection gives \(2S_s(j)\equiv -s p^j S_{s+1}(j)\pmod{p^{2j}}\), so \(v_p(S_s(j))\ge 2j-1\) and \(L_s=0\). The binomial quotient is in \(1+p\mathbb Z_p\) by unit-block cancellation. Its log is \(F(Bp^r+(A-B)p^r)-F(Bp^r)-F((A-B)p^r)\). Its cubic, quintic and remaining terms therefore have the same bounds as in the next section with \(\lambda_n=L_{2n}\). This derives (1) from the 1975 result. The addendum gives the complete reduction and remaining access gaps in the earlier literature. [Morita, §§1–3](https://repository.dl.itc.u-tokyo.ac.jp/record/39763/files/jfs220209.pdf) · [Pre-1984 audit](audit/pre-1984-and-priority.md)

### Schikhof (1984) and Robert–Zuber (1995)

Schikhof's *Ultrametric Calculus*, §58, Lemma 58.1 and the coefficient estimate after it, gives an odd expansion of \(\log\Gamma_p\) on \(p\mathbb Z_p\) with coefficient \(-\lambda_n/[2n(2n+1)]\) in degree \(2n+1\), and \(p\lambda_n\in\mathbb Z_p\). The coefficients are unit Volkenborn integrals of \(u^{-2n}\). Doubling permutes the unit classes mod \(p^s\). For \(n=1\) this makes each inverse-square sum zero mod \(p^s\), because 3 is a unit for \(p\ge5\). The limits defining \(\lambda_1\) are thus integral. Robert–Zuber, pp. 235–238, give the exact binomial-quotient identity in terms of the gamma function, its log expansion (2), the factorization of its quintic term, and the needed bounds explicitly in Lemma 1. [Schikhof publisher record](https://doi.org/10.1017/CBO9780511623844) · [§58 scan](https://ru.djvu.online/file/fq8HQVcVtdccT) · [Robert–Zuber pp. 235–238](https://www.numdam.org/item/RSMUP_1995__94__235_0.pdf) · [zbMATH 0852.11001](https://zbmath.org/0852.11001)

For \(0<B<A\), set \(x=Bp^r\) and \(y=(A-B)p^r\). The logarithm of the adjacent binomial ratio is \(f(x+y)-f(x)-f(y)\) with \(f=\log\Gamma_p\). The cubic term is \(-\lambda_1 xy(x+y)/2\). The quintic term is \(-\lambda_2xy(x+y)(x^2+xy+y^2)/4\), so it has valuation at least \(5r-1\). In particular the apparent denominator 5 in the unexpanded formula cancels, which is essential at \(p=5,r=2\). For \(n\ge3\) the degree-\((2n+1)\) term has valuation at least
\[
 (2n+1)r-1-v_p(2n(2n+1))
 \ \ge\ (2n+1)r-1-(2n+1)/4
 \ \ge\ 5r-1 .
\]
The final inequality uses \(r\ge2\) and \(n\ge3\); the middle one is Legendre's factorial bound. Since \(5r-1\ge3r+3\), exponentiating gives
\[
 \frac{\binom{Ap^r}{Bp^r}}{\binom{Ap^{r-1}}{Bp^{r-1}}}
 \equiv 1-\frac{\lambda_1}{2}p^{3r}AB(A-B)\pmod{p^{3r+3}}.
\]
The square and higher terms of the exponential have valuation at least \(6r\). Equation (1) now follows with \(C=-\lambda_1 p^{3r}/2\). The ordinary cubic bound suffices for the lower-scale congruence also at the initial step. This is a direct corollary of the 1995 article with the elementary coefficient cancellation above. Under Schikhof alone the scaling identity follows directly by cancelling multiples of (p) in the factorials.

For the signed domain, handle \(B=0\), \(A=B\), and \(0\le A<B\) by the constant or zero binomial. If \(A<0\) and \(B>0\), set \(A'=B-A\). For any positive odd \(n\),
\[
\binom{An}{Bn}=(-1)^B\binom{A'n-1}{Bn}
=(-1)^B\frac{-A}{A'}\binom{A'n}{Bn}.
\]
The prefactor is the same at \(n=p^r,p^{r-1}\) and cancels in the exact ratio before reduction. The expansion transfers with the same cubic monomial because \(A'B(A'-B)=AB(A-B)\). This deals with nonunits \(A'\) without requiring their modular inversion, and it also transfers the lower-scale congruence.

### Jacobsthal–Kazandzidis and Granville (1997)

The classical adjacent-scale quotient bound is \(p^{3r+v_p(AB(A-B))}\) for positive binomial parameters at \(p\ge5\). For \(A=4,B=1,2\), the supplied precision is \(3r\). That divisibility alone gives no common normalized residue to cancel. The 1949 Trondheim congress proceedings appeared in 1952. The cited Kazandzidis papers appeared in 1968 and 1969. The 1968 archival scan has explicit unit-factor splitting, including rising and falling products on pp. 8–10, and the \(p^3\) one-step bound there. The original 1952 full text and the later Norwegian Jacobsthal work were not fully checked, so priority before the dated expansions below remains open. [zbMATH on the Trondheim proceedings](https://zbmath.org/0048.27204) · [Kazandzidis 1968 scan](https://hdml.di.ionio.gr/pdfs/journals/994.pdf) · [Kazandzidis 1969 index](https://zbmath.org/0212.38801) · [Granville, equation (5)](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/granville.pdf)

Granville's **full** 1997 formula, Proposition 4 and (38), gives more. Apply it to the three \(p\)-stripped factorials with arguments \(p^{r-1}(A,B,A-B)\) and exponents \((1,-1,-1)\). The degree-3 term again has common factor \(AB(A-B)p^{3r}\). The degree-5 term gains a factor of 5 from \(A^5-B^5-(A-B)^5=5AB(A-B)(A^2-AB+B^2)\). The \(p\)-adic Bernoulli coefficients in (38) have valuation at least \(-1\). For odd \(d\ge7\), the bound \(dr-1-v_p(d(d-1))\ge5r-1\) follows, for instance, from \(v_p(d(d-1))\le d-6\) (at most one factor contributes and \(5^{d-5}>d\)). This gives the same precision as Robert–Zuber. The normalized cubic coefficient is integral by the basic bound applied to the case \(A=2,B=1\), where the cubic monomial factor 2 is a unit and the tail is higher precision. [Granville, equation (38)](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/granville.pdf) · [zbMATH 0903.11005](https://zbmath.org/0903.11005)

### Sun–Wan, Helou–Terjanian, and later interpolation

- Sun–Wan, *On Fleck quotients*, first posted **2006-03-20 19:18 UTC**, v3 **2007-04-30 14:48:26 UTC**, Acta Arith. 127(4), 337–363 (2007). The remark after (1.7) explicitly gives \(a(p)\equiv-2\pmod{p^5}\) for \(p>5\), and Corollary 1.5(i) at \(n=4\) also yields it. The \(r=1\) statement is distinct from Bala's \(r\ge2\) tower. At \(p=5\) the one-step extension mod \(5^5\) is false, since \(a(5)-a(1)=153750\) has valuation 4. [arXiv version history](https://arxiv.org/abs/math/0603462) · [Published article](https://doi.org/10.4064/aa127-4-3) · [zbMATH 1115.11015](https://zbmath.org/1115.11015)
- Helou–Terjanian, *On Wolstenholme's theorem and its converse*, received **2006-05-03**, revised **2007-06-06**, available online **2007-09-24**, J. Number Theory 128(3), 475–499 (**March 2008**). Section 3, Proposition 2(1), supplies common cubic and quintic terms. For the one-step \(p\ge7\) problem the quintic is zero mod \(p^5\), and the same balanced coefficient identity proves \(u(p)\equiv u(1)\pmod{p^5}\). The OEIS annotation refers to that reading. Taken literally for every argument \(n\), it fails at \(m=2,k=1,n=2,p=7\), since \(a(2)-a(1)=16\). In the prime-power substitution \(n=4p^{r-1}\), \(m=Bp^{r-1}\), \(B=1,2\), Proposition 2(1) and Remark 5 give an absolute remainder with precision at least \(6+(r-1)=r+5\), since the lower-scale binomial is a unit. This precision is 7 at \(r=2\), below 9. The additional valuation involving all three arguments is discussed separately by the authors. The stated estimates alone do not give the requisite remainder at precision \(3r+3\). [Journal DOI](https://doi.org/10.1016/j.jnt.2007.06.008) · [Article scan](https://www.academia.edu/57166292/On_Wolstenholme_s_theorem_and_its_converse) · [zbMATH 1236.11003](https://zbmath.org/1236.11003)
- Aidagulov–Alekseyev, *On \(p\)-adic approximation of sums of binomial coefficients*, arXiv v1 **2016-02-08 16:20:24 UTC**, v2 **2018-08-30 17:46:08 UTC**, Russian original (2016), English J. Math. Sci. 233(5), 626–634 (2018). In Theorem 3 take two nodes \(a_1=1,a_2=2\), fixed lower parameter \(b=1\) and argument \(a=t+1\). The interpolation weight on the second node is \(t(t+1)/2\). The modified binomial at the first node is 1 and at the second is \(P_r(1)\), so for \(p\ge7\) the result is \(P_r(t)\equiv1+\binom{t+1}2(P_r(1)-1)\pmod{p^{5r}}\) for \(t\ge0\). The estimates apply to \(t\ge2\), and \(t=0,1\) are identities. This proves the nonnegative family for \(p\ge7\). The theorem's stated prime range with two nodes leaves \(p=5\) outside. Its Lemma 4 already pairs unit factors about their midpoint. Thus the paired-product idea and quotient correction have earlier literature as well as the older analytic proofs. [v1 Theorem 3 and Lemma 4](https://arxiv.org/pdf/1602.02632v1) · [Russian record](https://www.mathnet.ru/eng/fpm1699) · [English journal](https://doi.org/10.1007/s10958-018-3948-0)

## Search boundaries and attribution

The audit compared primary papers and scans, arXiv version histories, zbMATH records, the MathOverflow discussions on Jacobsthal scaling and unit quotients, OEIS revision histories for A357508, A357509 and A357568, the Bajaj repository history, exact GitHub code and PR searches, and Palomar's registry. Exact-identifier and formula searches included English and French, and Chinese and Japanese binomial-congruence terms. The MathOverflow API returned no question for A357508. Exact zbMATH search returned the two papers linked by OEIS. A GitHub code search for A357508 in Lean returned the LeftToSolve statement and proof, and the Palomar query returned no record. The nearby MO sources are independent pointers to established methods, not explicit A357508 proofs. [MO 26137](https://mathoverflow.net/questions/26137/binomial-supercongruences-is-there-any-reason-for-them) · [MO 272263](https://mathoverflow.net/questions/272263/largest-power-of-p-which-divides-f-p-binompn1pn-binompnpn) · [MO 433264](https://mathoverflow.net/questions/433264/binomial-coefficient-congruence-modulo-pn) · [Palomar query](https://data.palomar-registry.org/api/v1/results?q=A357508)

A defensible attribution is **“an independent Lean formalization of the A357508 specialization of Bala's conjecture, which follows from Morita's 1975 Taylor expansion, Robert–Zuber's 1995 ratio expansion and Bajaj's July 2026 public quotient lemma.”** Exact specialization priority is provisional. The full mathematical result should be credited as a corollary. The extended formalization is a separate contribution. It was independently rebuilt with the exact OEIS expression and quantifiers. [Generalized Lean proof and verification](https://github.com/Govindest/bala-supercongruence/blob/99ff2f4de79a9ebe9fa315fc612185d463c07b37/general/STATUS.md) A missing exact phrase or sequence number in a paper is weak evidence, since the applicable theorems use different notation and predate the conjecture.
