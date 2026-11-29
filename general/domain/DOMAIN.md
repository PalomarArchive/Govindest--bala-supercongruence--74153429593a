# Bala's parameter domain and the prime-five boundary

## Exact domain

For every integer \(m\), positive integer \(k\), prime \(p\ge5\), and integer \(r\ge2\), set
\[
u(n)=\binom{(m+2)n}{(k+1)n}-\binom{m}{k}\binom{(m+2)n}{n}.
\]
The conjecture is \(u(p^r)\equiv u(p^{r-1})\pmod{p^{3r+3}}\). Interpret a binomial coefficient with nonnegative lower index by the falling product in its integer upper index. Thus \(\binom{-c}{b}=(-1)^b\binom{c+b-1}{b}\) for \(c>0\). The positive lower indices are automatic because all evaluated \(n\) are positive. The condition \(m\in\mathbb Z\), rather than \(m\ge0\), appears in Bala's October 13, 2022 revision. Mathlib's \(\operatorname{Ring.choose}\) over \(\mathbb Z\) agrees with the falling-product convention. [OEIS A357508 revision history](https://oeis.org/history?seq=A357508) · [Mathlib binomial coefficients](https://leanprover-community.github.io/mathlib4_docs/Mathlib/RingTheory/Binomial.html#Ring.choose)

The boundary \(m=-2\) gives \(u(n)=0\), and \(m=-1\) gives \(u(n)=-(-1)^k\), for all positive \(n\). For \(m\ge0\), \(k=m+1\) gives \(u(n)=1\), and \(k\ge m+2\) gives \(u(n)=0\). Thus the nontrivial natural part has \(1\le k\le m\). All \(m\le-3\), \(k>0\) are included in the signed part. The separate OEIS line modulo \(p^5\) is about \(n=p\) as in its Sun–Wan context. As a statement for all \(n\), it would already fail at \(m=2,\ k=1,\ n=2,\ p=7\), where \(u(2)-u(1)=16\). [OEIS entry](https://oeis.org/A357508) · [Sun–Wan, remark after (1.7)](https://arxiv.org/pdf/math/0603462)

## Signed exact proxy

Write \(A=m+2\) and \(B=k+1\). For \(A<0\), \(B\ge1\), and positive integer \(q\), put \(C=B-A>0\). The signed convention and the adjacent-top identity for natural binomials give
\[
C\binom{Aq}{Bq}
=(-1)^{Bq}C\binom{Cq-1}{Bq}
=(-1)^{Bq}(-A)\binom{Cq}{Bq}.
\]
For the second equality, take \(x=Cq\) and \(y=Bq\) in \(x\binom{x-1}{y}=(x-y)\binom{x}{y}\), and cancel the positive number \(q\) in the integers. If \(q=p^s\) for odd \(p\), the sign \((-1)^{Bq}\) is the same \((-1)^B\) at every level. In particular, \(\binom{Aq}{Bq}/\binom{A(q/p)}{B(q/p)}\) is the natural proxy quotient with \((C,B)\), and \(CB(C-B)=AB(A-B)\).

A formal proof using raw products can avoid division and cancellation modulo a prime power. If natural proxy coefficients \(N_h,N_l\) satisfy \(N_hD=N_lP\) **in the integers**, multiply this equation by \((-1)^B(-A)\), replace via the signed equations at both levels, and cancel the common positive factor \(C\) **in the integers**. This yields \(\binom{Aq}{Bq}D=\binom{A(q/p)}{B(q/p)}P\) exactly. After reduction the proof only cancels the p-free block \(D\), which is a unit. It is invalid to instead cancel \(C\) after reduction without checking whether \(p\mid C\). This same proxy applies to the term with \(B=1\), with its own \(C=1-A\).

An alternative exact formula is available for every signed \(A\) and \(B\ge1\). Set \(q=p^r\) and
\[
P_r(t)=\prod_{\substack{1\le i<q\\p\nmid i}}(1+tq/i).
\]
Then
\[
\binom{Aq}{Bq}
=\binom{Aq/p}{Bq/p}\prod_{j=0}^{B-1}\frac{P_r(A-B+j)}{P_r(j)}.
\]
Indeed, in the falling product \(\prod_{i=1}^{Bq}((A-B)q+i)/i\), the factors \(p\mid i\) give the lower-level binomial. All other factors split into \(B\) consecutive blocks. All block quotients are units over \(\mathbb Z_{(p)}\). This presentation also handles the nonnegative out-of-range case where both binomials vanish.

## Uniform \(p=5,\ r=2\)

Let \(d_i=(i(q-i))^{-1}\). Modulo \(p\), \(d_i^2\equiv i^{-4}\), and each nonzero residue class occurs \(p^{r-1}\) times among the representatives \(1\le i<q\) with \(p\nmid i\). Thus \(\sum_i d_i^2\equiv0\pmod p\) uniformly for every \(r\ge2\). For the sole missing case of the existing pairing lemma, \(p=5,\ r=2\), there is an even simpler certificate. Every \(i^{-4}\equiv1\pmod5\), and there are \(\varphi(25)=20\) units. In the quadratic-truncation term
\[
x^2\left(S^2-\sum_i d_i^2\right),
\qquad x=t(t+1)q^2,\quad S=\sum_i d_i,
\]
we have \(p^8\mid x^2\) and \(p\mid S^2-\sum_i d_i^2\), so it vanishes modulo \(5^9\) for every integer \(t\). The earlier registered theorem used an exact numeric evaluation at one choice of \(m,k\). The fourth-power approach proves the entire parameter range at this prime and level via a small residue lemma. See [the accepted paired-product proof](https://github.com/lefttosolve2/open-math-agents/pull/55834).

## Reproduction

Run python3 check_signed.py. All 1,764 full statements passed across seven \((p,r)\) pairs, \(m=-8,\ldots,12\), and \(k=1,\ldots,12\). This includes 504 cases with negative \(m+2\) and 12 cases of exact valuation 9 among the 252 cases with \(p=5,\ r=2\). Each case also checks the weighted identity, both signed adjacent quotients, both mod-\(p^3\) base congruences, and the exact cross-multiplied negative proxy when applicable. The script checks 371 signed block values, including negative shifts and shifts larger than \(q\), with no floats or probabilistic tests. The finite data check implementation and boundary behavior. The formulas above establish their unbounded scope. [Script](check_signed.py) · [Exact results](exact-results.txt)
