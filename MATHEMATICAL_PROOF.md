# Bala's full signed supercongruence

## Statement

For an integer \(m\), a positive integer \(k\), and a positive integer \(n\), let
\[
u_{m,k}(n)=\binom{(m+2)n}{(k+1)n}
 -\binom{m}{k}\binom{(m+2)n}{n}.
\]
For a signed integral upper index and a nonnegative lower index, use the falling-product binomial coefficient. It is an integer: for \(a<0\) it is \(\binom{a}{b}=(-1)^b\binom{b-a-1}{b}\). For every prime \(p\ge5\) and integer \(r\ge2\),
\[
u_{m,k}(p^r)\equiv u_{m,k}(p^{r-1})\pmod {p^{3r+3}}.
\]
The proof also applies to \(k=0\), when the sequence is identically zero. For nonnegative upper indices with lower indices out of range, the usual zero convention applies. [Bala's formulation](https://oeis.org/A357508) · [Kernel-verified specialization \(m=2,k=1\)](https://github.com/lefttosolve2/open-math-agents/pull/55834)

## Uniform block expansion

Work in \(\mathbb Z_{(p)}\), so a denominator coprime to \(p\) is a unit. Fix \(r\ge1\), set \(q=p^r\), \(U=\{1\le i<q:p\nmid i\}\), and \(d_i=1/(i(q-i))\). Set \(S=\sum_{i\in U}d_i\), \(V=\sum_{i\in U}d_i^2\), and \(T=q^2S\). For every \(t\in\mathbb Z\), put
\[
P_r(t)=\prod_{i\in U}(1+tq/i).
\]
The identity
\[
(1+tq/i)(1+tq/(q-i))=1+t(t+1)q^2d_i
\]
and the involution \(i\mapsto q-i\) give \(P_r(t)^2=\prod_{i\in U}(1+t(t+1)q^2d_i)\).

Reduction modulo \(q\) gives \(d_i\equiv-i^{-2}\) and \(d_i^2\equiv i^{-4}\). Doubling permutes the units modulo \(q\), so \(3\sum i^{-2}=0\bmod q\), hence \(q\mid S\). The same argument with fourth powers gives \(15V=0\bmod q\), hence \(q\mid V\) for \(p\ge7\).

For every odd \(p\) one also has \(p^{r-1}\mid V\). In fact, define \(H_s=\sum_{1\le i<p^s,\ p\nmid i}i^{-4}\). For \(s\ge2\), write the units as \(i=v+jp^{s-1}\) with \(v\) a unit representative modulo \(p^{s-1}\) and \(0\le j<p\). Modulo \(p^s\) the contribution is \(v^{-4}-4jp^{s-1}v^{-5}\). Sum over \(j\), using \(p\mid\sum_{j=0}^{p-1}j\), to get \(H_s\equiv pH_{s-1}\pmod{p^s}\). This proves \(v_p(H_s)\ge s-1\) by induction, and \(V\equiv H_r\pmod q\). For the sole boundary case needed at the target precision, \(p=5,r=2\), it suffices to observe that modulo \(p\) the value of \(d_i^2\) depends only on \(i\bmod p\), and every nonzero class occurs \(p\) times. This treats arbitrary \(t\) in that case.

Put \(h=5r-1\) for \(p=5\) and \(h=5r\) for \(p\ge7\). For \(x=t(t+1)q^2\), every product term of degree at least three in \(x\) vanishes modulo \(p^h\), since \(6r\ge h\). The quadratic term is \(x^2(S^2-V)/2\). Both \(4r+v_p(S^2)\ge6r\) and \(4r+v_p(V)\ge h\), so the quadratic term vanishes as well. Therefore
\[
P_r(t)^2\equiv 1+t(t+1)T
 \equiv \bigl(1+t(t+1)T/2\bigr)^2 \pmod {p^h}
\]
because \(v_p(T)\ge3r\). Both quantities before squaring are \(1\bmod p\). Their sum is a unit, so subtraction of squares yields
\[
P_r(t)\equiv 1+t(t+1)T/2\pmod {p^h}. \tag{1}
\]
The bound \(h\ge3r+3\) holds for every \(r\ge2\); for \(r=1\) this formula still gives \(P_r(t)\equiv1\pmod{p^3}\). Thus (1) needs no separate prime or finite certificate.

## Signed binomial scaling

For \(A\in\mathbb Z\) and \(B\in\mathbb N\), put \(F_{A,B}(n)=\binom{An}{Bn}\). The falling-product definition gives the following equality in \(\mathbb Q\)
\[
F_{A,B}(q)=\prod_{i=1}^{Bq}\frac{(A-B)q+i}{i}.
\]
The factors with \(i\) divisible by \(p\) give \(F_{A,B}(q/p)\) exactly. In the others write \(i=jq+u\), where \(0\le j<B\) and \(u\in U\). This gives the identity
\[
F_{A,B}(q)
 = F_{A,B}(q/p)\prod_{j=0}^{B-1}\frac{P_r(A-B+j)}{P_r(j)}. \tag{2}
\]
Every denominator in this block product is a unit. Formula (2) never divides by a binomial coefficient, so it applies when \(F_{A,B}(q/p)=0\) and when \(A<0\). The empty product handles \(B=0\). Combining (1) with \(T^2=0\bmod p^h\) and
\[
\sum_{j=0}^{B-1}[(A-B+j)(A-B+j+1)-j(j+1)]
 = AB(A-B)
\]
gives the common cubic correction
\[
F_{A,B}(q)\equiv F_{A,B}(q/p)
 \bigl(1+AB(A-B)T/2\bigr)\pmod{p^h}. \tag{3}
\]
The finite sum follows by expanding the summand to \((A-B)(A-B+1+2j)\) and using \(2\sum j=B(B-1)\).

At every level (3) gives \(F_{A,B}(p^r)\equiv F_{A,B}(p^{r-1})\pmod{p^3}\). Hence \(F_{A,B}(p^{r-1})\equiv\binom AB\pmod{p^3}\) by telescoping. For final assembly \(r\ge2\) it is enough to retain (3) modulo \(p^{3r+3}\), where \(p^3T=0\).

## Balanced binomial combinations

For a finite collection of triples \(A_i\in\mathbb Z\), \(B_i\in\mathbb N\), \(c_i\in\mathbb Z\), let \(G(n)=\sum_i c_i F_{A_i,B_i}(n)\) and
\[
W=\sum_i c_i \binom{A_i}{B_i} A_i B_i(A_i-B_i).
\]
Equation (3) and telescoping give the reusable conclusion
\[
G(p^r)-G(p^{r-1})\equiv (T/2)W \pmod {p^{\min(h,\,3r+3)}}. \tag{4}
\]
In particular \(p^3\mid W\) suffices for the full enhanced bound for \(r\ge2\). The formula separates the correction shared by every scaled binomial from the algebraic cancellation specific to a combination.

For Bala, set \(A=m+2\), \(B=k+1\). The falling-product identity
\[
B(A-B)\binom AB=A(A-1)\binom{A-2}{B-1}
\]
holds for every integral \(A\) and \(B\ge1\), including vanishing terms. Indeed, the two sides are \(B\binom AB(A-B)\) and \(A(A-1)\binom{A-2}{B-1}\), both equal to \(A(A-1)\cdots(A-B)/(B-1)!\). Also \(\binom A1=A\). It follows that
\[
AB(A-B)\binom AB
 =\binom{A-2}{B-1} A \cdot 1 \cdot (A-1)\binom A1.
\]
This is \(W=0\) for \(u_{m,k}\). Apply (4) to finish. For \(r=1\), the same reasoning gives \(u_{m,k}(p)\equiv u_{m,k}(1)\pmod{p^5}\) for \(p\ge7\), and modulus \(5^4\) at \(p=5\).

## Reuse and attribution

The uniform result also follows from earlier work. Bajaj's Lemma 4 with its second argument equal to 1 gives \(P_r(t)=1+t(t+1)(P_r(1)-1)/2\) at the required precision. In (2) set \(T=P_r(1)-1\) to obtain precisely (3) modulo \(p^{3r+3}\). The analytic expansion of Robert–Zuber gives an earlier common cubic correction. This note gives a finite-ring proof and a direct reduction to the full family. [Bajaj's Lemma 4 at the dated commit](https://github.com/rbajaj5/a183068-supercongruence/blob/bed021c42fcc6daa3e936d413575679bb23c5b4b/related-results/BinomialQuotientCancellation.md#lemma-4-universal-quadratic-quotient-cancellation) · [Robert–Zuber, pp. 235–238](https://www.numdam.org/item/RSMUP_1995__94__235_0/)

The Lean interface uses Mathlib's `Ring.choose (A : ℤ) B`, which agrees with natural choose on nonnegative upper indices and with the signed falling product elsewhere. The final theorem needs a common correction \(C=T/2\) annihilated by \(p^3\) and the lower congruence modulo \(p^3\). All occurrences of a binomial coefficient in the step identity can remain multiplicative, which avoids division by its residue.
