# A357508 priority addendum

This addendum to [the main audit](../../NOVELTY_AUDIT.md) checks primary sources from before 1984. Morita's 1975 paper supplies the Taylor expansion from which Bala's full prime-power family follows, with elementary valuation arguments. No earlier explicit proof of the named \(m=2,k=1\) case or earlier machine-checked proof was located. The 1952 Jacobsthal proceedings remain the most important incompletely inspected source.

## Morita's 1975 expansion implies the full family

Yasuo Morita, *A p-adic analogue of the Γ-function*, J. Fac. Sci. Univ. Tokyo Sect. IA Math. 22(2), 255–266, received 25 March 1975 (p. 266) and published 30 July 1975 (university record). The definition is in §1, the averaging functionals are in §2, and the Taylor formula is in the first remark after Theorem 3 (p. 261). [University of Tokyo original scan](https://repository.dl.itc.u-tokyo.ac.jp/record/39763/files/jfs220209.pdf) · [Publisher metadata](https://repository.dl.itc.u-tokyo.ac.jp/records/39763) · [CiNii record](https://cir.nii.ac.jp/crid/1390853649532240000).

For \(p\ge5\), write
\[
 F(z)=\log_p\left\langle\Gamma_p(z+1)\right\rangle,\qquad
 S_s(j)=\sum_{\substack{1\le u<p^j\\p\nmid u}}u^{-s},\qquad
 L_s=\lim_{j\to\infty}p^{-j}S_s(j).
\]
Morita uses the unsigned factorial at positive integers. The logarithm kills the usual sign, so this convention has no effect here. In his notation, specialize \(q=p\) and \(A(u)=u(\log u-1)\). For \(m\ge2\), his degree-\(m\) coefficient becomes
\[
 [z^m]F(z)=\frac{(-1)^m}{m(m-1)}L_{m-1}.
\]
In fact the derivative \(A^{(m)}(u)=(-1)^m(m-2)!\,u^{1-m}\) is inserted in \(\mathfrak M_{\omega^{1-m}}\), and \(\omega(u)^{1-m}\langle u\rangle^{1-m}=u^{1-m}\). The averaging definition may start at \(p^{j+1}\) for these characters, which just shifts the index in \(L_s\). The expansion converges for \(|z|_p<1\).

The necessary precision follows directly from the unit sums.

1. For \(j\ge1\), lift the representatives \(u\) mod \(p^j\) to \(u+vp^j\) for \(0\le v<p\). Expansion modulo \(p^{j+1}\) gives \(S_s(j+1)\equiv pS_s(j)\pmod{p^{j+1}}\). The linear term sums to zero because \(p\mid\sum_v v\), and the remaining terms contain \(p^{2j}\). Thus \(v_p(S_s(j))\ge j-1\) by induction, which proves \(pL_s\in\mathbb Z_p\).
2. For \(s=2\), multiplication by 2 permutes the units mod \(p^j\), and \(1-2^{-2}\) is a unit. Thus \(S_2(j)\equiv0\pmod{p^j}\) and \(L_2\in\mathbb Z_p\).
3. If \(s\) is odd, the permutation \(u\mapsto p^j-u\) gives \(2S_s(j)\equiv-s p^j S_{s+1}(j)\pmod{p^{2j}}\). By the first estimate, \(v_p(S_s(j))\ge2j-1\) and therefore \(L_s=0\). All even-degree Taylor terms vanish.

For \(0<B<A\) and \(q=p^r\), put \(x=Bq\), \(y=(A-B)q\). Cancelling the \(p\)-multiple factors in the three factorials gives
\[
 \log_p\frac{\binom{Aq}{Bq}}{\binom{Aq/p}{Bq/p}}
 =F(x+y)-F(x)-F(y).
\]
The quotient belongs to \(1+p\mathbb Z_p\), since the three \(p\)-stripped factorials consist of complete unit blocks whose counts cancel. The linear term cancels, and the cubic term is \(-L_2xy(x+y)/2\). The quintic term is \(-L_4xy(x+y)(x^2+xy+y^2)/4\), of valuation at least \(5r-1\) even when \(p=5\). For odd degree \(d\ge7\), the valuation is at least \(dr-1-v_p(d(d-1))\), which is at least \(5r-1\) for \(r\ge2\). Indeed \(v_p(d(d-1))\le v_p(d!)\le(d-1)/4\) and \((d-5)r\ge(d-1)/4\). Since \(5r-1\ge3r+3\) and the higher terms of the exponential have valuation at least \(6r\), this gives
\[
 \frac{\binom{Ap^r}{Bp^r}}{\binom{Ap^{r-1}}{Bp^{r-1}}}
 \equiv 1-\frac{L_2}{2}p^{3r}AB(A-B)\pmod{p^{3r+3}}.
\]
This is the same common cubic correction as the 1995 Robert–Zuber expansion. Both initial-step binomials agree with their unscaled values modulo \(p^3\) by the ordinary Jacobsthal congruence, or by the same log series with \(r=1\). Hence the balanced polynomial identity in the main audit gives the full conclusion. The signed extension follows by reflection. For \(A<0\), \(A'=B-A\) gives
\[
 \binom{Aq}{Bq}=(-1)^B\frac{-A}{A'}\binom{A'q}{Bq},\qquad
 A'B(A'-B)=AB(A-B).
\]
The fixed rational prefactor cancels exactly before passage to congruences. The generalized binomial coefficients themselves are integers. For \(A\ge0\), zero binomials and boundary values are handled directly. Thus the full implication includes \(p=5,r=2\), all integer \(m\), and every positive integer \(k\).

## Earlier and contemporary related literature

- **Jacobsthal in the 1949 Trondheim proceedings, printed 1952.** The National Library of Norway has a digitized proceedings record with geographic access restricted to Norway. The journal review describes Jacobsthal's result as a Bernoulli congruence for \(\binom{pm}{pn}-\binom mn\), with only a proof outline, and gives no exact precision for that part. The original pages for that contribution were unavailable in this audit. The textbook form of Jacobsthal's estimate gives only \(p^{3r}\) in the A357508 example. A proof of the target's full implication from the original proceedings would have to identify its uniform leading residue and check the remainder. [National Library of Norway](https://www.nb.no/items/d2da0f05a7701161ddeb1020b312385b) · [Contemporaneous zbMATH review](https://zbmath.org/0048.27204).
- **Carlitz, 1953**, *A theorem of Glaisher*, §4 equations (4.3) and (4.7) give a cubic Bernoulli correction for factorial coefficients at precision \(p^4\), including a formula comparing a prime-power multinomial with its unscaled value. The stated precision is fixed and does not imply the \(3r+3\) prime-power tower. [Original paper](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/A74A2239142E9F07668DB28C2ECDC252/S0008414X00043996a.pdf/a-theorem-of-glaisher.pdf).
- **Trakhtman, 1974**, *On the divisibility of certain differences consisting of binomial coefficients*, Dokl. Akad. Nauk Arm. SSR 59(1), 10–16. The archive records 15 July 1974 and restricts access to the scan. The zbMATH review reports Bernoulli corrections and exact valuations for \(\binom{p^{h(n+1)}}{p^{hn}}-\binom{p^{hn}}{p^{h(n-1)}}\). Those arguments are powers of \(p\), so the reviewed statements give no instance at \(A=4,B=1,2\). Gessel's 1983 paper refers to these results. The full text and the 1987 follow-up are unverified. [Primary bibliographic record](https://arar.sci.am/dlibra/publication/48363/edition/43369) · [Contemporaneous zbMATH review](https://zbmath.org/0306.05003) · [1987 record](https://zbmath.org/0656.10008).
- **Diamond, 1977**, *The p-adic log gamma function and p-adic Euler constants*, describes his \(G_p\) as a different function from \(\log\Gamma_p\). It is part of the analytic background. [AMS original paper](https://www.ams.org/tran/1977-233-00/S0002-9947-1977-0498503-9/S0002-9947-1977-0498503-9.pdf).
- **Barsky, January 1981**, *On Morita's p-adic gamma function*, Math. Proc. Cambridge Philos. Soc. 89(1), 23–27, DOI 10.1017/S030500410005790X. The accessible publisher extract gives the Dwork analyticity connection. The Cambridge date 24 October 2008 records online publication of the older issue. The complete primary article was unavailable, and Barsky's formulas are discussed by Dwork in the 1981–82 seminar. Both postdate Morita's Taylor formula. [Cambridge publisher text](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/74FC091A6DD8ACBC0D63E0D397C7F431/S030500410005790Xa.pdf/on_moritas_padic_gamma_function.pdf) · [Dwork seminar original](https://www.numdam.org/item/GAU_1981-1982__9_3_A6_0/).
- **Gessel, 1 August 1983**, *Some congruences for generalized Euler numbers*, Thm. 2.2, pp. 691–692. For \(p\ge5\) this is the absolute Jacobsthal modulus \(p^{v_p(ab(a-b))+v_p(\binom{a/p}{b/p})}\). For \(a=4p^r,b=Bp^r,B=1,2\), the binomial factor is a unit, so this precision is \(3r\). Its proof expands unit-factor products, but the theorem yields no canceled residue at \(3r+3\). Gessel points to Jacobsthal and Trakhtman for Bernoulli refinements. [Author's copy](https://people.brandeis.edu/~gessel/homepage/papers/gen-eul.pdf) · [Publisher's issue date](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/some-congruences-for-generalized-euler-numbers/6FDF773305A616726011446F143B592F).

## Priority categories

Morita's 1975 theorem and its published Taylor formula are the earliest source verified here from which the full Bala family follows. The reduction above is an inference from that work. Morita's paper makes no explicit A357508 assertion. The later Robert–Zuber expansion and Bajaj Lemma 4 remain readily citable sources for the same implication. The earliest located named, explicit tower solution and exact kernel-checked proof are PR #55834, subject to the main report's search boundaries. Exact indexed searches for A357508 with Lean, Coq, Isabelle and Agda found the OEIS record and the LeftToSolve artifacts without another proof of the named theorem. Those searches establish a qualified priority claim. [OEIS A357508](https://oeis.org/A357508) · [LeftToSolve PR #55834](https://github.com/lefttosolve2/open-math-agents/pull/55834).
