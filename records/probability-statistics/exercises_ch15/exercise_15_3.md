[Probability and Statistics: records](../README.md) / [`exercises_ch15`](README.md)

### Exercise 15.3

**Depends on:** Theorem 15.4

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 15.3** For scalar $X \sim \mathrm{\nobreakspace N}\left(\theta, \sigma^{2}\right)$ use Stein’s Lemma to calculate the following:

(a) $𝔼[g(X)(X-\theta)]$ for scalar continuous $g(x)$.

(b) $𝔼\left[X^{3}(X-\theta)\right]$.

(c) $𝔼[\sin (X)(X-\theta)]$.

(d) $𝔼[\exp (t X)(X-\theta)]$.

(e) $𝔼\left[\left(\frac{X}{1+X^{2}}\right)(X-\theta)\right]$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\sigma^{2} \gt 0$ so $V^{-1} = (\sigma^{2})^{-1}$ in `Theorem 15.4` is well-defined (and $t \in ℝ$ in part (d)). In part (a), mere continuity of $g : ℝ \to ℝ$ (`Definition A.12`) is insufficient for Stein's Lemma (`Theorem 15.4`; Chen, Goldstein and Shao (2011, Lemma 2.1); Tsybakov (2009, Lemma 3.6))—for example, if $\theta = 0$, $\sigma^{2} = 1$, and $g$ is the continuous Cantor–Lebesgue singular function extended by ${0}$ on $(-\infty, 0]$ and ${1}$ on $[1, \infty)$ (Bass (2024, Theorem 14.16)), then $g^{\prime}(x) = 0$ Lebesgue-almost everywhere yet $g(X)X \ge X\mathbb{1}\lbrace X \ge 1\rbrace \ge 0$ gives $𝔼[g(X)X] \ge \int _ {1}^{\infty}x\phi(x)\thinspace dx = \phi(1) \gt 0$. Read $g$ locally absolutely continuous on $ℝ$ with $𝔼\vert g(X)\vert \lt \infty$ and $𝔼\vert g^{\prime}(X)\vert \lt \infty$ (all satisfied by the $C^{\infty}$ functions in parts (b)–(e)).

**Note.** Section 15.10 Exercises. Source passage: Ch_15/Ch_15.md, lines 454-464; manuscript p. 315.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Chen, L.H.Y., Goldstein, L. and Shao, Q.-M. (2011). "Normal Approximation by Stein's Method." Probability and Its Applications. Springer-Verlag Berlin Heidelberg. · [DOI 10.1007/978-3-642-15007-4](https://doi.org/10.1007/978-3-642-15007-4) · ISBN 978-3-642-15006-7 (3) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)
