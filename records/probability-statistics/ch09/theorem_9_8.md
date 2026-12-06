[Probability and Statistics: records](../README.md) / [`ch09`](README.md)

### Theorem 9.8

**Depends on:** Result (9.11 expectation equality), Definition 8.1, Theorem A.24

**Regime.** Weak convergence and a uniform first absolute moment bound C.

**Delivers.** The first absolute moment of the limit is at most C.

**Statement.**
**Theorem 9.8** If $Z _ {n} \xrightarrow[d]{ } Z$ and $𝔼\left\vert Z _ {n}\right\vert \leq C$ then $𝔼\vert Z\vert \leq C$.

**Proof.**

We first establish the following Expectation Equality.
For any non-negative random variable $X$ with $𝔼[X]\lt\infty$,

$$
    𝔼[X]=\int _ {0}^{\infty} ℙ[X\gt u] d u . \qquad (9.16)
$$

To show this, let $F(u)$ be the distribution function of $X$ and set $F^{\ast}(u)=1-F(u)$. By integration by parts

$$
    𝔼[X]=\int _ {0}^{\infty} u d F(u)=-\int _ {0}^{\infty} u d F^{\ast}(u)=-\left[u F^{\ast}(u)\right] _ {0}^{\infty}+\int _ {0}^{\infty} F^{\ast}(u) d u=\int _ {0}^{\infty} ℙ[X\gt u] d u .
$$

Let $F _ {n}(u)$ and $F(u)$ be the distribution functions of $\left\vert Z _ {n}\right\vert$ and $\vert Z\vert$. Using (9.16), Definition 8.1, Fatou's Lemma (Theorem A.24), again (9.16), and the bound $𝔼\left\vert Z _ {n}\right\vert \leq C$,

$$
    \begin{aligned}
    𝔼\vert Z\vert & =\int _ {0}^{\infty}(1-F(x)) d x \cr
    & =\int _ {0}^{\infty} \lim _ {n \rightarrow \infty}\left(1-F _ {n}(x)\right) d x \cr
    & \leq \liminf _ {n \rightarrow \infty} \int _ {0}^{\infty}\left(1-F _ {n}(x)\right) d x \cr
    & =\liminf _ {n \rightarrow \infty} 𝔼\left\vert Z _ {n}\right\vert \leq C
    \end{aligned}
$$

as required.

**Note (addendum).** Mathematical completion (resolving circularity, discontinuity set of $F$, and vector extension): The conclusion holds under the weaker hypothesis $\liminf _ {n \to \infty} 𝔼\vert Z _ {n}\vert \le C$ and extends immediately to $ℝ^{k}$-valued random vectors with Euclidean norm $\Vert Z _ {n}\Vert$ (Billingsley (1999, Theorem 3.4); cf. `hansen_2022_econometrics :: Theorem 6.12`). Two measure-theoretic steps in the printed proof require completion: (1) *Avoiding circularity in* $𝔼\vert Z\vert = \int _ {0}^{\infty} (1 - F(x))\thinspace dx$: Line 568 states (9.16) under $𝔼[X] \lt \infty$, which cannot be assumed for $\vert Z\vert$ prior to proving $𝔼\vert Z\vert \le C$; instead, Tonelli's theorem (`Result (9.11 expectation equality)` completion, using Davidson (1994, Theorem 4.21)) establishes $𝔼[X] = \int _ {0}^{\infty} ℙ[X \gt x]\thinspace dx \in [0, \infty]$ unconditionally for *every* nonnegative random variable $X$. (2) *Discontinuity points of* $F$ *in line 585*: By Theorem 8.6, $Z _ {n} \xrightarrow{d} Z$ implies $\vert Z _ {n}\vert \xrightarrow{d} \vert Z\vert$, so Definition 8.1 gives $1 - F _ {n}(x) \to 1 - F(x)$ at every *continuity* point of $F$, not necessarily for all $x \gt 0$ (for $Z _ {n} = 1 + (-1)^{n}/n \to 1$, $1 - F _ {n}(1)$ alternates between ${1}$ and ${0}$ so $\lim _ {n \to \infty} (1 - F _ {n}(1))$ does not exist). Because $F$ is nondecreasing (Theorem 2.2), its jump set $D _ {F}$ is at most countable and hence has Lebesgue measure zero; restricting the integral to $(0, \infty) \setminus D _ {F}$ and applying Fatou's Lemma (Theorem A.24) gives $𝔼\vert Z\vert = \int _ {(0, \infty) \setminus D _ {F}} \lim _ {n \to \infty} (1 - F _ {n}(x))\thinspace dx \le \liminf _ {n \to \infty} \int _ {0}^{\infty} (1 - F _ {n}(x))\thinspace dx = \liminf _ {n \to \infty} 𝔼\vert Z _ {n}\vert \le C$ (alternatively, on $ℝ^{k}$, $𝔼[\Vert Z\Vert \wedge M] = \lim _ {n \to \infty} 𝔼[\Vert Z _ {n}\Vert \wedge M] \le \liminf _ {n \to \infty} 𝔼\Vert Z _ {n}\Vert \le C$ by Billingsley (1999, Theorem 2.1), and $M \uparrow \infty$ via Theorem A.25).

**Note.** Section 9.7 Convergence of Moments. Source passage: Ch_09/Ch_09.md, lines 229-229; proof lines 566-591; manuscript p. 183.

**Note (references).** (1) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, New York: Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962) (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch09/UniformIntegrabilityAndMoments.lean#L986-L1022). Also: [`theorem_9_8_liminf`](../../../lean/Hansen_PSE/Ch09/UniformIntegrabilityAndMoments.lean#L1024-L1059)
