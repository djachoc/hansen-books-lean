[Probability and Statistics: records](../README.md) / [`ch09`](README.md)

### Result (9.11 expectation equality)

**Depends on:** none

**Regime.** Nonnegative random variable with finite expectation.

**Delivers.** Expectation as the integral of the upper-tail probability.

**Statement.**
We first establish the following Expectation Equality.
For any non-negative random variable $X$ with $𝔼[X]\lt\infty$,

$$
    𝔼[X]=\int _ {0}^{\infty} ℙ[X\gt u] d u . \qquad (9.16)
$$

**Proof.**
To show this, let $F(u)$ be the distribution function of $X$ and set $F^{\ast}(u)=1-F(u)$. By integration by parts

$$
    𝔼[X]=\int _ {0}^{\infty} u d F(u)=-\int _ {0}^{\infty} u d F^{\ast}(u)=-\left[u F^{\ast}(u)\right] _ {0}^{\infty}+\int _ {0}^{\infty} F^{\ast}(u) d u=\int _ {0}^{\infty} ℙ[X\gt u] d u .
$$

**Note (addendum).** Mathematical completion (Stieltjes boundary justification, unconditional Tonelli proof, and $L^{p}$ layer-cake formula): In the printed Stieltjes proof under $X \ge 0$ and $𝔼[X] \lt \infty$, any point mass at $u = 0$ contributes $0 \cdot ℙ[X = 0] = 0$, so $𝔼[X] = \int _ {(0, \infty)} u\thinspace dF(u)$; on $(0, M]$, Riemann-Stieltjes integration by parts gives $\int _ {(0, M]} u\thinspace dF(u) = -MF^{\ast}(M) + \int _ {0}^{M} F^{\ast}(u)\thinspace du$, where $0 \le MF^{\ast}(M) = Mℙ[X \gt M] \le 𝔼[X\mathbb{1}\lbrace X \gt M\rbrace] \to 0$ as $M \to \infty$ by `Definition (9.5 integrable random variable)` (Theorem A.26) while $\int _ {0}^{M} F^{\ast}(u)\thinspace du \uparrow \int _ {0}^{\infty} ℙ[X \gt u]\thinspace du$ by Theorem A.25. More generally (cf. `hansen_2022_econometrics :: Result (Expectation Equality B.26)` and `MeasureTheory.lintegral_eq_lintegral_meas_lt` in `Mathlib`), writing $X(\omega) = \int _ {0}^{\infty} \mathbb{1}\lbrace X(\omega) \gt u\rbrace\thinspace du$ for all $\omega \in \Omega$ and applying Tonelli's theorem (Davidson (1994, Theorem 4.21)) on $(\Omega \times (0, \infty), ℱ \otimes ℬ((0, \infty)), ℙ \otimes \lambda)$ to the product-measurable indicator $(\omega, u) \mapsto \mathbb{1}\lbrace X(\omega) \gt u\rbrace$ (measurable via $\lbrace X \gt u\rbrace = \bigcup _ {q \in ℚ _ {\gt0}} (\lbrace X \gt q\rbrace \times (0, q)){}$) establishes $𝔼[X] = \int _ {0}^{\infty} ℙ[X \gt u]\thinspace du = \int _ {0}^{\infty} ℙ[X \ge u]\thinspace du \in [0, \infty]$ unconditionally for *every* nonnegative random variable $X \ge 0$ (as needed when Theorem 9.8 applies (9.16) to $\vert Z\vert$), and substituting $X^{p} = \int _ {0}^{\infty} pu^{p-1}\mathbb{1}\lbrace X \gt u\rbrace\thinspace du$ yields $𝔼[X^{p}] = \int _ {0}^{\infty} pu^{p-1}ℙ[X \gt u]\thinspace du$ for every $p \gt 0$.

**Note.** The integration-by-parts calculation inside the proof of Theorem 9.8 ends before the CDFs of the convergent sequence are introduced. Section 9.11 Technical Proofs. Source passage: Ch_09/Ch_09.md, lines 567-572; proof lines 574-578; manuscript p. 190.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch09/UniformIntegrabilityAndMoments.lean#L75-L85). Also: [`result_9_11_expectation_equality_le_rpow`](../../../lean/Hansen_PSE/Ch09/UniformIntegrabilityAndMoments.lean#L87-L113), [`result_9_11_expectation_equality_lintegral`](../../../lean/Hansen_PSE/Ch09/UniformIntegrabilityAndMoments.lean#L66-L73)
