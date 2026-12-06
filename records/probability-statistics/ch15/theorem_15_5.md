[Probability and Statistics: records](../README.md) / [`ch15`](README.md)

### Theorem 15.5

**Depends on:** Theorem 15.3, Result (15.9 inverse central chi-square moment), Theorem 5.23

**Regime.** Normal initial estimator with mean θ and covariance V, K > 2, and quadratic form with noncentrality λ.

**Delivers.** A convergent series for the expected reciprocal of the noncentral chi-square quadratic form.

**Statement.**
**Theorem 15.5** For $K\gt2$

$$
    J _ {K}=\sum _ {i=0}^{\infty} \frac{e^{-\lambda / 2}}{i!} \frac{(\lambda / 2)^{i}}{K+2 i-2} . \qquad (15.7)
$$

**Referenced equations:**

$$
    f(x)=\sum _ {i=0}^{\infty} \frac{e^{-\lambda / 2}}{i!}\left(\frac{\lambda}{2}\right)^{i} f _ {r+2 i}(x), \quad x\gt0 \qquad (3.4)
$$

**Proof.**
Using the definition (3.4) and integrating term-by-term we find

$$
    J _ {K}=\int _ {0}^{\infty} x^{-1} f _ {K}(x, \lambda) d x=\sum _ {i=0}^{\infty} \frac{e^{-\lambda / 2}}{i!}\left(\frac{\lambda}{2}\right)^{i} \int _ {0}^{\infty} x^{-1} f _ {K+2 i}(x) d x .
$$

The chi-square density satisfies $x^{-1} f _ {r}(x)=(r-2)^{-1} f _ {r-2}(x)$ for $r\gt2$. Thus

$$
    \int _ {0}^{\infty} x^{-1} f _ {r}(x) d x=\frac{1}{r-2} \int _ {0}^{\infty} f _ {r-2}(x) d x=\frac{1}{r-2} .
$$

Making this substitution we find (15.7).

**Note (addendum).** Mathematical completion: Inherits $\widehat{\theta} \sim \mathrm{N}(\theta, 𝑽)$ with $𝑽 \gt 0$, $\lambda = \theta^{\prime}𝑽^{-1}\theta \ge 0$, $Q _ {K} = \widehat{\theta}^{\prime}𝑽^{-1}\widehat{\theta} \sim \chi^{2} _ {K}(\lambda)$ (`Theorem 5.23`, density (3.4) in `Definition (3.19 non-central chi-square distribution)`), and $J _ {K} = 𝔼[Q _ {K}^{-1}]$ from `Theorem 15.3` (using $0^{0} = 1$ at $\lambda = 0$, where only $i = 0$ survives and $J _ {K} = 1/(K - 2)$, matching `Theorem 3.3`). Interchanging $\int _ {0}^{\infty}$ and $\sum _ {i=0}^{\infty}$ in the proof is justified by Bass (2024, Proposition 7.6) (equivalently `Theorem A.25` applied to the increasing partial sums, or Tonelli's theorem, Bass (2024, Theorem 11.3)) because every summand $\frac{e^{-\lambda/2}}{i!}(\frac{\lambda}{2})^{i}x^{-1}f _ {K+2i}(x)$ is nonnegative and measurable on $(0, \infty)$. Moreover, since $K \gt 2$ implies $0 \lt 1/(K + 2i - 2) \le 1/(K - 2)$ for all $i \ge 0$, summing the $\mathop{\mathrm{Poisson}}\nolimits(\lambda/2)$ weights (`Definition (3.6 Poisson distribution)`) and applying Jensen's inequality (`Theorem 2.9`; cf. the analogous Jensen step for the Stein estimator, not James–Stein, in Tsybakov (2009, Lemma 3.10)) to convex $q \mapsto q^{-1}$ on $(0, \infty)$ gives the two-sided sandwich $0 \lt \max\lbrace\frac{e^{-\lambda/2}}{K - 2}, \frac{1}{K + \lambda}\rbrace \le J _ {K} \le \frac{1}{K - 2} \lt \infty$, proving convergence of (15.7), $J _ {K} \gt 0$, and the finite-sample oracle bound $\mathop{\mathrm{mse}}\nolimits[\widetilde{\theta} _ {\mathrm{JS}}] \le K - \frac{(K - 2)^{2}}{K + \lambda} = \frac{K\lambda}{K + \lambda} + \frac{4(K - 1)}{K + \lambda}$ within ${4}$ of `Theorem 15.2`'s oracle risk (companion `hansen_2022_econometrics :: Theorem 28.12`).

**Note.** Part 1 of Theorem 15.3 defines J_K. Section 15.5 sets λ = θ′V⁻¹θ and identifies the distribution being integrated. Section 15.5 Numerical Calculation. Source passage: Ch_15/Ch_15.md, lines 185-189; proof lines 321-333; manuscript p. 308.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch15/ChiSqIdentities.lean#L344-L352). Also: [`theorem_15_5_lower_bounds`](../../../lean/Hansen_PSE/Ch15/SteinAndJamesStein.lean#L739-L824)
