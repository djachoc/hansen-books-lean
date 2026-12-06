[Probability and Statistics: records](../README.md) / [`ch15`](../ch15.md) / part 2 of 2

### Theorem 15.4

**Depends on:** none

**Regime.** Multivariate normal X with mean θ and covariance V and an absolutely continuous vector function g.

**Delivers.** Stein’s identity relating a normal cross moment to the expected trace of the derivative.

**Statement.**
**Theorem 15.4 Stein’s Lemma**. If $X \sim \mathrm{\nobreakspace N}(\theta, 𝑽)$ and $g(x): ℝ^{K} \rightarrow ℝ^{K}$ is absolutely continuous then

$$
    𝔼\left[g(X)^{\prime} 𝑽^{-1}(X-\theta)\right]=𝔼\left[\mathop{\mathrm{tr}}\nolimits\left(\frac{\partial}{\partial x} g(X)^{\prime}\right)\right] .
$$

**Proof.**
For simplicity assume $𝑽=𝑰 _ {K}$.

Since the multivariate normal density is $\phi(x)=(2 \pi)^{-K / 2} \exp \left(-x^{\prime} x / 2\right)$ then

$$
    \frac{\partial}{\partial x} \phi(x-\theta)=-(x-\theta) \phi(x-\theta) .
$$

By integration by parts

$$
    \begin{aligned}
    𝔼\left[g(X)^{\prime}(X-\theta)\right] & =\int g(x)^{\prime}(x-\theta) \phi(x-\theta) d x \cr
    & =-\int g(x)^{\prime} \frac{\partial}{\partial x} \phi(x-\theta) d x \cr
    & =\int \mathop{\mathrm{tr}}\nolimits\left(\frac{\partial}{\partial x} g(x)^{\prime}\right) \phi(x-\theta) d x \cr
    & =𝔼\left[\mathop{\mathrm{tr}}\nolimits\left(\frac{\partial}{\partial x} g(X)^{\prime}\right)\right] .
    \end{aligned}
$$

This is the stated result.

**Note (addendum).** Mathematical completion: Both the statement and the proof omit essential conditions and steps (Stein (1981, Lemma 1); Tsybakov (2009, Lemma 3.6); Chen, Goldstein and Shao (2011, Lemma 2.1)): (1) *Complete hypotheses*: Assume $𝑽 \gt 0$, $g : ℝ^{K} \to ℝ^{K}$ has a representative locally absolutely continuous on almost every line parallel to each coordinate axis (the weak-derivative / ACL property; Bass (2024, Theorem 14.16)), $𝔼\Vert g(X)\Vert \lt \infty$, and $𝔼\Vert\frac{\partial}{\partial x}g(X)^{\prime}\Vert \lt \infty$ (where $[\frac{\partial}{\partial x}g(x)^{\prime}] _ {ab} = \partial g _ {b}(x)/\partial x _ {a}$ per `Definition A.14`). Smoothness or local absolute continuity alone without integrability is false: for $K = 1$, $X \sim \mathrm{N}(0, 1)$, and $g(x) = \Phi(x)/\phi(x) \in C^{\infty}(ℝ)$, $[g(x)\phi(x)]^{\prime} = \phi(x)$ gives $\int _ {-\infty}^{\infty}(g^{\prime}(x) - xg(x))\phi(x)\thinspace dx = 1 \ne 0$ because $\lim _ {x \to +\infty}g(x)\phi(x) = 1$ fails to vanish (and $𝔼\vert Xg(X)\vert = 𝔼\vert g^{\prime}(X)\vert = \infty$). (2) *Rigorous coordinate proof for* $𝑽 = 𝑰 _ {K}$: Centering $Z = X - \theta \sim \mathrm{N}(0, 𝑰 _ {K})$ and setting $\tilde{g}(z) = g(\theta + z)$, fix $j \in \lbrace1, \dots, K\rbrace$. Averaging $\vert\tilde{g} _ {j}(z _ {-j}, 0)\vert \le \vert\tilde{g} _ {j}(z _ {-j}, u)\vert + \int _ {-1}^{1}\vert\partial _ {j}\tilde{g} _ {j}(z _ {-j}, t)\vert\thinspace dt$ over $u \in [-1, 1]$ against $\phi _ {1}(u)\thinspace du$ gives $𝔼\vert\tilde{g} _ {j}(Z _ {-j}, 0)\vert \le (2\Phi(1) - 1)^{-1}𝔼\vert\tilde{g} _ {j}(Z)\vert + \sqrt{2\pi e}\thinspace 𝔼\vert\partial _ {j}\tilde{g} _ {j}(Z)\vert \lt \infty$, so $𝔼[Z _ {j}\tilde{g} _ {j}(Z _ {-j}, 0)] = 𝔼[Z _ {j}]𝔼[\tilde{g} _ {j}(Z _ {-j}, 0)] = 0$. For a.e. $z _ {-j}$, Bass (2024, Theorem 14.16) gives $\tilde{g} _ {j}(z) - \tilde{g} _ {j}(z _ {-j}, 0) = \int _ {0}^{z _ {j}}\partial _ {j}\tilde{g} _ {j}(z _ {-j}, t)\thinspace dt$. Using $\int _ {t}^{\infty}z _ {j}\phi _ {1}(z _ {j})\thinspace dz _ {j} = \phi _ {1}(t)$ ($t \gt 0$) and $\int _ {-\infty}^{t}(-z _ {j})\phi _ {1}(z _ {j})\thinspace dz _ {j} = \phi _ {1}(t)$ ($t \lt 0$), Tonelli's theorem (Bass (2024, Theorem 11.3)) and then Fubini's theorem (`Theorem A.23`) yield $𝔼\vert Z _ {j}(\tilde{g} _ {j}(Z) - \tilde{g} _ {j}(Z _ {-j}, 0))\vert \le 𝔼\vert\partial _ {j}\tilde{g} _ {j}(Z)\vert \lt \infty$ and $𝔼[\tilde{g} _ {j}(Z)Z _ {j}] = 𝔼[\partial _ {j}\tilde{g} _ {j}(Z)]$; summing over $j = 1, \dots, K$ gives $𝔼[g(X)^{\prime}(X - \theta)] = 𝔼[\mathop{\mathrm{tr}}\nolimits(\frac{\partial}{\partial x}g(X)^{\prime})]$. (3) *Completing the omitted general-*$𝑽$ *case*: Since the nondegenerate Gaussian density is strictly positive on compact balls, ACL plus $𝔼\Vert g(X)\Vert + 𝔼\Vert\frac{\partial}{\partial x}g(X)^{\prime}\Vert \lt \infty$ implies $g \in W^{1,1} _ {\mathrm{loc}}(ℝ^{K}; ℝ^{K})$, which is invariant under invertible affine maps. With $𝑽^{1/2} \gt 0$ from Horn and Johnson (2012, Theorem 7.2.6), set $Z = 𝑽^{-1/2}(X - \theta) \sim \mathrm{N}(0, 𝑰 _ {K})$ (`Theorem 5.15`) and $h(z) = 𝑽^{-1/2}g(\theta + 𝑽^{1/2}z) \in W^{1,1} _ {\mathrm{loc}}(ℝ^{K}; ℝ^{K})$, whose weak Jacobian satisfies $\frac{\partial}{\partial z}h(z)^{\prime} = 𝑽^{1/2}(\frac{\partial}{\partial x}g(\theta + 𝑽^{1/2}z)^{\prime})𝑽^{-1/2}$ a.e. Applying the $𝑰 _ {K}$ result to $(Z, h)$ and `Result (A.11 cyclic property of trace)` gives $𝔼[g(X)^{\prime}𝑽^{-1}(X - \theta)] = 𝔼[h(Z)^{\prime}Z] = 𝔼[\mathop{\mathrm{tr}}\nolimits(\frac{\partial}{\partial z}h(Z)^{\prime})] = 𝔼[\mathop{\mathrm{tr}}\nolimits(𝑽^{1/2}\frac{\partial}{\partial x}g(X)^{\prime}𝑽^{-1/2})] = 𝔼[\mathop{\mathrm{tr}}\nolimits(\frac{\partial}{\partial x}g(X)^{\prime})]$.

**Note.** The book proves the displayed identity for identity covariance by integration by parts. Section 15.4 James-Stein Shrinkage Estimator. Source passage: Ch_15/Ch_15.md, lines 167-171; proof lines 300-319; manuscript p. 308.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Chen, L.H.Y., Goldstein, L. and Shao, Q.-M. (2011). "Normal Approximation by Stein's Method." Probability and Its Applications. Springer-Verlag Berlin Heidelberg. · [DOI 10.1007/978-3-642-15007-4](https://doi.org/10.1007/978-3-642-15007-4) · ISBN 978-3-642-15006-7 (3) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (4) Stein, Charles M. (1981): “Estimation of the mean of a multivariate normal distribution,” *The Annals of Statistics*, 9, 1135-1151. · [DOI 10.1214/aos/1176345632](https://doi.org/10.1214/aos/1176345632) (5) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch15/SteinAndJamesStein.lean#L57-L107). Also: [`theorem_15_4_lipschitz`](../../../lean/Hansen_PSE/Ch15/SteinAndJamesStein.lean#L26-L38), [`theorem_15_4_contDiff`](../../../lean/Hansen_PSE/Ch15/SteinAndJamesStein.lean#L40-L55)

---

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

---

### Definition (15.7 positive-part James-Stein estimator)

**Depends on:** Definition (15.4 James-Stein estimator)

**Statement.**
The simple James-Stein estimator has the odd property that it can “over-shrink”. When $\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}\lt K-2$ then $\widetilde{\theta}$ has the opposite sign from $\widehat{\theta}$. This does not make sense and suggests that further improvements can be made. The standard solution is to use “positive-part” trimming by bounding the shrinkage weight (15.4) below one. This estimator can be written as

$$
    \begin{aligned}
    \widetilde{\theta}^{+} & = \begin{cases}\tilde{\theta}, & \widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta} \geq K-2 \cr
    0, & \widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}\lt K-2\end{cases} \cr
    & =\left(1-\frac{K-2}{\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}}\right) _ {+} \widehat{\theta}
    \end{aligned}
$$

where $(a) _ {+}=\max [a, 0]$ is the “positive-part” function. Alternatively, it can be written as

$$
    \widetilde{\theta}^{+}=\widehat{\theta}-\left(\frac{K-2}{\hat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}}\right) _ {1} \widehat{\theta}
$$

where $(a) _ {1}=\min [a, 1]$.

**Referenced equations:**

$$
    \widehat{w}=\frac{K}{K+\widehat{\lambda}}=\frac{K}{\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}} . \qquad (15.4)
$$

**Note (printed slip).** The text describes positive-part trimming as bounding “the shrinkage weight (15.4)” below one. The weight in (15.4) has numerator $K$; the weight bounded in the two displays that follow is $(K-2) /(\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta})$, the one in the James-Stein estimator (15.6).

**Note (addendum).** Mathematical completion: Introduced by Baranchik (1964) (cf. Lehmann and Casella (1998, Section 5.5); Tsybakov (2009, Section 3.4.2); companion `hansen_2022_econometrics :: Definition (28.22 positive-part James-Stein estimator)`). Assuming $𝑽 \gt 0$ and $K \gt 2$, for any $\widehat{\theta} \ne 0$ set $a = (K - 2)/(\widehat{\theta}^{\prime}𝑽^{-1}\widehat{\theta}) \gt 0$; the scalar identity $1 - \min[a, 1] = \max[1 - a, 0] = (1 - a) _ {+}$ verifies that all three displayed expressions agree on $\lbrace\widehat{\theta} \ne 0\rbrace$. Setting $\widetilde{\theta}^{+} = 0$ on $\lbrace\widehat{\theta}^{\prime}𝑽^{-1}\widehat{\theta} \lt K - 2\rbrace$ removes the origin singularity of $\widetilde{\theta}$: in whitened coordinates $z = 𝑽^{-1/2}x$ ($c = K - 2 \gt 0$), $z \mapsto (1 - c/\Vert z\Vert^{2}) _ {+}z$ vanishes on $\lbrace\Vert z\Vert^{2} \le c\rbrace$, is continuous across $\lbrace\Vert z\Vert^{2} = c\rbrace$, and on $\lbrace\Vert z\Vert^{2} \gt c\rbrace$ has symmetric Jacobian $(1 - c/\Vert z\Vert^{2})𝑰 _ {K} + \frac{2c}{\Vert z\Vert^{4}}zz^{\prime}$ with eigenvalues $1 - c/\Vert z\Vert^{2} \in (0, 1)$ and $1 + c/\Vert z\Vert^{2} \in (1, 2)$, making $\widetilde{\theta}^{+}$ globally ${2}$-Lipschitz in the $𝑽^{-1/2}$-norm on $ℝ^{K}$. Nevertheless, because $\widetilde{\theta}^{+}$ has a derivative kink along $\lbrace\widehat{\theta}^{\prime}𝑽^{-1}\widehat{\theta} = K - 2\rbrace$, it remains inadmissible and is strictly dominated by smooth generalized Bayes estimators (Brown (1971); Strawderman (1971); Lehmann and Casella (1998, p. 357)).

**Note.** Section 15.7 Positive Part Estimator. Source passage: Ch_15/Ch_15.md, lines 209-225; manuscript p. 310.

**Note (references).** (1) Baranchik, Alvin J. (1964): “Multiple regression and estimation of the mean of a multivariate normal distribution,” Technical Report 51, Department of Statistics, Stanford University. · No DOI, ISBN or JSTOR identifier found. (2) Brown, L. D. (1971). "Admissible estimators, recurrent diffusions, and insoluble boundary value problems." The Annals of Mathematical Statistics, 42(3), 855-903. https://doi.org/10.1214/aoms/1177693318. (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (4) Lehmann, Erich L. and George Casella (1998): *Theory of Point Estimation*, Second Edition, Springer. · [DOI 10.1007/b98854](https://doi.org/10.1007/b98854) (5) Strawderman, William E. (1971): “Proper Bayes minimax estimators of the multivariate normal mean,” *The Annals of Mathematical Statistics*, 42, 385-388. · [DOI 10.1214/aoms/1177693528](https://doi.org/10.1214/aoms/1177693528) (6) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)

---

### Theorem 15.6

**Depends on:** Definition (15.7 positive-part James-Stein estimator), Definition (15.4 James-Stein estimator), Definition (15.2 weighted mean squared error)

**Regime.** Normal initial estimator with mean θ and covariance V, K > 2 and James-Stein coefficient K−2, inherited: Theorem 15.3.

**Delivers.** Strictly smaller weighted MSE for the positive-part estimator than for the unadjusted James-Stein estimator.

**Statement.**
**Theorem 15.6** Under the assumptions of Theorem 15.3

$$
    \mathop{\mathrm{mse}}\nolimits\left[\widetilde{\theta}^{+}\right]\lt\mathop{\mathrm{mse}}\nolimits[\widetilde{\theta}] . \qquad (15.8)
$$

**Proof.**
It will be convenient to denote $Q _ {K}=\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}$. Observe that

$$
    \begin{aligned}
    (\widetilde{\theta}-\theta)^{\prime} 𝑽^{-1}(\widetilde{\theta}-\theta)-\left(\widetilde{\theta}^{+}-\theta\right)^{\prime} 𝑽^{-1}\left(\widetilde{\theta}^{+}-\theta\right) & =\widetilde{\theta}^{\prime} 𝑽^{-1} \widetilde{\theta}-\widetilde{\theta}^{+\prime} 𝑽^{-1} \widetilde{\theta}^{+}-2 \theta^{\prime}\left(\widetilde{\theta}-\widetilde{\theta}^{+}\right) \cr
    & =\left(\widetilde{\theta}^{\prime} 𝑽^{-1} \widetilde{\theta}-\widetilde{\theta}^{+\prime} 𝑽^{-1} \widetilde{\theta}^{+}-2 \theta^{\prime}\left(\widetilde{\theta}-\widetilde{\theta}^{+}\right)\right) \mathbb{1}\left\lbrace Q _ {K}\lt K-2\right\rbrace \cr
    & =\left(\widetilde{\theta}^{\prime} 𝑽^{-1} \widetilde{\theta}-2 \theta^{\prime} \widetilde{\theta}\right) \mathbb{1}\left\lbrace Q _ {K}\lt K-2\right\rbrace \cr
    & \geq 2 \theta^{\prime} \widetilde{\theta} \mathbb{1}\left\lbrace Q _ {K}\lt K-2\right\rbrace \cr
    & =2 \theta^{\prime} \widehat{\theta}\left(1-\frac{(K-2)}{Q _ {K}}\right) \mathbb{1}\left\lbrace Q _ {K}\lt K-2\right\rbrace \cr
    & \geq 0 .
    \end{aligned}
$$

The second equality holds because the expression is identically zero on the event $Q _ {K} \geq K-2$. The third equality holds because $\widetilde{\theta}^{+}=0$ on the event $Q _ {K}\lt K-2$. The first inequality is strict unless $\widetilde{\theta}=0$ which is a probability zero event. The following equality substitutes the definition of $\widetilde{\theta}$. The final inequality is the fact that $(K-2) / Q _ {K}\gt1$ on the event $Q _ {K} \geq K-2$.

Taking expectations we find mse $[\widetilde{\theta}]-$ mse $\left[\widetilde{\theta}^{+}\right]\gt0$ as claimed.

**Note (printed slip).** In the proof, the first line of the displayed chain prints the cross term as $-2 \theta^{\prime}(\widetilde{\theta}-\widetilde{\theta}^{+})$. Expanding the two quadratic forms on the left, which are weighted by $𝑽^{-1}$, gives $-2 \theta^{\prime} 𝑽^{-1}(\widetilde{\theta}-\widetilde{\theta}^{+})$; the $𝑽^{-1}$ is likewise missing after $\theta^{\prime}$ in the four lines that follow.

**Note (printed slip).** In the proof, the fourth line of the displayed chain is printed as $\geq 2 \theta^{\prime} \widetilde{\theta} \mathbb{1}\left\lbrace Q _ {K}\lt K-2\right\rbrace$. Dropping the nonnegative quadratic form from the third line leaves the cross term with its minus sign, $\geq-2 \theta^{\prime} \widetilde{\theta} \mathbb{1}\left\lbrace Q _ {K}\lt K-2\right\rbrace$, and the fifth line inherits the same missing sign.

**Note (printed slip).** The explanation after the displayed chain says the final inequality holds because $(K-2) / Q _ {K}\gt1$ “on the event $Q _ {K} \geq K-2$”. The ratio exceeds one on the event $Q _ {K}\lt K-2$, which is the event in the indicator.

**Note (addendum).** The proof presents its chain as holding for every realisation and then takes expectations. With the cross term read as $-2 \theta^{\prime} 𝑽^{-1} \widetilde{\theta}$, the last step (${\geq 0}$) needs $\theta^{\prime} 𝑽^{-1} \widehat{\theta} \geq 0$ on the event $Q _ {K}\lt K-2$, which is not guaranteed: when $\theta^{\prime} 𝑽^{-1} \widehat{\theta}\lt-(K-2-Q _ {K}) / 2$ on that event, the loss of $\widetilde{\theta}$ is smaller than the loss of $\widetilde{\theta}^{+}$. The realisation-by-realisation inequality therefore fails, so (15.8), which compares expectations, is not established by the printed argument.

**Note (addendum).** Mathematical completion (valid proof of $\mathop{\mathrm{mse}}\nolimits[\widetilde{\theta}^{+}] \lt \mathop{\mathrm{mse}}\nolimits[\widetilde{\theta}]$): Complementing the addendum diagnosing the failure of the printed pointwise inequality on $\lbrace Q _ {K} \lt K - 2\rbrace$, a valid expectation proof (Baranchik (1964); Lehmann and Casella (1998, Theorem 5.5.4); Tsybakov (2009, Lemma 3.9) and Tsybakov (2009, Lemma A.6); companion `hansen_2022_econometrics :: Theorem 28.13`) proceeds as follows. Let $𝑽 \gt 0$, $z = 𝑽^{-1/2}\widehat{\theta} \sim \mathrm{N}(\mu, 𝑰 _ {K})$ with $\mu = 𝑽^{-1/2}\theta$ (`Theorem 5.15`), and $Q _ {K} = \widehat{\theta}^{\prime}𝑽^{-1}\widehat{\theta} = \Vert z\Vert^{2}$. On $\lbrace Q _ {K} \ge K - 2\rbrace$, $\widetilde{\theta}^{+} = \widetilde{\theta}$, so the weighted loss difference $\Delta(z) := (\widetilde{\theta} - \theta)^{\prime}𝑽^{-1}(\widetilde{\theta} - \theta) - (\widetilde{\theta}^{+} - \theta)^{\prime}𝑽^{-1}(\widetilde{\theta}^{+} - \theta)$ is zero; on the open ball $B = \lbrace z \in ℝ^{K} : 0 \lt \Vert z\Vert^{2} \lt K - 2\rbrace$, $\widetilde{\theta}^{+} = 0$ and $\widetilde{\theta} = -(\frac{K - 2}{\Vert z\Vert^{2}} - 1)𝑽^{1/2}z$, so expanding properly (retaining $𝑽^{-1}$ and the minus sign) gives $\Delta(z) = \widetilde{\theta}^{\prime}𝑽^{-1}\widetilde{\theta} - 2\theta^{\prime}𝑽^{-1}\widetilde{\theta} = \Vert z\Vert^{2}(\frac{K - 2}{\Vert z\Vert^{2}} - 1)^{2} + 2(\frac{K - 2}{\Vert z\Vert^{2}} - 1)(\mu^{\prime}z)$. For $K \gt 2$, both terms are integrable on $B$ since $\Vert z\Vert^{2}(\frac{K - 2}{\Vert z\Vert^{2}} - 1)^{2} \le (K - 2)^{2}\Vert z\Vert^{-2}$, $2(\frac{K - 2}{\Vert z\Vert^{2}} - 1)\vert\mu^{\prime}z\vert \le 2(K - 2)\Vert\mu\Vert\thinspace\Vert z\Vert^{-1}$, and $𝔼[\Vert z\Vert^{-2}] = J _ {K} \lt \infty$ (`Theorem 15.3`). Because $K \gt 2$, $B$ has positive Gaussian measure and the first term is strictly positive throughout $B$, giving $𝔼[\Vert z\Vert^{2}(\frac{K - 2}{\Vert z\Vert^{2}} - 1)^{2}\mathbb{1} _ {B}(z)] \gt 0$. For the second term, $B = -B$ is symmetric around the origin; substituting $z \mapsto -z$ and averaging the two integrals against $\phi(z - \mu) = (2\pi)^{-K/2}e^{-(\Vert z\Vert^{2} + \Vert\mu\Vert^{2})/2}e^{\mu^{\prime}z}$ gives $𝔼[2(\frac{K - 2}{\Vert z\Vert^{2}} - 1)(\mu^{\prime}z)\mathbb{1} _ {B}(z)]$ ${} = \int _ {B}(\frac{K - 2}{\Vert z\Vert^{2}} - 1)(\mu^{\prime}z)(\phi(z - \mu) - \phi(-z - \mu))\thinspace dz$ ${} = 2(2\pi)^{-K/2}e^{-\Vert\mu\Vert^{2}/2}\int _ {B}(\frac{K - 2}{\Vert z\Vert^{2}} - 1)e^{-\Vert z\Vert^{2}/2}(\mu^{\prime}z)\sinh(\mu^{\prime}z)\thinspace dz$ ${} \ge 0$, since $\frac{K - 2}{\Vert z\Vert^{2}} - 1 \gt 0$ on $B$ and $u\sinh u \ge 0$ for all $u \in ℝ$ (strictly ${\gt 0}$ a.e. when ${\theta \ne 0}$; cf. Tsybakov (2009, Lemma A.6)'s conditional identity $\mu _ {1}𝔼[z _ {1} \mid z _ {1}^{2} = a^{2}] = a\mu _ {1}\tanh(a\mu _ {1}) \gt 0$, which holds for any shrinkage constant $c \gt 0$). Summing the two expectations establishes $\mathop{\mathrm{mse}}\nolimits[\widetilde{\theta}] - \mathop{\mathrm{mse}}\nolimits[\widetilde{\theta}^{+}] = 𝔼[\Delta(z)] \gt 0$ for every $\theta \in ℝ^{K}$.

**Note.** Section 15.7 Positive Part Estimator. Source passage: Ch_15/Ch_15.md, lines 231-235; proof lines 335-350; manuscript p. 310.

**Note (references).** (1) Baranchik, Alvin J. (1964): “Multiple regression and estimation of the mean of a multivariate normal distribution,” Technical Report 51, Department of Statistics, Stanford University. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Lehmann, Erich L. and George Casella (1998): *Theory of Point Estimation*, Second Edition, Springer. · [DOI 10.1007/b98854](https://doi.org/10.1007/b98854) (4) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch15/PositivePartDominance.lean#L218-L612)

---

### Theorem 15.7

**Depends on:** Definition (15.7 positive-part James-Stein estimator), Definition (15.4 James-Stein estimator), Definition (15.2 weighted mean squared error), Theorem 15.4, Result (15.9 noncentral chi-square density recurrence), Theorem 5.23

**Regime.** Normal initial estimator with mean θ and covariance V, K > 2 and James-Stein coefficient K−2, inherited: Theorem 15.3.

**Delivers.** An exact positive-part MSE in terms of unadjusted MSE and chi-square distribution functions.

**Statement.**
**Theorem 15.7** Under the assumptions of Theorem 15.3

$$
    \begin{aligned}
    \mathop{\mathrm{mse}}\nolimits\left[\widetilde{\theta}^{+}\right] & =\mathop{\mathrm{mse}}\nolimits[\widetilde{\theta}]-2 K F _ {K}(K-2, \lambda)+K F _ {K+2}(K-2, \lambda)+\lambda F _ {K+4}(K-2, \lambda) \cr
    & +(K-2)^{2} \sum _ {i=0}^{\infty} \frac{e^{-\lambda / 2}}{i!}\left(\frac{\lambda}{2}\right)^{i} \frac{F _ {K+2 i-2}(K-2)}{K+2 i-2}
    \end{aligned}
$$

where $F _ {r}(x)$ and $F _ {r}(x, \lambda)$ are the distribution functions of the central chi-square and non-central chi-square, respectively.

**Referenced equations:**

$$
    f(x)=\sum _ {i=0}^{\infty} \frac{e^{-\lambda / 2}}{i!}\left(\frac{\lambda}{2}\right)^{i} f _ {r+2 i}(x), \quad x\gt0 \qquad (3.4)
$$

**Proof.**
It will be convenient to denote $Q _ {K}=\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta} \sim \chi _ {K}^{2}(\lambda)$. The estimator can be written as

$$
    \widetilde{\theta}^{+}=\widehat{\theta}-\frac{(K-2)}{Q _ {K}} \widehat{\theta}-h(\widehat{\theta})
$$

where

$$
    h(x)=x\left(1-\frac{(K-2)}{x^{\prime} 𝑽^{-1} x}\right) \mathbb{1}\left\lbrace x^{\prime} 𝑽^{-1} x\lt K-2\right\rbrace .
$$

Observe that

$$
    \begin{aligned}
    \mathop{\mathrm{tr}}\nolimits\left(\frac{\partial}{\partial x} h(x)^{\prime}\right) & =\mathop{\mathrm{tr}}\nolimits\left(𝑰 _ {K}\left(1-\frac{K-2}{x^{\prime} 𝑽^{-1} x}\right)-2\left(\frac{K-2}{\left(x^{\prime} 𝑽^{-1} x\right)^{2}}\right) 𝑽^{-1} x x^{\prime}\right) \mathbb{1}\left\lbrace x^{\prime} 𝑽^{-1} x\lt K-2\right\rbrace \cr
    & =\left(K-\frac{(K-2)^{2}}{x^{\prime} 𝑽^{-1} x}\right) \mathbb{1}\left\lbrace x^{\prime} 𝑽^{-1} x\lt K-2\right\rbrace .
    \end{aligned}
$$

Using these expressions, the definition of $\widetilde{\theta}$, and expanding the quadratic,

$$
    \begin{aligned}
    \mathop{\mathrm{mse}}\nolimits\left[\widetilde{\theta}^{+}\right] & =𝔼\left[(\widetilde{\theta}-\theta)^{\prime} 𝑽^{-1}(\widetilde{\theta}-\theta)\right] \cr
    & +𝔼\left[h(\widehat{\theta})^{\prime} 𝑽^{-1} h(\widehat{\theta})\right] \cr
    & +𝔼\left[\frac{2(K-2)}{Q _ {K}} \widehat{\theta}^{\prime} 𝑽^{-1} h(\widehat{\theta})\right] \cr
    & -2 𝔼\left[h(\widehat{\theta})^{\prime} 𝑽^{-1}(\widehat{\theta}-\theta)\right] .
    \end{aligned}
$$

We evaluate the four terms. We have

$$
    \begin{aligned}
    𝔼\left[(\tilde{\theta}-\theta)^{\prime} 𝑽^{-1}(\tilde{\theta}-\theta)\right] & =\mathop{\mathrm{mse}}\nolimits[\tilde{\theta}] \cr
    𝔼\left[h(\widehat{\theta})^{\prime} 𝑽^{-1} h(\widehat{\theta})\right] & =𝔼\left[\left(Q _ {K}-2(K-2)+\frac{(K-2)^{2}}{Q _ {K}}\right) \mathbb{1}\left\lbrace Q _ {K}\lt K-2\right\rbrace\right] \cr
    𝔼\left[\frac{2(K-2)}{Q _ {K}} \widehat{\theta}^{\prime} 𝑽^{-1} h(\widehat{\theta})\right] & =𝔼\left[\left(2(K-2)-2 \frac{(K-2)^{2}}{Q _ {K}}\right) \mathbb{1}\left\lbrace Q _ {K}\lt K-2\right\rbrace\right] \cr
    𝔼\left[h(\widehat{\theta})^{\prime} 𝑽^{-1}(\widehat{\theta}-\theta)\right] & =𝔼\left[\left(K-\frac{(K-2)^{2}}{Q _ {K}}\right) \mathbb{1}\left\lbrace Q _ {K}\lt K-2\right\rbrace\right]
    \end{aligned}
$$

the last using Stein’s Lemma. Summing we find

$$
    \begin{aligned}
    \mathop{\mathrm{mse}}\nolimits\left[\widetilde{\theta}^{+}\right] & =\mathop{\mathrm{mse}}\nolimits[\tilde{\theta}]-𝔼\left[\left(2 K-Q _ {K}-\frac{(K-2)^{2}}{Q _ {K}}\right) \mathbb{1}\left\lbrace Q _ {K}\lt K-2\right\rbrace\right] \cr
    & =\mathop{\mathrm{mse}}\nolimits[\widetilde{\theta}]-2 K F _ {K}(K-2, \lambda)+\int _ {0}^{K-2} x f _ {K}(x, \lambda) d x+(K-2)^{2} \int _ {0}^{K-2} x^{-1} f _ {K}(x, \lambda) d x . \qquad (15.11)
    \end{aligned}
$$

By manipulating the definition of the non-central chi-square density (3.4) we can show the identity

$$
    f _ {K}(x, \lambda)=\frac{K}{x} f _ {K+2}(x, \lambda)+\frac{\lambda}{x} f _ {K+4}(x, \lambda) . \qquad (15.12)
$$

This allows us to calculate that

$$
    \begin{aligned}
    \int _ {0}^{K-2} x f _ {K}(x, \lambda) d x & =K \int _ {0}^{K-2} f _ {K+2}(x, \lambda) d x+\lambda \int _ {0}^{K-2} f _ {K+4}(x, \lambda) d x \cr
    & =K F _ {K+2}(K-2, \lambda)+\lambda F _ {K+4}(K-2, \lambda) .
    \end{aligned}
$$

Writing out the non-central chi-square density (3.4) and applying (15.12) with $\lambda=0$ we calculate that

$$
    \begin{aligned}
    \int _ {0}^{K-2} x^{-1} f _ {K}(x, \lambda) d x & =\sum _ {i=0}^{\infty} \frac{e^{-\lambda / 2}}{i!}\left(\frac{\lambda}{2}\right)^{i} \int _ {0}^{K-2} x^{-1} f _ {K+2 i}(x) d x \cr
    & =\sum _ {i=0}^{\infty} \frac{e^{-\lambda / 2}}{i!}\left(\frac{\lambda}{2}\right)^{i} \frac{1}{K+2 i-2} \int _ {0}^{K-2} f _ {K+2 i-2}(x) d x \cr
    & =\sum _ {i=0}^{\infty} \frac{e^{-\lambda / 2}}{i!}\left(\frac{\lambda}{2}\right)^{i} \frac{F _ {K+2 i-2}(K-2)}{K+2 i-2} .
    \end{aligned}
$$

Together we have shown that

$$
    \begin{aligned}
    \mathop{\mathrm{mse}}\nolimits\left[\widetilde{\theta}^{+}\right] & =\mathop{\mathrm{mse}}\nolimits[\tilde{\theta}]-2 K F _ {K}(K-2, \lambda)+K F _ {K+2}(K-2, \lambda)+\lambda F _ {K+4}(K-2, \lambda) \cr
    & +(K-2)^{2} \sum _ {i=0}^{\infty} \frac{e^{-\lambda / 2}}{i!}\left(\frac{\lambda}{2}\right)^{i} \frac{F _ {K+2 i-2}(K-2)}{K+2 i-2}
    \end{aligned}
$$

as claimed.

**Note (printed slip).** In the proof, the display for $\mathop{\mathrm{tr}}\nolimits\left(\frac{\partial}{\partial x} h(x)^{\prime}\right)$ prints the second term inside the trace with a minus sign, $-2\left(\frac{K-2}{\left(x^{\prime} 𝑽^{-1} x\right)^{2}}\right) 𝑽^{-1} x x^{\prime}$. Differentiating $h$ gives that term with a plus sign, and it is the plus sign that yields the second line of the display, $K-(K-2)^{2} /(x^{\prime} 𝑽^{-1} x)$.

**Note (addendum).** Mathematical completion: Two analytical steps in the exact positive-part risk derivation (cf. Judge and Bock (1978, Theorem 8.3.1); Egerton and Laycock (1982); companion `hansen_2022_econometrics :: Theorem 28.13` and `hansen_2022_econometrics :: Theorem 28.17`) require justification under $𝑽 \gt 0$ and $K \gt 2$ (alongside restoring $+2(\frac{K - 2}{(x^{\prime}𝑽^{-1}x)^{2}})𝑽^{-1}xx^{\prime}$ noted in the printed slip): (1) *Applying Stein's Lemma (`Theorem 15.4`) to* $h(x) = x(1 - (K - 2)/(x^{\prime}𝑽^{-1}x))\mathbb{1}\lbrace x^{\prime}𝑽^{-1}x \lt K - 2\rbrace$: Differentiating inside an indicator $\mathbb{1}\lbrace x^{\prime}𝑽^{-1}x \lt c\rbrace$ fails in general because a jump across $\lbrace x^{\prime}𝑽^{-1}x = c\rbrace$ adds a surface boundary integral (contrast the discontinuous post-model-selection estimator in `hansen_2022_econometrics :: Theorem 28.10`). Here no boundary term appears only because the factor $1 - (K - 2)/(x^{\prime}𝑽^{-1}x)$ vanishes on $\lbrace x^{\prime}𝑽^{-1}x = K - 2\rbrace$, making $h(x) = -x((K - 2)/(x^{\prime}𝑽^{-1}x) - 1) _ {+}$ continuous across the ellipsoid $\lbrace x^{\prime}𝑽^{-1}x = K - 2\rbrace$. To handle both the kink on that ellipsoid and the pole at $x = 0$, define $h _ {\epsilon}(x) = -x((K - 2)/(x^{\prime}𝑽^{-1}x + \epsilon) - 1) _ {+}$ for $0 \lt \epsilon \lt K - 2$. Then $h _ {\epsilon}$ is globally Lipschitz with compact support $\lbrace x^{\prime}𝑽^{-1}x \le K - 2 - \epsilon\rbrace$, so `Theorem 15.4` (Tsybakov (2009, Lemma 3.6)) applies directly to $h _ {\epsilon}$ with weak divergence $\mathop{\mathrm{tr}}\nolimits(\frac{\partial}{\partial x}h _ {\epsilon}(x)^{\prime}) = [K(1 - \frac{K - 2}{q + \epsilon}) + \frac{2(K - 2)q}{(q + \epsilon)^{2}}]\mathbb{1}\lbrace q \lt K - 2 - \epsilon\rbrace$ where $q = x^{\prime}𝑽^{-1}x$. Since $\vert h _ {\epsilon}(\widehat{\theta})^{\prime}𝑽^{-1}(\widehat{\theta} - \theta)\vert \le (K - 2)Q _ {K}^{-1/2}\Vert 𝑽^{-1/2}(\widehat{\theta} - \theta)\Vert \in L^{1}$, $ℙ[Q _ {K} = K - 2] = 0$, and $\vert\mathop{\mathrm{tr}}\nolimits(\frac{\partial}{\partial x}h _ {\epsilon}(\widehat{\theta})^{\prime})\vert \le K + (K + 2)(K - 2)/Q _ {K} \in L^{1}$ for $K \gt 2$, the Dominated Convergence Theorem (`Theorem A.26`; Bass (2024, Theorem 7.9)) as ${\epsilon \downarrow 0}$ yields $𝔼[h(\widehat{\theta})^{\prime}𝑽^{-1}(\widehat{\theta} - \theta)] = 𝔼[(K - (K - 2)^{2}/Q _ {K})\mathbb{1}\lbrace Q _ {K} \lt K - 2\rbrace]$. (2) *Series integration on* $(0, K - 2)$: Interchanging $\int _ {0}^{K-2}$ and $\sum _ {i=0}^{\infty}$ holds by Bass (2024, Proposition 7.6) / `Theorem A.25` applied to the increasing partial sums of the nonnegative summands, and applying `Result (15.9 noncentral chi-square density recurrence)` (15.12) at $\lambda = 0$ with degree of freedom $K + 2i - 2 \gt 0$ (valid for all $i \ge 0$ since $K \gt 2$) yields $x^{-1}f _ {K+2i}(x) = (K + 2i - 2)^{-1}f _ {K+2i-2}(x)$.

**Note.** Section 15.5 identifies λ = θ′V⁻¹θ as the noncentrality of the quadratic form. Section 15.7 Positive Part Estimator. Source passage: Ch_15/Ch_15.md, lines 239-248; proof lines 352-438; manuscript p. 310.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Egerton, M. F. and P. J. Laycock (1982): “An explicit formula for the risk of James-Stein estimators,” *Canadian Journal of Statistics*, 10, 199-205. · [DOI 10.2307/3556182](https://doi.org/10.2307/3556182) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (4) Judge, George G. and M. E. Bock (1978): *The Statistical Implications of Pre-Test and Stein-Rule Estimators in Econometrics*, North-Holland. · [ISBN 0-7204-0729-X](https://openlibrary.org/isbn/072040729X) (5) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch15/PositivePartExactRisk.lean#L618-L650). Also: [`theorem_15_7_part_a`](../../../lean/Hansen_PSE/Ch15/PositivePartExactRisk.lean#L44-L246), [`theorem_15_7_part_b`](../../../lean/Hansen_PSE/Ch15/PositivePartExactRisk.lean#L330-L616)

---

### Result (15.9 inverse central chi-square moment)

**Depends on:** none

**Regime.** Central chi-square density with r > 2 degrees of freedom.

**Delivers.** The inverse first moment equals 1/(r−2).

**Statement.**

$$
    \int _ {0}^{\infty} x^{-1} f _ {r}(x) d x=\frac{1}{r-2} \int _ {0}^{\infty} f _ {r-2}(x) d x=\frac{1}{r-2} .
$$

**Proof.**
The chi-square density satisfies $x^{-1} f _ {r}(x)=(r-2)^{-1} f _ {r-2}(x)$ for $r\gt2$. Thus

$$
    \int _ {0}^{\infty} x^{-1} f _ {r}(x) d x=\frac{1}{r-2} \int _ {0}^{\infty} f _ {r-2}(x) d x=\frac{1}{r-2} .
$$

**Note (addendum).** Mathematical completion: Writing the central $\chi^{2} _ {r}$ density (`Definition (3.16 chi-square distribution)`, equation (3.2)) on $(0, \infty)$ as $f _ {r}(x) = \frac{1}{2^{r/2}\Gamma(r/2)}x^{r/2 - 1}e^{-x/2}$ and applying item 2 of `Theorem A.28` ($\Gamma(r/2) = (\frac{r}{2} - 1)\Gamma(\frac{r}{2} - 1) = \frac{r - 2}{2}\Gamma(\frac{r - 2}{2})$ for $r \gt 2$) gives $x^{-1}f _ {r}(x) = \frac{x^{(r-2)/2 - 1}e^{-x/2}}{2 \cdot 2^{(r-2)/2}\frac{r - 2}{2}\Gamma(\frac{r - 2}{2})} = \frac{1}{r - 2}f _ {r-2}(x)$; integrating over $(0, \infty)$ uses $\int _ {0}^{\infty}f _ {r-2}(x)\thinspace dx = 1$ since $r - 2 \gt 0$ (completing the omitted proof of `Theorem 3.3` and the unnumbered exercise noted in Tsybakov (2009, Theorem 3.3)). Conversely, for $0 \lt r \le 2$, $x^{-1}f _ {r}(x) \ge \frac{e^{-1/2}}{2^{r/2}\Gamma(r/2)}x^{-1}$ on $(0, 1]$, so $\int _ {0}^{\infty}x^{-1}f _ {r}(x)\thinspace dx = +\infty$.

**Note.** The preceding sentence supplies the density identity. The display integrates it over the positive half-line. Here f_r is the central chi-square density with r degrees of freedom. Section 15.9 Technical Proofs. Source passage: Ch_15/Ch_15.md, lines 329-331; proof lines 327-331; manuscript p. 312.

**Note (references).** (1) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch15/ChiSqIdentities.lean#L58-L136). Also: [`result_15_9_inverse_central_chi_square_moment_not_integrable`](../../../lean/Hansen_PSE/Ch15/ChiSqIdentities.lean#L138-L205)

---

### Result (15.9 noncentral chi-square density recurrence)

**Depends on:** none

**Regime.** Noncentral chi-square density at positive x with K degrees of freedom and noncentrality λ.

**Delivers.** A recurrence expressing the density through the densities with K+2 and K+4 degrees of freedom.

**Statement.**

$$
    f _ {K}(x, \lambda)=\frac{K}{x} f _ {K+2}(x, \lambda)+\frac{\lambda}{x} f _ {K+4}(x, \lambda) . \qquad (15.12)
$$

**Referenced equations:**

$$
    f(x)=\sum _ {i=0}^{\infty} \frac{e^{-\lambda / 2}}{i!}\left(\frac{\lambda}{2}\right)^{i} f _ {r+2 i}(x), \quad x\gt0 \qquad (3.4)
$$

**Proof.**
By manipulating the definition of the non-central chi-square density (3.4) we can show the identity

$$
    f _ {K}(x, \lambda)=\frac{K}{x} f _ {K+2}(x, \lambda)+\frac{\lambda}{x} f _ {K+4}(x, \lambda) . \qquad (15.12)
$$

**Note (addendum).** Mathematical completion (omitted proof of (15.12)): For any $r \gt 0$ and $x \gt 0$, item 2 of `Theorem A.28` ($\Gamma(\frac{r + 2}{2}) = \frac{r}{2}\Gamma(\frac{r}{2}){}$) implies $\frac{r}{x}f _ {r+2}(x) = \frac{r}{x}\frac{x^{r/2}e^{-x/2}}{2^{(r+2)/2}\frac{r}{2}\Gamma(r/2)} = f _ {r}(x)$. Expanding $f _ {K+2}(x, \lambda)$ and $f _ {K+4}(x, \lambda)$ via `Definition (3.19 non-central chi-square distribution)` (3.4) for $K \gt 0$, $x \gt 0$, and ${\lambda \ge 0}$ (with $0^{0} := 1$ at $\lambda = 0$; companion `hansen_2022_econometrics :: Theorem 28.16`) gives $\frac{K}{x}f _ {K+2}(x, \lambda) + \frac{\lambda}{x}f _ {K+4}(x, \lambda) = \sum _ {i=0}^{\infty}\frac{e^{-\lambda/2}}{i!}(\frac{\lambda}{2})^{i}\frac{K}{x}f _ {K+2i+2}(x) + \sum _ {i=0}^{\infty}\frac{e^{-\lambda/2}}{i!}\frac{2(\lambda/2)^{i+1}}{x}f _ {K+2(i+1)+2}(x)$. Re-indexing the second sum by $j = i + 1 \ge 1$ and using $\frac{2}{(j - 1)!} = \frac{2j}{j!}$ (which vanishes at $j = 0$) combines the two absolutely convergent series into $\sum _ {j=0}^{\infty}\frac{e^{-\lambda/2}}{j!}(\frac{\lambda}{2})^{j}\frac{K + 2j}{x}f _ {K+2j+2}(x) = \sum _ {j=0}^{\infty}\frac{e^{-\lambda/2}}{j!}(\frac{\lambda}{2})^{j}f _ {K+2j}(x) = f _ {K}(x, \lambda)$, applying $\frac{r}{x}f _ {r+2}(x) = f _ {r}(x)$ with $r = K + 2j \gt 0$ (this recurrence also proves Bock (1975, Theorem B) in `hansen_2022_econometrics :: Theorem 28.17`).

**Note.** In the proof of Theorem 15.7 the source attributes the identity to manipulating the density in (3.4). It gives no intermediate algebra. Here f_K is the noncentral chi-square density. Section 15.9 Technical Proofs. Source passage: Ch_15/Ch_15.md, lines 406-408; proof lines 404-408; manuscript p. 314.

**Note (references).** (1) Bock, Mary Ellen (1975): “Minimax estimators of the mean of a multivariate normal distribution,” *The Annals of Statistics*, 3, 209-218. · [DOI 10.1214/aos/1176343009](https://doi.org/10.1214/aos/1176343009) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch15/ChiSqIdentities.lean#L499-L577)

---

[Previous part](part_01.md) · End of [`ch15`](../ch15.md)
