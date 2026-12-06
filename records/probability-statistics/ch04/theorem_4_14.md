[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Theorem 4.14

**Depends on:** Definition (4.16 conditional variance as a random variable), Result (4.16 conditional variance in terms of conditional moments), Theorem 4.13

**Regime.** Joint distribution of X and Y. The statement gives no explicit moment condition.

**Delivers.** Decomposition of variance into expected conditional variance and variance of the conditional mean.

**Statement.**
**Theorem 4.14** $\mathop{\mathrm{var}}\nolimits[Y]=𝔼[\mathop{\mathrm{var}}\nolimits[Y \mid X]]+\mathop{\mathrm{var}}\nolimits[𝔼[Y \mid X]]$.

**Referenced equations:**

$$
    \mathop{\mathrm{var}}\nolimits[Y \mid X=x]=𝔼\left[Y^{2} \mid X=x\right]-(𝔼[Y \mid X=x])^{2} . \qquad (4.2)
$$

**Proof.**
We prove the theorem for the continuous case. Using (4.2)

$$
    \begin{aligned}
    𝔼[\mathop{\mathrm{var}}\nolimits[Y \mid X]] & =\int \mathop{\mathrm{var}}\nolimits[Y \mid X=x] f _ {X}(x) d x \cr
    & =\int 𝔼\left[Y^{2} \mid X=x\right] f _ {X}(x) d x-\int m(x)^{2} f _ {X}(x) d x \cr
    & =𝔼\left[Y^{2}\right]-𝔼\left[m(X)^{2}\right] \cr
    & =\mathop{\mathrm{var}}\nolimits[Y]-\mathop{\mathrm{var}}\nolimits[m(X)] .
    \end{aligned}
$$

The third equality uses the law of iterated expecations for $Y^{2}$. The fourth uses $\mathop{\mathrm{var}}\nolimits[Y]=𝔼\left[Y^{2}\right]-(𝔼[Y])^{2}$ and $\mathop{\mathrm{var}}\nolimits[m(X)]=𝔼\left[m(X)^{2}\right]-(𝔼[m(X)])^{2}=𝔼\left[m(X)^{2}\right]-(𝔼[Y])^{2}$.

**Note (addendum).** Mathematical completion (moment hypothesis, $L^{2}$ Hilbert orthogonal projection best-predictor proof, and multivariate $ℝ^{d}$ Loewner / Schur dominance): (1) *Exact moment prerequisite*: Requires $Y \in L^{2}(\Omega, ℱ, ℙ)$, i.e., $𝔼[Y^{2}] \lt \infty$ (`hansen_2022_econometrics :: Theorem 2.8`; without finite second moment, splitting $𝔼[𝔼[Y^{2} \mid X] - m(X)^{2}]$ into $𝔼[Y^{2}] - 𝔼[m(X)^{2}]$ in the second and third lines can produce $\infty - \infty$, e.g., when $X = Y$ with $𝔼\vert Y\vert \lt \infty$ and $𝔼[Y^{2}] = \infty$). (2) $L^{2}$ *Hilbert orthogonal projection and best-predictor proof for arbitrary distributions* (`MeasureTheory.condExpL2` in `Mathlib`; Bass (2024, Theorem 15.4), Bass (2024, Proposition 19.9), Bass (2024, Lemma 19.10), Davidson (1994, Theorem 10.12), `hansen_2022_econometrics :: Theorem 2.7`): Under $𝔼[Y^{2}] \lt \infty$ (hence $𝔼\vert Y\vert \le (𝔼[Y^{2}])^{1/2} \lt \infty$ by `Theorem 2.11`), let $m(X) = 𝔼[Y \mid X]$ from `Theorem 4.26`. By conditional Jensen (Bass (2024, Proposition 21.19), Davidson (1994, Theorem 10.18); `hansen_2022_econometrics :: Result (Conditional Expectation Inequality B.29)`), $m(X)^{2} \le 𝔼[Y^{2} \mid X]$ $ℙ$-a.s., so taking expectations via `Theorem 4.13` proves $L^{2}$-contraction $𝔼[m(X)^{2}] \le 𝔼[Y^{2}] \lt \infty$. In the Hilbert space $L^{2}(\Omega, ℱ, ℙ)$ with $\langle U, V \rangle := 𝔼[UV]$, the subspace $ℳ _ {X} := L^{2}(\Omega, \sigma(X), ℙ) = \lbrace g(X) \in L^{2}(ℙ) : g \text{ Borel}\rbrace$ is complete and hence closed (Bass (2024, Theorem 15.4)). For every $g(X) \in ℳ _ {X}$, $e := Y - m(X) \in L^{2}(ℙ)$ and $m(X) - g(X) \in L^{2}(ℙ)$ satisfy $𝔼\vert e(m(X) - g(X))\vert \lt \infty$ (`Theorem 4.11`), so the Conditioning Theorem (Bass (2024, Proposition 21.20), Davidson (1994, Theorem 10.10)) gives $𝔼[e(m(X) - g(X))] = 𝔼[(m(X) - g(X))𝔼[e \mid X]] = 0$ ($e \in ℳ _ {X}^{\perp}$), identifying $m(X)$ as the unique orthogonal projection of $Y$ onto $ℳ _ {X}$ with Pythagorean MSE decomposition $𝔼[(Y - g(X))^{2}] = 𝔼[e^{2}] + 𝔼[(m(X) - g(X))^{2}] \ge 𝔼[e^{2}]$ (equality iff $g(X) = m(X)$ $ℙ$-a.s., while $𝔼[(Y - g(X))^{2}] = +\infty$ if $g(X) \notin L^{2}(ℙ){}$). Evaluating at $g(X) \equiv 𝔼[Y] = 𝔼[m(X)]$ (`Theorem 4.13`) and noting $𝔼[e^{2}] = 𝔼[𝔼[e^{2} \mid X]] = 𝔼[\mathop{\mathrm{var}}\nolimits[Y \mid X]]$ yields $\mathop{\mathrm{var}}\nolimits[Y] = 𝔼[\mathop{\mathrm{var}}\nolimits[Y \mid X]] + \mathop{\mathrm{var}}\nolimits[𝔼[Y \mid X]]$ (and for nested $X _ {1}, (X _ {1}, X _ {2})$, information monotonicity $𝔼[\mathop{\mathrm{var}}\nolimits[Y \mid X _ {1}, X _ {2}]] \le 𝔼[\mathop{\mathrm{var}}\nolimits[Y \mid X _ {1}]] \le \mathop{\mathrm{var}}\nolimits[Y]$; Davidson (1994, Theorem 10.27), `hansen_2022_econometrics :: Theorem 2.6`). (3) *Multivariate* $ℝ^{d}$ *Law of Total Covariance and Schur-complement dominance*: For $Y \in L^{2}(\Omega; ℝ^{d})$ ($𝔼\Vert Y\Vert^{2} \lt \infty$) and $X \in ℝ^{m _ {X}}$, setting $m(X) := 𝔼[Y \mid X] \in ℝ^{d}$ and $\mathop{\mathrm{var}}\nolimits[Y \mid X] := 𝔼[(Y - m(X))(Y - m(X))^{\prime} \mid X] \in ℝ^{d \times d}$, entrywise orthogonality $𝔼[(Y - m(X))(m(X) - g(X))^{\prime}] = 𝟎 _ {d \times d}$ yields the Loewner PSD dominance (Horn and Johnson (2012, Definition 7.7.1)) $𝔼[(Y - g(X))(Y - g(X))^{\prime}] = 𝔼[\mathop{\mathrm{var}}\nolimits[Y \mid X]] + 𝔼[(m(X) - g(X))(m(X) - g(X))^{\prime}] \succeq 𝔼[\mathop{\mathrm{var}}\nolimits[Y \mid X]]$ for all Borel $g : ℝ^{m _ {X}} \to ℝ^{d}$ with $𝔼\Vert g(X)\Vert^{2} \lt \infty$; taking $g(X) \equiv 𝔼[Y]$ gives the $ℝ^{d}$ ANOVA identity $\mathop{\mathrm{var}}\nolimits[Y] = 𝔼[\mathop{\mathrm{var}}\nolimits[Y \mid X]] + \mathop{\mathrm{var}}\nolimits[𝔼[Y \mid X]]$, and when $\Sigma _ {XX} := \mathop{\mathrm{var}}\nolimits[X] \succ 𝟎$, taking the affine best linear predictor $g _ {\mathrm{lin}}(X) = \mu _ {Y} + \Sigma _ {YX}\Sigma _ {XX}^{-1}(X - \mu _ {X})$ gives the Schur-complement inequality $\Sigma _ {YY} \succeq \Sigma _ {YY} - \Sigma _ {YX}\Sigma _ {XX}^{-1}\Sigma _ {XY} \succeq 𝔼[\mathop{\mathrm{var}}\nolimits[Y \mid X]] \succeq 𝟎$ (Horn and Johnson (2012, Result (Eq. 7.7.5)), Horn and Johnson (2012, Theorem 7.7.7), `hansen_2022_econometrics :: Result (2.20 linear predictor error variance)`, `hansen_2022_econometrics :: Result (Matrix Cauchy-Schwarz Inequality B.33)`).

**Note.** The author proves the continuous case in the paragraph and display following the decomposition. Section 4.16 Conditional Variance. Source passage: Ch_04/Ch_04.md, lines 932-932; proof lines 936-947; manuscript p. 97.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (4) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/IndependenceAndCovariance.lean#L295-L303)
