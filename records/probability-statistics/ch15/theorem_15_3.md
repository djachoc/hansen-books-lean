[Probability and Statistics: records](../README.md) / [`ch15`](README.md)

### Theorem 15.3

**Depends on:** Definition (15.3 Stein-Rule estimators), Theorem 15.1, Theorem 15.4

**Regime.** K > 2 and a normal initial estimator with mean θ and covariance V, using the Stein-Rule estimator with coefficient c.

**Delivers.** An exact MSE formula, the range for strict uniform improvement and the optimal coefficient K−2.

**Statement.**
**Theorem 15.3** Assume $K\gt2$. For $\widetilde{\theta}$ defined in (15.5) and $\widehat{\theta} \sim \mathrm{N}(\theta, 𝑽)$

1. $\mathop{\mathrm{mse}}\nolimits[\widetilde{\theta}]=\mathop{\mathrm{mse}}\nolimits[\widehat{\theta}]-c(2(K-2)-c) J _ {K}$ where

$$
    J _ {K}=𝔼\left[\frac{1}{\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}}\right]\gt0 .
$$

2. $\mathop{\mathrm{mse}}\nolimits[\widetilde{\theta}]\lt\mathop{\mathrm{mse}}\nolimits[\widehat{\theta}]$ if $0\lt c\lt2(K-2)$.
3. mse $[\widetilde{\theta}]$ is minimized by $c=K-2$ and equals mse $[\widetilde{\theta}]=K-(K-2)^{2} J _ {K}$.

**Referenced equations:**

$$
    \widetilde{\theta}=\left(1-\frac{c}{\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}}\right) \widehat{\theta} . \qquad (15.5)
$$

**Proof.**
**Proof of Theorem 15.3.1** Using the definition of $\widetilde{\theta}$ and expanding the quadratic

$$
    \begin{aligned}
    \mathop{\mathrm{mse}}\nolimits[\tilde{\theta}] & =𝔼\left[(\tilde{\theta}-\theta)^{\prime} 𝑽^{-1}(\tilde{\theta}-\theta)\right] \cr
    & =𝔼\left[\left(\widehat{\theta}-\theta-\widehat{\theta} \frac{c}{\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}}\right)^{\prime} 𝑽^{-1}\left(\widehat{\theta}-\theta-\widehat{\theta} \frac{c}{\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}}\right)\right] \cr
    & =𝔼\left[(\widehat{\theta}-\theta)^{\prime} 𝑽^{-1}(\widehat{\theta}-\theta)\right]+c^{2} 𝔼\left[\frac{1}{\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}}\right]-2 c 𝔼\left[\frac{\widehat{\theta}^{\prime} 𝑽^{-1}(\widehat{\theta}-\theta)}{\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}}\right] . \qquad (15.9)
    \end{aligned}
$$

Take the first term in (15.9). It equals mse $[\widehat{\theta}]=K$. Take the second term in (15.9). It is $c^{2} J _ {K}$. Now take the third term. It equals $-2 c$ multiplied by $𝔼\left[g(\widehat{\theta})^{\prime} 𝑽^{-1}(\widehat{\theta}-\theta)\right]$ where we define $g(x)=x\left(x^{\prime} 𝑽^{-1} x\right)^{-1}$. Using the rules of matrix differentiation

$$
    \mathop{\mathrm{tr}}\nolimits\left(\frac{\partial}{\partial x} g(x)^{\prime}\right)=\mathop{\mathrm{tr}}\nolimits\left(𝑰 _ {K}\left(x^{\prime} 𝑽^{-1} x\right)^{-1}-2 𝑽^{-1} x x^{\prime}\left(x^{\prime} 𝑽^{-1} x\right)^{-2}\right)=\frac{K-2}{x^{\prime} 𝑽^{-1} x} . \qquad (15.10)
$$

Applying Stein’s Lemma we find

$$
    \begin{aligned}
    𝔼\left[g(\widehat{\theta})^{\prime} 𝑽^{-1}(\widehat{\theta}-\theta)\right] & =𝔼\left[\mathop{\mathrm{tr}}\nolimits\left(\frac{\partial}{\partial x} g(\widehat{\theta})^{\prime}\right)\right] \cr
    & =𝔼\left[\frac{K-2}{\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}}\right] \cr
    & =(K-2) J _ {K} .
    \end{aligned}
$$

The second line is (15.10) and the final line uses the definition of $J _ {K}$. We have shown that the third term in (15.9) is $-2 c(K-2) J _ {K}$. Summing the three terms we find that (15.9) equals

$$
    \mathop{\mathrm{mse}}\nolimits[\tilde{\theta}]=\mathop{\mathrm{mse}}\nolimits[\widehat{\theta}]+c^{2} J _ {K}-2 c(K-2) J _ {K}=\mathop{\mathrm{mse}}\nolimits[\widehat{\theta}]-c(2(K-2)-c) J _ {K}
$$

which is part 1 of the theorem. $\blacksquare$

Part 2 follows from part 1, the fact mse $[\widehat{\theta}]=K$, and $J _ {K}\gt0$.

The Stein Rule estimator depends on the choice of shrinkage parameter $c$. Part 3 shows that the MSE-minimizing choice is $c=K-2$. This follows from part 1 and minimizing over $c$.

**Note (addendum).** Mathematical completion: Making the proof of James and Stein (1961) (cf. Stein (1956); Tsybakov (2009, Lemma 3.7), Tsybakov (2009, Lemma 3.8), and Tsybakov (2009, Theorem 3.3); companion `hansen_2022_econometrics :: Theorem 28.12`) completely rigorous under $𝑽 \gt 0$ requires four steps: (1) *Finiteness of* $J _ {K}$*, sharpness of* $K \gt 2$*, and integrability in (15.9)*: Using the symmetric square root $𝑽^{1/2} \gt 0$ (Horn and Johnson (2012, Theorem 7.2.6)), set $Z = 𝑽^{-1/2}\widehat{\theta} \sim \mathrm{N}(\mu, 𝑰 _ {K})$ ($\mu = 𝑽^{-1/2}\theta$, `Theorem 5.15`) and $Q _ {K} = \widehat{\theta}^{\prime}𝑽^{-1}\widehat{\theta} = \Vert Z\Vert^{2} \sim \chi^{2} _ {K}(\lambda)$ ($\lambda = \Vert\mu\Vert^{2}$, `Theorem 5.23`). Because the Gaussian density of $Z$ is bounded and strictly positive at ${0}$, in spherical coordinates ($dz = r^{K-1}\thinspace d\sigma\thinspace dr$) $J _ {K} = 𝔼[\Vert Z\Vert^{-2}]$ is finite if and only if $\int _ {0}^{1} r^{K-3}\thinspace dr \lt \infty$, i.e. $K \gt 2$ (Tsybakov (2009, Lemma 3.7) gives only the direction $K \gt 2 \Rightarrow J _ {K} \lt \infty$; for $K \in \lbrace1, 2\rbrace$ and $c \ne 0$, $J _ {K} = +\infty$ and $\mathop{\mathrm{mse}}\nolimits[\widetilde{\theta}] = +\infty$, while $\widehat{\theta}$ is admissible for $K \in \lbrace1, 2\rbrace$ by Stein (1956) and Lehmann and Casella (1998, Theorem 5.3.6); for $K \gt 2$, `Theorem 15.5` gives $0 \lt J _ {K} \le 1/(K - 2) \lt \infty$). By `Theorem 4.11` (Cauchy–Schwarz), $𝔼[\vert\widehat{\theta}^{\prime}𝑽^{-1}(\widehat{\theta} - \theta)\vert/Q _ {K}] \le 𝔼[\Vert Z\Vert^{-1}\Vert Z - \mu\Vert] \le (J _ {K}K)^{1/2} \lt \infty$, justifying linearity of expectation (`Theorem A.17`; Bass (2024, Theorem 7.4)) in (15.9). (2) *Justifying Stein's Lemma (`Theorem 15.4`) despite the pole of* $g(x) = x(x^{\prime}𝑽^{-1}x)^{-1}$ *at* $x = 0$: Although for $K \ge 3$ almost every coordinate line in $ℝ^{K}$ misses ${\lbrace0\rbrace}$, smooth regularization bypasses weak-derivative checks at the pole directly: for ${\epsilon \gt 0}$, define $g _ {\epsilon}(x) = x(x^{\prime}𝑽^{-1}x + \epsilon)^{-1} \in C^{\infty}(ℝ^{K})$. Because $g _ {\epsilon}$ and its Jacobian $\frac{\partial}{\partial x}g _ {\epsilon}(x)^{\prime} = (x^{\prime}𝑽^{-1}x + \epsilon)^{-1}𝑰 _ {K} - 2(x^{\prime}𝑽^{-1}x + \epsilon)^{-2}𝑽^{-1}xx^{\prime}$ (`Definition A.14`, `Theorem A.10`) are bounded on $ℝ^{K}$, `Theorem 15.4` applies to $g _ {\epsilon}$: $𝔼[\widehat{\theta}^{\prime}𝑽^{-1}(\widehat{\theta} - \theta)/(Q _ {K} + \epsilon)] = 𝔼[(K(Q _ {K} + \epsilon) - 2Q _ {K})/(Q _ {K} + \epsilon)^{2}]$. Since the left integrand is dominated by $\Vert Z\Vert^{-1}\Vert Z - \mu\Vert \in L^{1}$ and the right by $(K + 2)/Q _ {K} \in L^{1}$ for $K \gt 2$, the Dominated Convergence Theorem (`Theorem A.26`; Bass (2024, Theorem 7.9)) as ${\epsilon \downarrow 0}$ yields $𝔼[g(\widehat{\theta})^{\prime}𝑽^{-1}(\widehat{\theta} - \theta)] = (K - 2)J _ {K}$. (3) *Trace, optimization, and Cramér–Rao reconciliation*: In (15.10), `Result (A.11 cyclic property of trace)` gives $\mathop{\mathrm{tr}}\nolimits(𝑽^{-1}xx^{\prime}) = x^{\prime}𝑽^{-1}x$ so $K/(x^{\prime}𝑽^{-1}x) - 2/(x^{\prime}𝑽^{-1}x) = (K - 2)/(x^{\prime}𝑽^{-1}x)$; in parts 2–3, $c(2(K - 2) - c) = (K - 2)^{2} - (c - (K - 2))^{2}$ is strictly positive iff $0 \lt c \lt 2(K - 2)$ and uniquely maximized at $c = K - 2$ since $J _ {K} \gt 0$, establishing inadmissibility of $\widehat{\theta}$ on $ℝ^{K}$ (Tsybakov (2009, Definition 3.2)) without conflicting with `Theorem 10.6` (`Definition 10.9`), which restricts to unbiased estimators. (4) *General weight matrix* $𝑾 \gt 0$: Under quadratic loss $(\widetilde{\theta} - \theta)^{\prime}𝑾(\widetilde{\theta} - \theta)$, applying `Theorem 15.4` and Horn and Johnson (2012, Theorem 4.2.2) ($z^{\prime}𝑽^{1/2}𝑾𝑽^{1/2}z \le \lambda _ {\max}(𝑽𝑾)\Vert z\Vert^{2}$) shows $\widetilde{\theta}$ uniformly dominates $\widehat{\theta}$ whenever $d _ {\mathrm{eff}}(𝑽𝑾) := \mathop{\mathrm{tr}}\nolimits(𝑽𝑾)/\lambda _ {\max}(𝑽𝑾) \gt 2$ and $0 \lt c \lt 2(d _ {\mathrm{eff}}(𝑽𝑾) - 2)$ (Bock (1975, Theorem 2); `hansen_2022_econometrics :: Theorem 28.12`).

**Note.** The book prints the argument in two places. Section 15.9 proves part 1 under the run-in label “Proof of Theorem 15.3.1”. Parts 2 and 3 are each deduced from part 1 in one sentence of the commentary that follows the statement in Section 15.4; those two passages are placed here after the proof of part 1, on which they rest, although the book prints them first. Part 1 defines J_K as the expected reciprocal quadratic form. Section 15.6 explains that the comparison includes biased estimators, while the Cramér-Rao variance comparison discussed there assumes unbiasedness. Section 15.4 James-Stein Shrinkage Estimator. Source passage: Ch_15/Ch_15.md, lines 126-135; proof lines 266-298, 142-142, 144-144; manuscript p. 307.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Bock, Mary Ellen (1975): “Minimax estimators of the mean of a multivariate normal distribution,” *The Annals of Statistics*, 3, 209-218. · [DOI 10.1214/aos/1176343009](https://doi.org/10.1214/aos/1176343009) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (4) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (5) James, W. and Charles M. Stein (1961): “Estimation with quadratic loss,” *Proceedings of the Fourth Berkeley Symposium on Mathematical Statistics and Probability*, 1, 361-380. · [Reprint DOI 10.1007/978-1-4612-0919-5_30](https://doi.org/10.1007/978-1-4612-0919-5_30) (6) Lehmann, Erich L. and George Casella (1998): *Theory of Point Estimation*, Second Edition, Springer. · [DOI 10.1007/b98854](https://doi.org/10.1007/b98854) (7) Stein, Charles (1956): “Inadmissibility of the usual estimator for the mean of a multivariate normal distribution,” in *Proceedings of the Third Berkeley Symposium on Mathematical Statistics and Probability*, *Volume 1: Contributions to the Theory of Statistics*, Jerzy Neyman (editor), 197-206. University of California Press. · [DOI 10.1525/9780520313880-018](https://doi.org/10.1525/9780520313880-018) (8) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch15/SteinAndJamesStein.lean#L482-L575). Also: [`theorem_15_3_part2_iff`](../../../lean/Hansen_PSE/Ch15/SteinAndJamesStein.lean#L577-L602), [`theorem_15_3_part3_unique`](../../../lean/Hansen_PSE/Ch15/SteinAndJamesStein.lean#L604-L621), [`theorem_15_3_invQuad_not_integrable_of_le_two`](../../../lean/Hansen_PSE/Ch15/SteinAndJamesStein.lean#L623-L665), [`theorem_15_3_wloss_not_integrable_of_le_two`](../../../lean/Hansen_PSE/Ch15/SteinAndJamesStein.lean#L667-L737)
