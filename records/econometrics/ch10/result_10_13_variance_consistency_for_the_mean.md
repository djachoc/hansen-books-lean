[Econometrics: records](../README.md) / [`ch10`](README.md)

### Result (10.13 variance consistency for the mean)

**Depends on:** Theorem 10.9, Result (10.11 moments of the bootstrap mean), Theorem 10.20, Theorem 6.13

**Regime.** i.i.d. scalar observations with finite variance.

**Delivers.** Uniform square integrability of the normalized bootstrap mean and variance consistency.

**Statement.**
Theorem 6.13 shows that this implies that $Z _ {n}^{\ast 2}$ is uniformly integrable. Thus if $Y$ has a finite variance the normalized bootstrap sample mean is uniformly square integrable and the bootstrap estimate of variance is consistent by Theorem 10.9.

**Referenced equations:**

$$
    \begin{aligned}
    𝔼^{\ast}\left[Z _ {n}^{\ast 3}\right] & =\widehat{\kappa} _ {3} / n^{1 / 2} \cr
    𝔼^{\ast}\left[Z _ {n}^{\ast 4}\right] & =\widehat{\kappa} _ {4} / n+3 \widehat{\kappa} _ {2}^{2}  \qquad (10.14)\cr
    𝔼^{\ast}\left[Z _ {n}^{\ast 5}\right] & =\widehat{\kappa} _ {5} / n^{3 / 2}+10 \widehat{\kappa} _ {3} \widehat{\kappa} _ {2} / n^{1 / 2} \cr
    𝔼^{\ast}\left[Z _ {n}^{\ast 6}\right] & =\widehat{\kappa} _ {6} / n^{2}+\left(15 \widehat{\kappa} _ {4} \kappa _ {2}+10 \widehat{\kappa} _ {3}^{2}\right) / n+15 \widehat{\kappa} _ {2}^{3}
    \end{aligned}
$$

**Proof.**
This condition is reasonably straightforward to verify for the case of a scalar sample mean with a finite variance. That is, suppose $Z _ {n}^{\ast}=\sqrt{n}\left(\bar{Y}^{\ast}-\bar{Y}\right)$ and $𝔼\left[Y^{2}\right]\lt\infty$. In (10.14) we calculated the exact fourth central moment of $Z _ {n}^{\ast}$ :

$$
    𝔼^{\ast}\left[Z _ {n}^{\ast 4}\right]=\frac{\widehat{\kappa} _ {4}}{n}+3 \widehat{\sigma}^{4}=\frac{\widehat{\mu} _ {4}-3 \widehat{\sigma}^{4}}{n}+3 \widehat{\sigma}^{4}
$$

where $\widehat{\sigma}^{2}=n^{-1} \sum _ {i=1}^{n}\left(Y _ {i}-\bar{Y}\right)^{2}$ and $\widehat{\mu} _ {4}=n^{-1} \sum _ {i=1}^{n}\left(Y _ {i}-\bar{Y}\right)^{4}$. The assumption $𝔼\left[Y^{2}\right]\lt\infty$ implies that $𝔼\left[\widehat{\sigma}^{2}\right]=O(1)$ so $\widehat{\sigma}^{2}=O _ {p}(1)$. Furthermore, $n^{-1} \widehat{\mu} _ {4}=n^{-2} \sum _ {i=1}^{n}\left(Y _ {i}-\bar{Y}\right)^{4}=o _ {p}(1)$ by the Marcinkiewicz WLLN (Theorem 10.20). It follows that

$$
    𝔼^{\ast}\left[Z _ {n}^{\ast 4}\right]=n^{2} 𝔼^{\ast}\left[\left(\bar{Y}^{\ast}-\bar{Y}\right)^{4}\right]=O _ {p}(1) . \qquad (10.17)
$$

**Note (addendum).** Mathematical completion (valid proof of `Result (10.13 variance consistency for the mean)`): Note how the final step connects to `Theorem 10.9`: when $𝔼[Y^2] \lt \infty$ and $𝔼[Y^4] = \infty$, $𝔼[Z _ n^{\ast4}] = \frac{1}{n}𝔼[\widehat{\kappa} _ 4] + 3𝔼[\widehat{\sigma}^4] = +\infty$ unconditionally, so unconditional `Theorem 6.13` ($𝔼\vert W _ n\vert^{1+\delta} \le C \lt \infty$) cannot be applied to $W _ n = Z _ n^{\ast2}$ directly; instead, (10.17) proves $𝔼^\ast[Z _ n^{\ast4}] = O _ p(1)$, which via conditional Markov inequality $𝔼^\ast[Z _ n^{\ast2}\mathbb{1}\lbrace Z _ n^{\ast2} \gt M\rbrace] \le M^{-1}𝔼^\ast[Z _ n^{\ast4}] = M^{-1} O _ p(1)$ immediately establishes conditional uniform integrability in probability of $Z _ n^{\ast2}$ in `Theorem 10.9`! (Alternatively, for the linear sample mean $Z _ n^\ast = \sqrt{n}(\bar{Y}^\ast - \bar{Y}) \in ℝ^m$ with $𝔼[\Vert Y\Vert^2] \lt \infty$, `Result (10.11 moments of the bootstrap mean)` gives $\mathop{\mathrm{var}}\nolimits^\ast[Z _ n^\ast] = \widehat{\Sigma} = \frac{1}{n}\sum _ {i=1}^n (Y _ i - \bar{Y})(Y _ i - \bar{Y})'$ directly in closed form, which converges in probability to $\Sigma = \mathop{\mathrm{var}}\nolimits(Y)$ by `Theorem 6.1` without needing fourth moments at all; moreover $Z _ n^{\ast2}$ *is* also unconditionally uniformly integrable for the sample mean because splitting $Y _ i = Y _ i^{\le K} + Y _ i^{\gt K}$ at truncation level $K$ bounds $𝔼[\Vert Z _ n^\ast - Z _ {n,K}^\ast\Vert^2] = \frac{n-1}{n}\mathop{\mathrm{tr}}\nolimits\mathop{\mathrm{var}}\nolimits(Y _ 1^{\gt K}) \le 𝔼[\Vert Y _ 1\Vert^2 \mathbb{1}\lbrace\Vert Y _ 1\Vert \gt K\rbrace] \to 0$ uniformly in $n$ while $\sup _ n 𝔼[\Vert Z _ {n,K}^\ast\Vert^4] \le C _ K \lt \infty$).

**Note.** The argument is in the running text on working-copy lines 679–689. Section 10.13 Consistency of the Bootstrap Estimate of Variance. Source passage: Ch_10/Ch_10.md, lines 691-691; proof lines 679-689; manuscript p. 275.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/BootstrapCLTAndVariance.lean#L2246-L2389)
