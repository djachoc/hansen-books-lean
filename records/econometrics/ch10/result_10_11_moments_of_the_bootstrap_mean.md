[Econometrics: records](../README.md) / [`ch10`](README.md)

### Result (10.11 moments of the bootstrap mean)

**Depends on:** Result (10.10 conditional moments of a bootstrap draw), Definition (10.11 bootstrap sample mean)

**Regime.** Condition on the data, n independent draws from the empirical distribution, scalar observations for higher moments.

**Delivers.** Conditional mean and variance of the bootstrap mean and third through sixth moments of its normalized version.

**Statement.**
Thus the bootstrap sample mean $\bar{Y}^{\ast}$ has a distribution centered at the sample mean $\bar{Y}$. This is because the bootstrap observations $Y _ {i}^{\ast}$ are drawn from the bootstrap universe, which treats the EDF as the truth, and the mean of the latter distribution is $\bar{Y}$.

In the scalar case, $\mathop{\mathrm{var}}\nolimits^{\ast}\left[\bar{Y}^{\ast}\right]=\widehat{\sigma}^{2} / n$. This shows that the bootstrap variance of $\bar{Y}^{\ast}$ is precisely described by the sample variance of the original observations. Again, this is because the bootstrap observations $Y _ {i}^{\ast}$ are drawn from the bootstrap universe.

We can extend this to any integer moment $r$. Assume $Y$ is scalar. Define the normalized bootstrap sample mean $Z _ {n}^{\ast}=\sqrt{n}\left(\bar{Y}^{\ast}-\bar{Y}\right)$. Using expressions from Section 6.17 of *Probability and Statistics for Economists*, the $3^{r d}$ through $6^{t h}$ conditional moments of $Z _ {n}^{\ast}$ are

$$
    \begin{aligned}
    𝔼^{\ast}\left[Z _ {n}^{\ast 3}\right] & =\widehat{\kappa} _ {3} / n^{1 / 2} \cr
    𝔼^{\ast}\left[Z _ {n}^{\ast 4}\right] & =\widehat{\kappa} _ {4} / n+3 \widehat{\kappa} _ {2}^{2}  \qquad (10.14)\cr
    𝔼^{\ast}\left[Z _ {n}^{\ast 5}\right] & =\widehat{\kappa} _ {5} / n^{3 / 2}+10 \widehat{\kappa} _ {3} \widehat{\kappa} _ {2} / n^{1 / 2} \cr
    𝔼^{\ast}\left[Z _ {n}^{\ast 6}\right] & =\widehat{\kappa} _ {6} / n^{2}+\left(15 \widehat{\kappa} _ {4} \kappa _ {2}+10 \widehat{\kappa} _ {3}^{2}\right) / n+15 \widehat{\kappa} _ {2}^{3}
    \end{aligned}
$$

where $\widehat{\kappa} _ {r}$ is the $r^{t h}$ sample cumulant. Similar expressions can be derived for higher moments. The moments (10.14) are exact, not approximations.

**Referenced equations:**

$$
    𝔼^{\ast}\left[Y^{\ast}\right]=\sum _ {i=1}^{n} Y _ {i} ℙ^{\ast}\left[Y^{\ast}=Y _ {i}\right]=\sum _ {i=1}^{n} Y _ {i} \frac{1}{n}=\bar{Y} \qquad (10.10)
$$

$$
    \begin{aligned}
    \mathop{\mathrm{var}}\nolimits^{\ast}\left[Y^{\ast}\right] & =𝔼^{\ast}\left[Y^{\ast} Y^{\ast \prime}\right]-\left(𝔼^{\ast}\left[Y^{\ast}\right]\right)\left(𝔼^{\ast}\left[Y^{\ast}\right]\right)^{\prime} \cr
    & =\sum _ {i=1}^{n} Y _ {i} Y _ {i}^{\prime} ℙ^{\ast}\left[Y^{\ast}=Y _ {i}\right]-\bar{Y} \bar{Y}^{\prime} \cr
    & =\sum _ {i=1}^{n} Y _ {i} Y _ {i}^{\prime} \frac{1}{n}-\bar{Y} \bar{Y}^{\prime} \cr
    & =\widehat{\Sigma}. \qquad (10.11)
    \end{aligned}
$$

**Proof.**
We can calculate its (conditional) mean and variance. The mean is

$$
    𝔼^{\ast}\left[\bar{Y}^{\ast}\right]=𝔼^{\ast}\left[\frac{1}{n} \sum _ {i=1}^{n} \mkern0mu Y _ {i}^{\ast}\right]=\frac{1}{n} \sum _ {i=1}^{n} 𝔼^{\ast}\left[Y _ {i}^{\ast}\right]=\frac{1}{n} \sum _ {i=1}^{n} \bar{Y}=\bar{Y} . \qquad (10.12)
$$

using (10.10).

The (conditional) variance of the bootstrap sample mean is

$$
    \mathop{\mathrm{var}}\nolimits^{\ast}\left[\bar{Y}^{\ast}\right]=\mathop{\mathrm{var}}\nolimits^{\ast}\left[\frac{1}{n} \sum _ {i=1}^{n} \mkern0mu Y _ {i}^{\ast}\right]=\frac{1}{n^{2}} \sum _ {i=1}^{n} \mathop{\mathrm{var}}\nolimits^{\ast}\left[Y _ {i}^{\ast}\right]=\frac{1}{n^{2}} \sum _ {i=1}^{n} \widehat{\Sigma}=\frac{1}{n} \widehat{\Sigma} \qquad (10.13)
$$

using (10.11).

**Note (printed slip).** In (10.14) the sixth moment prints the term $15 \widehat{\kappa} _ {4} \kappa _ {2}$, with no hat on $\kappa _ {2}$. All cumulants in these conditional moments are sample cumulants: read $15 \widehat{\kappa} _ {4} \widehat{\kappa} _ {2}$.

**Note (addendum).** Mathematical completion (valid proof of `Result (10.11 moments of the bootstrap mean)`): Let $U _ i^\ast = Y _ i^\ast - \bar{Y}$ ($i = 1, \dots, n$), which conditional on $𝒳 _ n$ are i.i.d. scalar random variables (for (10.14)) with $𝔼^\ast[U _ i^\ast] = 0$ and empirical central moments $\widehat{\mu} _ r = 𝔼^\ast[U _ i^{\ast r}] = \frac{1}{n}\sum _ {j=1}^n (Y _ j - \bar{Y})^r$. Because the cumulant generating function of $Z _ n^\ast = n^{-1/2}\sum _ {i=1}^n U _ i^\ast$ conditional on $𝒳 _ n$ satisfies $K _ {Z _ n^\ast}^\ast(t) = \log 𝔼^\ast[e^{t Z _ n^\ast}] = n K _ {U _ 1^\ast}^\ast(t / n^{1/2})$, the $r$-th conditional cumulant of $Z _ n^\ast$ equals $\kappa _ r^\ast(Z _ n^\ast) = n^{1 - r/2} \widehat{\kappa} _ r$ for $r \ge 2$ (while $\kappa _ 1^\ast(Z _ n^\ast) = 0$), where the empirical cumulants are $\widehat{\kappa} _ 1 = \bar{Y}$, $\widehat{\kappa} _ 2 = \widehat{\mu} _ 2$, $\widehat{\kappa} _ 3 = \widehat{\mu} _ 3$, $\widehat{\kappa} _ 4 = \widehat{\mu} _ 4 - 3\widehat{\mu} _ 2^2$, $\widehat{\kappa} _ 5 = \widehat{\mu} _ 5 - 10\widehat{\mu} _ 3\widehat{\mu} _ 2$, and $\widehat{\kappa} _ 6 = \widehat{\mu} _ 6 - 15\widehat{\mu} _ 4\widehat{\mu} _ 2 - 10\widehat{\mu} _ 3^2 + 30\widehat{\mu} _ 2^3$. Converting cumulants back to central moments via exponential Bell polynomials ($\mu _ 3 = \kappa _ 3$, $\mu _ 4 = \kappa _ 4 + 3\kappa _ 2^2$, $\mu _ 5 = \kappa _ 5 + 10\kappa _ 3\kappa _ 2$, $\mu _ 6 = \kappa _ 6 + 15\kappa _ 4\kappa _ 2 + 10\kappa _ 3^2 + 15\kappa _ 2^3$) immediately yields $𝔼^\ast[Z _ n^{\ast3}] = n^{-1/2}\widehat{\kappa} _ 3$, $𝔼^\ast[Z _ n^{\ast4}] = n^{-1}\widehat{\kappa} _ 4 + 3\widehat{\kappa} _ 2^2$, $𝔼^\ast[Z _ n^{\ast5}] = n^{-3/2}\widehat{\kappa} _ 5 + 10 n^{-1/2}\widehat{\kappa} _ 3\widehat{\kappa} _ 2$, and $𝔼^\ast[Z _ n^{\ast6}] = n^{-2}\widehat{\kappa} _ 6 + n^{-1}(15\widehat{\kappa} _ 4\widehat{\kappa} _ 2 + 10\widehat{\kappa} _ 3^2) + 15\widehat{\kappa} _ 2^3$ (confirming the missing hat on $\widehat{\kappa} _ 2$ in the fourth line of (10.14)). For vector $Y _ i \in ℝ^m$ in (10.12)–(10.13), conditional independence of $Y _ 1^\ast, \dots, Y _ n^\ast$ gives $\mathop{\mathrm{cov}}\nolimits^\ast(Y _ i^\ast, Y _ j^\ast) = 0$ for $i \neq j$, so $\mathop{\mathrm{var}}\nolimits^\ast[\bar{Y}^\ast] = n^{-2}\sum _ {i=1}^n \mathop{\mathrm{var}}\nolimits^\ast[Y _ i^\ast] = n^{-1}\widehat{\Sigma}$.

**Note.** The argument is in the running text on working-copy lines 503–518. Section 10.11 The Distribution of the Bootstrap Sample Mean. Source passage: Ch_10/Ch_10.md, lines 510-510, 519-519, 521-532; proof lines 503-509, 512-518; manuscript p. 270-271.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/BootstrapConvergence.lean#L479-L604)
