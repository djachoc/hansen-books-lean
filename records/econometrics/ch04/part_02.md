[Econometrics: records](../README.md) / [`ch04`](../ch04.md) / part 2 of 6

### Theorem 4.3

**Depends on:** Assumption 4.1, Assumption 4.2

**Regime.** i.i.d. linear regression with jointly normal regressors and error; inherited: Assumption 4.1 and Assumption 4.2.

**Delivers.** Necessary and sufficient order bound for finite unconditional moments of OLS.

**Statement.**
**Theorem 4.3** Kinal (1980)
In the linear regression model with i.i.d. sampling, if in addition $(X, e)$ have a joint normal distribution, then for any $r, 𝔼\Vert\widehat{\beta}\Vert^{r}\lt\infty$ if and only if $r\lt n-k+1$.

**Proof.** Not proved in source. The book says: “A clean statement was obtained by Kinal (1980) under the assumption of normal regressors and errors.”

**Note (addendum).** Mathematical completion (omitted hypotheses and complete proof of Kinal (1980, Theorem 1)): Three implicit hypotheses are needed for the 'if and only if' equivalence (compare `Theorem 5.5`): (i) $n \ge k \ge 1$ and real moment order $r \ge 0$ (if negative $r \lt 0$ are considered when $\sigma^{2} \gt 0$ and $\beta = 𝟎$, integrability near $0 \in ℝ^{k}$ also requires $r \gt -k$); (ii) nondegenerate error variance $\sigma^{2} := \mathop{\mathrm{var}}\nolimits[e _ {i}] \gt 0$ (if $\sigma^{2} = 0$, $\widehat{\beta} = \beta$ a.s. has finite moments of *all* orders $r \ge 0$); and (iii) **at least one nondegenerate stochastic normal regressor**—either $X _ {i} \in ℝ^{k}$ without an intercept with $(X _ {i}', e _ {i})'$ jointly normal and $\Sigma _ {XX} = \mathop{\mathrm{var}}\nolimits[X _ {i}] \gt 0$, or $X _ {i} = (1, X _ {2i}')' \in ℝ^{k}$ with $k \ge 2$, $(X _ {2i}', e _ {i})'$ jointly normal, and $\Sigma _ {22} = \mathop{\mathrm{var}}\nolimits[X _ {2i}] \gt 0$ (counterexample if all regressors are constant: for $k = 1$ and $X _ {i} \equiv 1$, $\widehat{\beta} = \bar{Y} \sim \mathrm{N}(\beta, \sigma^{2}/n)$ has $𝔼\vert\widehat{\beta}\vert^{r} \lt \infty$ for **all** $r \ge 0$, violating $r \lt n - k + 1$). *Proof*: Under (i)–(iii), joint normality of $(X _ {i}, e _ {i})$ and $𝔼[e _ {i} \mid X _ {i}] = 0$ imply $\mathop{\mathrm{cov}}\nolimits(X _ {i}, e _ {i}) = 𝟎$ and hence $X _ {i} \perp e _ {i}$ with $e _ {i} \sim \mathrm{N}(0, \sigma^{2})$ (`Theorem 5.3` item 2), while $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$ for $n \ge k$ because the non-constant columns of $𝑿$ have a joint Lebesgue density and $\det(𝑿'𝑿)$ is a polynomial in them that is not identically zero, so its zero set is Lebesgue-null (Gupta and Nagar (1999, Theorem 3.2.1) is the mean-zero case without intercept). At $r = 0$, $𝔼\Vert\widehat{\beta}\Vert^{0} = 1 \lt \infty$ and $0 \lt n - k + 1$. Fix $r \gt 0$. By the $c _ {r}$ inequality $\Vert a + b\Vert^{r} \le \max(1, 2^{r - 1})(\Vert a\Vert^{r} + \Vert b\Vert^{r})$ and norm equivalence on $ℝ^{k}$, $𝔼\Vert\widehat{\beta}\Vert^{r} \lt \infty \iff 𝔼\Vert\widehat{\beta} - \beta\Vert^{r} \lt \infty \iff \max _ {1 \le j \le k}𝔼\vert\widehat{\beta} _ {j} - \beta _ {j}\vert^{r} \lt \infty$. Conditional on $𝑿$, $\widehat{\beta} _ {j} - \beta _ {j} \mid 𝑿 \sim \mathrm{N}(0, \sigma^{2}V _ {jj})$ where $V _ {jj} := [(𝑿'𝑿)^{-1}] _ {jj} \gt 0$, so item 4 of `Theorem 5.1` and Tonelli's theorem give $𝔼\vert\widehat{\beta} _ {j} - \beta _ {j}\vert^{r} = \sigma^{r}𝔼\vert Z\vert^{r}\thinspace 𝔼[V _ {jj}^{r/2}]$ with $\sigma^{r}𝔼\vert Z\vert^{r} \in (0, \infty)$. In the intercept case $X _ {i} = (1, X _ {2i}')'$ ($k \ge 2$), `Theorem 3.5` and `Result (A.6 partitioned matrix inverse)` give $V _ {j j} = [𝑺 _ {22}^{-1}] _ {j-1,j-1}$ ($2 \le j \le k$) and $V _ {11} = n^{-1} + \bar{X} _ {2}'𝑺 _ {22}^{-1}\bar{X} _ {2}$, where $𝑺 _ {22} = \sum _ {i=1}^{n}(X _ {2i} - \bar{X} _ {2})(X _ {2i} - \bar{X} _ {2})' \sim W _ {k-1}(n - 1, \Sigma _ {22})$ and $\bar{X} _ {2} \sim \mathrm{N} _ {k-1}(\mu _ {2}, n^{-1}\Sigma _ {22})$ are independent (Gupta and Nagar (1999, Theorem 3.3.6)). By Gupta and Nagar (1999, Corollary 3.3.13.1 and Theorem 3.3.14), $Q _ {j} := [\Sigma _ {22}^{-1}] _ {j-1,j-1}/V _ {jj} \sim \chi _ {(n-1)-(k-1)+1}^{2} = \chi _ {n-k+1}^{2}$ ($j \ge 2$) and $Q _ {1} := (\bar{X} _ {2}'\Sigma _ {22}^{-1}\bar{X} _ {2})/(\bar{X} _ {2}'𝑺 _ {22}^{-1}\bar{X} _ {2}) \sim \chi _ {n-k+1}^{2}$ independent of $\bar{X} _ {2}$ (with $𝔼[(\bar{X} _ {2}'\Sigma _ {22}^{-1}\bar{X} _ {2})^{r/2}] \in (0, \infty)$ for all $r \gt 0$). Without an intercept ($X _ {i} \sim \mathrm{N} _ {k}(\mu _ {X}, \Sigma _ {XX})$, $\Sigma _ {XX} \gt 0$), $V _ {j j}^{-1} = 𝒙 _ {(j)}'𝑴 _ {(-j)}𝒙 _ {(j)}$ conditional on $𝑿 _ {(-j)}$ equals $\omega _ {j}^{2}\chi _ {n-k+1}^{2}(\lambda _ {j})$ ($\omega _ {j}^{-2} = [\Sigma _ {XX}^{-1}] _ {jj} \gt 0$), a Poisson mixture of $\chi _ {n-k+1+2m}^{2}$ laws ($m \ge 0$) with positive $m = 0$ weight $𝔼[e^{-\lambda _ {j}/2}] \gt 0$. Since for $Q \sim \chi _ {\nu}^{2}$ ($\nu = n - k + 1 \ge 1$), $𝔼[Q^{-r/2}] = \bigl(2^{\nu/2}\Gamma(\nu/2)\bigr)^{-1}\int _ {0}^{\infty} q^{(\nu - r)/2 - 1}e^{-q/2}\thinspace dq \lt \infty \iff (\nu - r)/2 \gt 0 \iff r \lt n - k + 1$, we conclude $𝔼\Vert\widehat{\beta}\Vert^{r} \lt \infty \iff r \lt n - k + 1$ (Kinal (1980, Theorem 1)).

**Note.** Section 4.7 Unconditional Moments. Source passage: Ch_04/Ch_04.md, lines 309-310; manuscript p. 104.

**Note (references).** (1) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5 (2) Kinal, Terrence W. (1980): “The existence of moments of k-class estimators,” *Econometrica*, 48, 241-249. · [DOI 10.2307/1912027](https://doi.org/10.2307/1912027)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/FiniteSampleAndGaussMarkov.lean#L4032-L4405)

---

### Result (4.7 unconditional OLS moments)

**Depends on:** Theorem 4.1, Theorem 4.2, Theorem 4.3, Theorem 2.1, Theorem 2.8

**Regime.** i.i.d. linear regression with jointly normal regressors and errors, n > k for the mean and n − k > 1 for the variance; inherited: Theorem 4.3.

**Delivers.** Unconditional unbiasedness and unconditional covariance of OLS.

**Statement.**
Hence $\widehat{\beta}$ is unconditionally unbiased as asserted.

Furthermore, if $n-k\gt1$ then $𝔼\Vert\widehat{\beta}\Vert^{2}\lt\infty$ and $\widehat{\beta}$ has a finite unconditional variance.
Using Theorem 2.8 we can calculate explicitly that

$$
    \mathop{\mathrm{var}}\nolimits[\widehat{\beta}]=𝔼[\mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿]]+\mathop{\mathrm{var}}\nolimits[𝔼[\widehat{\beta} \mid 𝑿]]=𝔼\left[\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝑫 𝑿\right)\left(𝑿^{\prime} 𝑿\right)^{-1}\right]
$$

the second equality because $𝔼[\widehat{\beta} \mid 𝑿]=\beta$ has zero variance. In the homoskedastic case this simplifies to

$$
    \mathop{\mathrm{var}}\nolimits[\widehat{\beta}]=\sigma^{2} 𝔼\left[\left(𝑿^{\prime} 𝑿\right)^{-1}\right] .
$$

In both cases the expectation cannot pass through the matrix inverse because this is a nonlinear function. Thus there is not a simple expression for the unconditional variance, other than stating that is it the expectation of the conditional variance.

**Proof.**
The law of iterated expectations (Theorem 2.1) combined with Theorems 4.1 and 4.3 allow us to deduce that the least squares estimator is unconditionally unbiased.
Under the normality assumption Theorem 4.3 allows us to apply the law of iterated expectations, and thus using Theorems 4.1 we deduce that if $n\gt k$

$$
    𝔼[\widehat{\beta}]=𝔼[𝔼[\widehat{\beta} \mid 𝑿]]=\beta .
$$

**Note (addendum).** Mathematical completion: Under the hypotheses of `Theorem 4.3`, applying `Theorem 2.1` (Law of Iterated Expectations) to pass from $𝔼[\widehat{\beta} \mid 𝑿] = \beta$ a.s. to $𝔼[\widehat{\beta}] = \beta$ crucially requires unconditional $L^{1}$ integrability $𝔼\Vert\widehat{\beta}\Vert \lt \infty$, which holds if and only if $1 \lt n - k + 1 \iff n \gt k$ (counterexample at $n = k$: for $n = k = 1$, $X _ {1} \sim \mathrm{N}(0, 1) \perp e _ {1} \sim \mathrm{N}(0, 1)$, $\widehat{\beta} - \beta = e _ {1}/X _ {1} \sim \mathrm{Cauchy}(0, 1)$ satisfies $𝔼[\widehat{\beta} \mid X _ {1}] = \beta$ a.s. yet $𝔼\vert\widehat{\beta}\vert = +\infty$). Likewise, `Theorem 2.8` (Law of Total Variance) requires $𝔼\Vert\widehat{\beta}\Vert^{2} \lt \infty$, which holds iff $2 \lt n - k + 1 \iff n - k \gt 1$. In the homoskedastic zero-mean Gaussian design $X _ {i} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N} _ {k}(𝟎, \Sigma _ {XX})$ ($\Sigma _ {XX} \gt 0$, $n - k \gt 1$), $𝑿'𝑿 \sim W _ {k}(n, \Sigma _ {XX})$ has exact inverted-Wishart mean $𝔼[(𝑿'𝑿)^{-1}] = (n - k - 1)^{-1}\Sigma _ {XX}^{-1}$ (Gupta and Nagar (1999, Section 3.4)), strictly exceeding $(𝔼[𝑿'𝑿])^{-1} = n^{-1}\Sigma _ {XX}^{-1}$ in the Loewner order by matrix convexity of $𝑨 \mapsto 𝑨^{-1}$ on $\lbrace 𝑨 \gt 𝟎\rbrace$.

**Note.** The preceding calculation derives unbiasedness by iterated expectation. The statement itself gives the total-variance calculation and explains why the second term vanishes. Section 4.7 Unconditional Moments. Source passage: Ch_04/Ch_04.md, lines 321-336; proof lines 314-319; manuscript p. 104.

**Note (references).** (1) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/FiniteSampleAndGaussMarkov.lean#L4706-L5160)

---

### Definition (4.8 homoskedastic vector regression)

**Depends on:** Assumption 4.3

**Statement.**
Write the homoskedastic linear regression model in vector format as

$$
    \begin{aligned}
    𝒀 & =𝑿 \beta+𝒆  \qquad (4.11)
    \end{aligned}
$$

$$
    \begin{aligned}
    𝔼[𝒆 \mid 𝑿] & =0  \qquad (4.12)
    \end{aligned}
$$

$$
    \begin{aligned}
    \mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿] & =𝑰 _ {n} \sigma^{2} . \qquad (4.13)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Equations (4.11)–(4.13) impose conditional first- and second-moment restrictions on $𝒆 \in ℝ^{n}$ given the entire $n \times k$ design matrix $𝑿$ ($𝔼[𝒆 \mid 𝑿] = 𝟎$ and $\mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿] = \sigma^{2}𝑰 _ {n}$ a.s., with $0 \le \sigma^{2} \lt \infty$ and $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ on the conditioning event), without requiring the observations to be mutually independent or identically distributed beyond conditional uncorrelatedness $𝔼[e _ {i}e _ {j} \mid 𝑿] = 0$ ($i \ne j$) and constant conditional variance $𝔼[e _ {i}^{2} \mid 𝑿] = \sigma^{2}$.

**Note.** Section 4.8 Gauss-Markov Theorem. Source passage: Ch_04/Ch_04.md, lines 342-360; manuscript p. 104.

---

### Theorem 4.4

**Depends on:** Definition (4.8 homoskedastic vector regression), Definition 4.1, Theorem 4.5, hansen_2022_probabilitystatistics :: Theorem 10.6

**Regime.** Homoskedastic vector regression with full column rank, conditional mean zero and spherical conditional covariance, and an unbiased estimator.

**Delivers.** Lower bound on the conditional covariance of every unbiased estimator.

**Statement.**
**Theorem 4.4 Gauss-Markov**
Take the homoskedastic linear regression model (4.11)-(4.13). If $\widetilde{\beta}$ is an unbiased estimator of $\beta$ then

$$
    \mathop{\mathrm{var}}\nolimits[\tilde{\beta} \mid 𝑿] \geq \sigma^{2}\left(𝑿^{\prime} 𝑿\right)^{-1} .
$$

**Referenced equations:**

$$
    \begin{aligned}
    𝒀 & =𝑿 \beta+𝒆  \qquad (4.11)
    \end{aligned}
$$

$$
    \begin{aligned}
    𝔼[𝒆 \mid 𝑿] & =0  \qquad (4.12)
    \end{aligned}
$$

$$
    \begin{aligned}
    \mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿] & =𝑰 _ {n} \sigma^{2} . \qquad (4.13)
    \end{aligned}
$$

**Proof.**
The above derivation imposed the restriction that the estimator $\widetilde{\beta}$ is linear in $𝒀$. The proof of Theorem 4.4 in the general case is considerably more advanced. Here, we provide a simplified sketch of the argument for interested readers, with a complete proof in Section 4.24.

For simplicity, treat the regressors $X$ as fixed, and suppose that $Y$ has a density $f(y)$ with bounded support $𝒴$. Without loss of generality assume that the true coefficient equals $\beta _ {0}=0$.

Since $Y$ has bounded support $𝒴$ there is a set $B \subset ℝ^{m}$ such that $\left\vert y X^{\prime} \beta / \sigma^{2}\right\vert\lt1$ for all $\beta \in B$ and $y \in 𝒴$. For such values of $\beta$, define the auxiliary density function

$$
    f _ {\beta}(y)=f(y)\left(1+y X^{\prime} \beta / \sigma^{2}\right) . \qquad (4.15)
$$

Under the assumptions, $0 \leq f _ {\beta}(y) \leq 2 f(y), f _ {\beta}(y)$ has support $𝒴$, and $\int _ {𝒴} f _ {\beta}(y) d y=1$. To see the later, observe that $\int _ {𝒴} y f(y) d y=X^{\prime} \beta _ {0}=0$ under the normalization $\beta _ {0}=0$, and thus

$$
    \int _ {𝒴} f _ {\beta}(y) d y=\int _ {𝒴} f(y) d y+\int _ {𝒴} f(y) y d y X^{\prime} \beta / \sigma^{2}=1
$$

because $\int _ {𝒴} f(y) d y=1$. Thus $f _ {\beta}$ is a parametric family of density functions. Evaluated at $\beta _ {0}$ we see that $f _ {0}=f$, which means that $f _ {\beta}$ is a correctly-specified parametric family with true parameter value $\beta _ {0}=0$.

To illustrate, take the case $X=1$. Figure 4.1 displays an example density $f(y)=(3 / 4)\left(1-y^{2}\right)$ on [-1, 1] with auxiliary density $f _ {\beta}(y)=f(y)(1+y)$. We can see how the auxiliary density is a tilted version of the original density $f(y)$.

*[Figure 4.1: image not reproduced; see manuscript p. 106.]*
Figure 4.1: Original and Auxiliary Density

Let $𝔼 _ {\beta}$ denote expectation with respect to the auxiliary distribution. Since $\int _ {𝒴} y f(y) d y=0$ and $\int _ {𝒴} y^{2} f(y) d y=$ $\sigma^{2}$, we find

$$
    𝔼 _ {\beta}[Y]=\int _ {𝒴} y f _ {\beta}(y) d y=\int _ {𝒴} y f(y) d y+\int _ {𝒴} y^{2} f(y) d y X^{\prime} \beta / \sigma^{2}=X^{\prime} \beta .
$$

This shows that $f _ {\beta}$ is a regression model with regression coefficient $\beta$.

In Figure 4.1, the means of the two densities are indicated by the arrows to the x-axis. In this example we can see how the auxiliary density has a larger expected value, because the density has been tilted to the right.

The parametric family $f _ {\beta}$ over $\beta \in B$ has the following properties: its expectation is $X^{\prime} \beta$, its variance is finite, the true value $\beta _ {0}$ lies in the interior of $B$, and the support of the distribution does not depend on $\beta$.

The likelihood score of the auxiliary density function for an observation, using the fact that $Y _ {i}=e _ {i}$, is

$$
    S _ {i}=\left.\frac{\partial}{\partial \beta}\left(\log f _ {\beta}\left(Y _ {i}\right)\right)\right\vert _ {\beta=0}=\left.\frac{\partial}{\partial \beta}\left(\log f\left(e _ {i}\right)+\log \left(1+e _ {i} X _ {i}^{\prime} \beta / \sigma^{2}\right)\right)\right\vert _ {\beta=0}=X _ {i} e _ {i} / \sigma^{2} . \qquad (4.16)
$$

Therefore the information matrix is

$$
    ℐ=\sum _ {i=1}^{n} 𝔼\left[S _ {i} S _ {i}^{\prime}\right]=\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} 𝔼\left[e _ {i}^{2}\right] / \sigma^{4}=\left(𝑿^{\prime} 𝑿\right) / \sigma^{2} .
$$

By assumption, $\widetilde{\beta}$ is unbiased. The Cramér-Rao lower bound states that

$$
    \mathop{\mathrm{var}}\nolimits[\widetilde{\beta}] \geq ℐ^{-1}=\sigma^{2}\left(𝑿^{\prime} 𝑿\right)^{-1} .
$$

This is the variance lower bound, completing the proof of Theorem 4.4.

The above argument is rather tricky. At its core is the observation that the model $f _ {\beta}$ is a submodel of the set of all linear regression models. The Cramér-Rao bound over any regular parametric submodel is a lower bound on the variance of any unbiased estimator. This means that the Cramér-Rao bound over $f _ {\beta}$ is a lower bound for unbiased estimation of the regression coefficient. The model $f _ {\beta}$ was selected judiciously so that its Cramér-Rao bound equals the variance of the least squares estimator, and this is sufficient to establish the bound.

**Proof of Theorems 4.4 and 4.5** Theorem 4.4 is a special case so we focus on Theorem 4.5. This argument is taken from B. E. Hansen (2021).

Our approach is to calculate the Cramér-Rao bound for a carefully crafted parametric model. This is based on an insight of Newey (1990, Appendix B) for the simpler context of a population expectation.

Without loss of generality, assume that the true coefficient equals $\beta _ {0}=0$ and that $\sigma^{2}=1$. These are merely normalizations which simplify the notation. Also assume that $𝒀$ has a joint density $f(𝒚)$. This assumption can be avoided through use of the Radon-Nikodym derivative.

Define the truncation function $ℝ^{n} \rightarrow ℝ^{n}$

$$
    \psi _ {c}(𝒚)=𝒚 \mathbb{1}\left\lbrace\left\vert 𝑿^{\prime} \Sigma^{-1} 𝒚\right\vert \leq c\right\rbrace-𝔼\left[𝒀 \mathbb{1}\left\lbrace\left\vert 𝑿^{\prime} \Sigma^{-1} 𝒀\right\vert \leq c\right\rbrace\right] .
$$

Notice that it satisfies $\left\vert\psi _ {c}(𝒚)\right\vert \leq 2 c, 𝔼\left[\psi _ {c}(𝒀)\right]=0$, and

$$
    𝔼\left[𝒀 \psi _ {c}(𝒀)^{\prime}\right]=𝔼\left[𝒀 𝒀^{\prime} \mathbb{1}\left\lbrace\left\vert 𝑿^{\prime} \Sigma^{-1} 𝒀\right\vert \leq c\right\rbrace\right] \stackrel{\text { def }}{=} \Sigma _ {c} .
$$

As $c \rightarrow \infty, \Sigma _ {c} \rightarrow 𝔼\left[𝒀 𝒀^{\prime}\right]=\Sigma$. Pick $c$ sufficiently large so that $\Sigma _ {c}\gt0$, which is feasible because ${\Sigma\gt0}$.

Define the auxiliary joint density function

$$
    f _ {\beta}(𝒚)=f(𝒚)\left(1+\psi _ {c}(𝒚)^{\prime} \Sigma _ {c}^{-1} 𝑿 \beta\right)
$$

for parameters $\beta$ in the set

$$
    B=\left\lbrace\beta \in ℝ^{m}:\Vert\beta\Vert \leq \frac{1}{2 c}\right\rbrace .
$$

The bounds imply that for $\beta \in B$ and all $𝒚$

$$
    \left\vert\psi _ {c}(𝒚)^{\prime} \Sigma _ {c}^{-1} 𝑿 \beta\right\vert\lt1 .
$$

This implies that $f _ {\beta}$ has the same support as $f$ and satisfies the bounds

$$
    0\lt f _ {\beta}(𝒚)\lt2 f(𝒚) . \qquad (4.61)
$$

We calculate that

$$
    \begin{aligned}
    \int f _ {\beta}(𝒚) d 𝒚 & =\int f(𝒚) d 𝒚+\int \psi _ {c}(𝒚)^{\prime} \Sigma _ {c}^{-1} 𝑿 \beta f _ {\beta}(𝒚) d 𝒚 \cr
    & =1+𝔼\left[\psi _ {c}(𝒀)\right]^{\prime} \Sigma _ {c}^{-1} 𝑿 \beta \cr
    & =1
    \end{aligned}
$$

the last equality because $𝔼\left[\psi _ {c}(𝒀)\right]=0$. Together, these facts imply that $f _ {\beta}$ is a valid density function, and over $\beta \in B$ is a parametric family for $𝒀$. Evaluated at $\beta _ {0}=0$, which is in the interior of $B$, we see $f _ {0}=f$. This means that $f _ {\beta}$ is a correctly-specified parametric family with the true parameter value $\beta _ {0}$.

Let $𝔼 _ {\beta}$ denote expectation under the density $f _ {\beta}$. The expectation of $𝒀$ in this model is

$$
    \begin{aligned}
    𝔼 _ {\beta}[𝒀] & =\int 𝒚 f _ {\beta}(𝒚) d 𝒚 \cr
    & =\int 𝒚 f(𝒚) d 𝒚+\int 𝒚 \psi _ {c}(𝒚)^{\prime} \Sigma _ {c}^{-1} 𝑿 \beta f _ {\beta}(𝒚) d 𝒚 \cr
    & =𝔼[𝒀]+𝔼\left[𝒀 \psi _ {c}(𝒀)^{\prime}\right] \Sigma _ {c}^{-1} 𝑿 \beta \cr
    & =𝑿 \beta
    \end{aligned}
$$

because $𝔼[𝒀]=0$ and $𝔼\left[𝒀 \psi _ {c}(𝒀)^{\prime}\right]=\Sigma _ {c}$. Thus, the model $f _ {\beta}$ is a linear regression with regression coefficient $\beta$.

The bound (4.61) implies

$$
    𝔼 _ {\beta}\left[\Vert 𝒀\Vert^{2}\right]=\int\Vert 𝒚\Vert^{2} f _ {\beta}(𝒚) d 𝒚 \leq 2 \int\Vert 𝒚\Vert^{2} f(𝒚) d 𝒚=2 𝔼\left[\Vert 𝒀\Vert^{2}\right]=2 \mathop{\mathrm{tr}}\nolimits(\Sigma)\lt\infty .
$$

This means that $f _ {\beta}$ has a finite variance for all $\beta \in B$.

The likelihood score for $f _ {\beta}$ is

$$
    \begin{aligned}
    S & =\left.\frac{\partial}{\partial \beta} \log f _ {\beta}(𝒀)\right\vert _ {\beta=0} \cr
    & =\left.\frac{\partial}{\partial \beta} \log \left(1+\psi _ {c}(𝒀)^{\prime} \Sigma _ {c}^{-1} 𝑿 \beta\right)\right\vert _ {\beta=0} \cr
    & =𝑿^{\prime} \Sigma _ {c}^{-1} \psi _ {c}(𝒀) .
    \end{aligned}
$$

The information matrix is

$$
    \begin{aligned}
    ℐ _ {c} & =𝔼\left[S S^{\prime}\right] \cr
    & =𝑿^{\prime} \Sigma _ {c}^{-1} 𝔼\left[\psi _ {c}(𝒀) \psi _ {c}(𝒀)^{\prime}\right] \Sigma _ {c}^{-1} 𝑿 \cr
    & \leq 𝑿^{\prime} \Sigma _ {c}^{-1} 𝑿, \qquad (4.62)
    \end{aligned}
$$

where the inequality is

$$
    𝔼\left[\psi _ {c}(𝒀) \psi _ {c}(𝒀)^{\prime}\right]=\Sigma _ {c}-𝔼\left[𝒀 \mathbb{1}\left\lbrace\left\vert 𝑿^{\prime} \Sigma^{-1} 𝒀\right\vert \leq c\right\rbrace\right] 𝔼\left[𝒀 \mathbb{1}\left\lbrace\left\vert 𝑿^{\prime} \Sigma^{-1} 𝒀\right\vert \leq c\right\rbrace\right]^{\prime} \leq \Sigma _ {c} .
$$

By assumption, the estimator $\widetilde{\beta}$ is unbiased for $\beta$. The model $f _ {\beta}$ is regular (it is correctly specified as it contains the true density $f$, the support of $𝒀$ does not depend on $\beta$, and the true value $\beta _ {0}=0$ lies in the interior of $B$ ). Thus by the Cramér-Rao Theorem (Theorem 10.6 of *Probability and Statistics for Economists*)

$$
    \mathop{\mathrm{var}}\nolimits[\widetilde{\beta}] \geq ℐ _ {c}^{-1} \geq\left(𝑿^{\prime} \Sigma _ {c}^{-1} 𝑿\right)^{-1}
$$

where the second inequality is (4.62). Since this holds for all $c$, and $\Sigma _ {c} \rightarrow \Sigma$ as $c \rightarrow \infty$,

$$
    \mathop{\mathrm{var}}\nolimits[\widetilde{\beta}] \geq \limsup _ {c \rightarrow \infty}\left(𝑿^{\prime} \Sigma _ {c}^{-1} 𝑿\right)^{-1}=\left(𝑿^{\prime} \Sigma^{-1} 𝑿\right)^{-1} .
$$

This is the variance lower bound.

**Note (printed slip).** In the proof, the calculation of ∫ f_β(y) dy and the calculation of E_β[Y] each print f_β(y) inside the second integral on the right-hand side. Expanding the definition f_β(y) = f(y)(1 + ψ_c(y)′ Σ_c⁻¹ X β) gives f(y) there, and the following line of each calculation agrees with f(y): its expectations E[ψ_c(Y)] and E[Y ψ_c(Y)′] are taken under f.

**Note (addendum).** The proof asserts that the truncation function satisfies &#124;ψ_c(y)&#124; ≤ 2c. As printed, the indicator in ψ_c restricts only X′Σ⁻¹y, a vector with as many elements as β, and so leaves y unbounded in the other directions of ℝⁿ whenever n exceeds the number of coefficients. The stated bound, and the bound &#124;ψ_c(y)′ Σ_c⁻¹ X β&#124; < 1 that the proof draws from it, therefore do not follow from the definition as printed.

**Note (addendum).** Mathematical completion (exact unbiasedness class, counterexample under homoskedastic-only unbiasedness, and complete Radon–Nikodym proof): Two critical refinements are required to formalize `Theorem 4.4` in Lean 4 (Hansen (2022, Theorem 1); Pötscher and Preinerstorfer (2022)). (1) *Exact unbiasedness class*: Fix a realization of $𝑿 \in ℝ^{n \times k}$ with $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ ($n \ge k \ge 1$) and $\sigma^{2} \in (0, \infty)$ (at $\sigma^{2} = 0$, $\mathop{\mathrm{var}}\nolimits[\widetilde{\beta} \mid 𝑿] \ge 𝟎$ is trivial). For non-linear estimators $\widetilde{\beta}(𝒀, 𝑿)$, "unbiased estimator of $\beta$" **must** mean conditional unbiasedness $𝔼 _ {P}[\widetilde{\beta}(𝒀, 𝑿) \mid 𝑿] = \beta(P)$ across the **unrestricted finite-variance linear CEF family** $𝒫 _ {\mathrm{CEF}}(𝑿) := \lbrace P \text{ on } ℝ^{n} : \exists \beta \in ℝ^{k},\thinspace 𝔼 _ {P}[𝒀] = 𝑿\beta,\thinspace 𝔼 _ {P}\Vert 𝒀\Vert^{2} \lt \infty\rbrace$ (which OLS satisfies by `Theorem 4.1`), while homoskedasticity (4.13) ($\mathop{\mathrm{var}}\nolimits _ {P _ {0}}[𝒀] = \sigma^{2}𝑰 _ {n}$) is imposed at the **evaluation law** $P _ {0}$! If unbiasedness is instead required only over the *homoskedastic* family $𝒫 _ {\mathrm{hom}}(𝑿) := \lbrace P : 𝔼 _ {P}[𝒀] = 𝑿\beta,\thinspace \mathop{\mathrm{var}}\nolimits _ {P}[𝒀] = s^{2}𝑰 _ {n}\rbrace$, the theorem is **false** even for i.i.d. errors: for $n = 3, k = 1, 𝑿 = (1, 2, 0)'$, $Z(𝒀) := \frac{1}{5}(2Y _ {1} - Y _ {2})^{2} - Y _ {3}^{2} = \frac{1}{5}(2e _ {1} - e _ {2})^{2} - e _ {3}^{2}$ satisfies $𝔼 _ {P}[Z(𝒀)] = \frac{5}{5}s^{2} - s^{2} = 0$ for *every* $P \in 𝒫 _ {\mathrm{hom}}(𝑿)$, so $\widetilde{\beta} _ {c} := \widehat{\beta} _ {\mathrm{ols}} - cZ(𝒀)$ is unbiased across all of $𝒫 _ {\mathrm{hom}}(𝑿)$, yet at any skewed i.i.d. law $P _ {0}$ with $\mu _ {3} = 𝔼[e _ {i}^{3}] \ne 0$ and $𝔼[e _ {i}^{4}] \lt \infty$ (e.g. centered $\mathrm{Exp}(1){}$), $\mathop{\mathrm{cov}}\nolimits _ {P _ {0}}(\widehat{\beta} _ {\mathrm{ols}}, Z) = \frac{6}{25}\mu _ {3} \ne 0$ and choosing $c = \frac{6\mu _ {3}}{25\mathop{\mathrm{var}}\nolimits _ {P _ {0}}[Z]}$ gives $\mathop{\mathrm{var}}\nolimits _ {P _ {0}}[\widetilde{\beta} _ {c}] \lt \frac{\sigma^{2}}{5} = \sigma^{2}(𝑿'𝑿)^{-1}$! (2) *Complete measure-theoretic proof repairing the unbounded-*$\psi _ {c}$ *defect in Section 4.24*: Specialize the repaired proof of `Theorem 4.5` to $\Sigma = 𝑰 _ {n}$: let $P _ {0} \in 𝒫 _ {\mathrm{CEF}}(𝑿)$ satisfy $𝔼 _ {P _ {0}}[𝒀] = 𝑿\beta _ {0}$ and $\mathop{\mathrm{var}}\nolimits _ {P _ {0}}[𝒀] = \sigma^{2}𝑰 _ {n}$ ($\sigma^{2} \gt 0$), and assume $𝔼 _ {P _ {0}}\Vert\widetilde{\beta}(𝒀)\Vert^{2} \lt \infty$. Truncating the **full Euclidean norm** $\Vert 𝒆(𝒚)\Vert \le c$ where $𝒆(𝒚) := 𝒚 - 𝑿\beta _ {0}$ (rather than $\vert 𝑿'𝒚\vert \le c$), set $\boldsymbol{\psi} _ {c}(𝒚) := 𝒆(𝒚)\mathbb{1}\lbrace\Vert 𝒆(𝒚)\Vert \le c\rbrace - 𝔼 _ {P _ {0}}[𝒆(𝒀)\mathbb{1}\lbrace\Vert 𝒆(𝒀)\Vert \le c\rbrace]$, which genuinely satisfies $\Vert\boldsymbol{\psi} _ {c}(𝒚)\Vert \le 2c$ for all $𝒚 \in ℝ^{n}$, $𝔼 _ {P _ {0}}[\boldsymbol{\psi} _ {c}(𝒀)] = 𝟎$, and $\Sigma _ {c} := 𝔼 _ {P _ {0}}[𝒆(𝒀)\boldsymbol{\psi} _ {c}(𝒀)'] = 𝔼 _ {P _ {0}}[𝒆(𝒀)𝒆(𝒀)'\mathbb{1}\lbrace\Vert 𝒆(𝒀)\Vert \le c\rbrace] \to \sigma^{2}𝑰 _ {n} \gt 𝟎$ as $c \to \infty$ by Dominated Convergence. For all $c \ge c _ {0}$ with $\Sigma _ {c} \gt 𝟎$ and all $\delta \in ℝ^{k}$ with $\Vert\delta\Vert \le r _ {c} := \bigl(4c(\Vert\Sigma _ {c}^{-1}𝑿\Vert _ {\mathrm{op}} + 1)\bigr)^{-1}$, $\vert\boldsymbol{\psi} _ {c}(𝒚)'\Sigma _ {c}^{-1}𝑿\delta\vert \lt 1/2$, so $dP _ {c,\delta}(𝒚) := (1 + \boldsymbol{\psi} _ {c}(𝒚)'\Sigma _ {c}^{-1}𝑿\delta)\thinspace dP _ {0}(𝒚)$ defines $P _ {c,\delta} \in 𝒫 _ {\mathrm{CEF}}(𝑿)$ (without needing any Lebesgue density $f$) with $𝔼 _ {P _ {c,\delta}}[𝒀] = 𝑿(\beta _ {0} + \delta)$ and $𝔼 _ {P _ {c,\delta}}\Vert 𝒀\Vert^{2} \le \frac{3}{2}𝔼 _ {P _ {0}}\Vert 𝒀\Vert^{2} \lt \infty$. Unbiasedness of $\widetilde{\beta}$ at $P _ {c,\delta}$ yields the exact linear identity $\delta = 𝔼 _ {P _ {c,\delta}}[\widetilde{\beta}(𝒀)] - \beta _ {0} = 𝔼 _ {P _ {0}}[(\widetilde{\beta}(𝒀) - \beta _ {0})\boldsymbol{\psi} _ {c}(𝒀)']\Sigma _ {c}^{-1}𝑿\delta$ for all $\Vert\delta\Vert \le r _ {c}$ (bypassing differentiation under the integral sign in `hansen_2022_probabilitystatistics :: Theorem 10.6`), forcing $𝔼 _ {P _ {0}}[(\widetilde{\beta}(𝒀) - \beta _ {0})\boldsymbol{\psi} _ {c}(𝒀)']\Sigma _ {c}^{-1}𝑿 = 𝑰 _ {k}$. Letting $c \to \infty$, $\boldsymbol{\psi} _ {c}(𝒀) \to 𝒆(𝒀)$ in $L^{2}(P _ {0})$ and $\Sigma _ {c}^{-1} \to \sigma^{-2}𝑰 _ {n}$ give $\mathop{\mathrm{cov}}\nolimits _ {P _ {0}}(\widetilde{\beta}, \widehat{\beta} _ {\mathrm{ols}}) = \sigma^{-2}𝔼 _ {P _ {0}}[(\widetilde{\beta} - \beta _ {0})𝒆(𝒀)']𝑿(𝑿'𝑿)^{-1}\sigma^{2} = \sigma^{2}(𝑿'𝑿)^{-1} = \mathop{\mathrm{var}}\nolimits _ {P _ {0}}[\widehat{\beta} _ {\mathrm{ols}}]$, whence $\mathop{\mathrm{var}}\nolimits _ {P _ {0}}[\widetilde{\beta}] = \sigma^{2}(𝑿'𝑿)^{-1} + \mathop{\mathrm{var}}\nolimits _ {P _ {0}}[\widetilde{\beta} - \widehat{\beta} _ {\mathrm{ols}}] \ge \sigma^{2}(𝑿'𝑿)^{-1}$, with equality iff $\widetilde{\beta} = \widehat{\beta} _ {\mathrm{ols}}$ $P _ {0}$-a.s.

**Note.** Section 4.8 first sketches the argument for fixed regressors and bounded support, with Figure 4.1 as an illustration. Section 4.24 then proves the general bound jointly with Theorem 4.5. Section 4.8 Gauss-Markov Theorem. Source passage: Ch_04/Ch_04.md, lines 366-371; proof lines 413-468, 1629-1744; manuscript p. 105.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Hansen, Bruce E. (2022): “A modern Gauss-Markov theorem,” *Econometrica*, 90, 1283-1294. · [DOI 10.3982/ecta19255](https://doi.org/10.3982/ecta19255) (3) Newey, Whitney K. (1990): “Semiparametric efficiency bounds,” *Journal of Applied Econometrics*, 5, 99-135. · [DOI 10.1002/jae.3950050202](https://doi.org/10.1002/jae.3950050202) (4) Pötscher, Benedikt M. and David Preinerstorfer (2022): “A modern Gauss-Markov theorem? Really?” arXiv preprint 2203.01425. · [DOI 10.48550/arXiv.2203.01425](https://doi.org/10.48550/arXiv.2203.01425)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/FiniteSampleAndGaussMarkov.lean#L5968-L5988). Also: [`theorem_4_4_eq_iff`](../../../lean/Hansen_METRICS/Ch04/FiniteSampleAndGaussMarkov.lean#L5990-L6011)

---

### Definition (4.8 efficiency among unbiased estimators)

**Depends on:** Definition 4.1

**Statement.**
Theorem 4.4 provides a lower bound on the covariance matrix of unbiased estimators under the assumption of homoskedasticity. It says that no unbiased estimator can have a variance matrix smaller (in the positive definite sense) than $\sigma^{2}\left(𝑿^{\prime} 𝑿\right)^{-1}$. Since the variance of the OLS estimator is exactly equal to this bound this means that no unbiased estimator has a lower variance than OLS. Consequently we describe OLS as **efficient** in the class of unbiased estimators.

**Note (addendum).** Mathematical completion: For $k \times k$ covariance matrices, the matrix inequality $\mathop{\mathrm{var}}\nolimits[\widetilde{\beta} \mid 𝑿] \ge \sigma^{2}(𝑿'𝑿)^{-1}$ denotes the **Loewner partial order** (`Matrix.PosSemidef` of the difference $\mathop{\mathrm{var}}\nolimits[\widetilde{\beta} \mid 𝑿] - \sigma^{2}(𝑿'𝑿)^{-1} \ge 𝟎$; Horn and Johnson (2012, Definition 7.7.1)), meaning $c'\mathop{\mathrm{var}}\nolimits[\widetilde{\beta} \mid 𝑿]c \ge \sigma^{2}c'(𝑿'𝑿)^{-1}c$ simultaneously for **every** contrast $c \in ℝ^{k}$ (which implies $\mathop{\mathrm{tr}}\nolimits(\mathop{\mathrm{var}}\nolimits[\widetilde{\beta} \mid 𝑿]) \ge \sigma^{2}\mathop{\mathrm{tr}}\nolimits((𝑿'𝑿)^{-1})$ and $\det(\mathop{\mathrm{var}}\nolimits[\widetilde{\beta} \mid 𝑿]) \ge \sigma^{2k}\det(𝑿'𝑿)^{-1}$ by Horn and Johnson (2012, Corollary 7.7.4)).

**Note.** Section 4.8 Gauss-Markov Theorem. Source passage: Ch_04/Ch_04.md, lines 373-373; manuscript p. 105.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Definition (4.8 linear estimator)

**Depends on:** none

**Statement.**
Their versions of the Theorem restricted attention to **linear** estimators of $\beta$, which are estimators that can be written as $\widetilde{\beta}=𝑨^{\prime} 𝒀$, where $𝑨=𝑨(𝑿)$ is an $m \times n$ function of the regressors $𝑿$. Linearity in this context means "linear in $𝒀$ ".

**Note (printed slip).** The text describes A = A(X) as an m × n function of the regressors. For the product A′Y to be defined with Y an n × 1 vector, A must be n × m, where m is the number of coefficients (written k elsewhere in the chapter): compare the n × r matrix A in (4.9) and the condition A′X = I_k used in the derivation that follows.

**Note (addendum).** Mathematical completion: With $𝒀 \in ℝ^{n}$ and $\beta \in ℝ^{k}$, $𝑨 = 𝑨(𝑿)$ has dimension $n \times k$ (see printed-slip note) and must be $\sigma(𝑿)$-measurable (not depending on $𝒀$ or unknown parameters). Broadening the class to estimators that are **affine** in $𝒀$, $\widetilde{\beta} = 𝒂(𝑿) + 𝑨(𝑿)'𝒀$ with $\sigma(𝑿)$-measurable $𝒂(𝑿) \in ℝ^{k}$, adds no new unbiased estimators: requiring $𝔼[\widetilde{\beta} \mid 𝑿] = 𝒂(𝑿) + 𝑨(𝑿)'𝑿\beta = \beta$ for all $\beta \in ℝ^{k}$ at $\beta = 𝟎$ forces $𝒂(𝑿) = 𝟎$, and testing $\beta = 𝒆 _ {1}, \dots, 𝒆 _ {k}$ forces $𝑨(𝑿)'𝑿 = 𝑰 _ {k}$.

**Note.** Section 4.8 Gauss-Markov Theorem. Source passage: Ch_04/Ch_04.md, lines 377-377; manuscript p. 105.

---

### Result (4.8 best linear unbiased estimator)

**Depends on:** Definition (4.8 linear estimator), Definition (4.8 homoskedastic vector regression), Result (4.6 covariance under a linear transformation)

**Regime.** Homoskedastic linear regression, a full-rank regressor matrix, and estimators linear in the response and unbiased for all coefficient values.

**Delivers.** OLS attains the smallest conditional covariance among linear unbiased estimators.

**Statement.**
This restriction simplifies variance calculations, but greatly limits the class of estimators.This classical version of the Theorem gave rise to the description of OLS as the **best linear unbiased estimator (BLUE)**. However, Theorem 4.4 as stated above shows that OLS is the **best unbiased estimator (BUE)**.

**Referenced equations:**

$$
    \mathop{\mathrm{var}}\nolimits\left[𝑨^{\prime} 𝒀 \mid 𝑿\right]=\mathop{\mathrm{var}}\nolimits\left[𝑨^{\prime} 𝒆 \mid 𝑿\right]=𝑨^{\prime} 𝑫 𝑨 . \qquad (4.9)
$$

$$
    \begin{aligned}
    \mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿] & =𝑰 _ {n} \sigma^{2} . \qquad (4.13)
    \end{aligned}
$$

**Proof.**
The derivation of the Gauss-Markov Theorem under the restriction to linear estimators is straightforward, so we now provide this demonstration. For $\widetilde{\beta}=𝑨^{\prime} 𝒀$ we have

$$
    𝔼[\widetilde{\beta} \mid 𝑿]=𝑨^{\prime} 𝔼[𝒀 \mid 𝑿]=𝑨^{\prime} 𝑿 \beta,
$$

the second equality because $𝔼[𝒀 \mid 𝑿]=𝑿 \beta$. Then $\widetilde{\beta}$ is unbiased for all $\beta$ if (and only if) $𝑨^{\prime} 𝑿=𝑰 _ {k}$. Furthermore, we saw in (4.9) that

$$
    \mathop{\mathrm{var}}\nolimits[\widetilde{\beta} \mid 𝑿]=\mathop{\mathrm{var}}\nolimits\left[𝑨^{\prime} 𝒀 \mid 𝑿\right]=𝑨^{\prime} 𝑫 𝑨=𝑨^{\prime} 𝑨 \sigma^{2}
$$

the last equality using the homoskedasticity assumption (4.13).
To establish the Theorem we need to show that for any such matrix $𝑨$,

$$
    𝑨^{\prime} 𝑨 \geq\left(𝑿^{\prime} 𝑿\right)^{-1} . \qquad (4.14)
$$

Set $𝑪=𝑨-𝑿\left(𝑿^{\prime} 𝑿\right)^{-1}$. Note that $𝑿^{\prime} 𝑪=0$. We calculate that

$$
    \begin{aligned}
    𝑨^{\prime} 𝑨-\left(𝑿^{\prime} 𝑿\right)^{-1} & =\left(𝑪+𝑿\left(𝑿^{\prime} 𝑿\right)^{-1}\right)^{\prime}\left(𝑪+𝑿\left(𝑿^{\prime} 𝑿\right)^{-1}\right)-\left(𝑿^{\prime} 𝑿\right)^{-1} \cr
    & =𝑪^{\prime} 𝑪+𝑪^{\prime} 𝑿\left(𝑿^{\prime} 𝑿\right)^{-1}+\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝑪 \cr
    & +\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝑿\left(𝑿^{\prime} 𝑿\right)^{-1}-\left(𝑿^{\prime} 𝑿\right)^{-1} \cr
    & =𝑪^{\prime} 𝑪 \geq 0 .
    \end{aligned}
$$

The final inequality states that the matrix $𝑪^{\prime} 𝑪$ is positive semi-definite which is a property of quadratic forms (see Appendix A.10).
We have shown (4.14) as required.

**Note (addendum).** Mathematical completion: Exact hypotheses require $n \ge k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ on the conditioning event, $𝔼[𝒆 \mid 𝑿] = 𝟎$ a.s., and $\mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿] = \sigma^{2}𝑰 _ {n}$ a.s. with $0 \le \sigma^{2} \lt \infty$ (compare the scalar $k = 1, 𝑿 = 𝟏 _ {n}$ case in `hansen_2022_probabilitystatistics :: Theorem 6.6`). Unlike `Theorem 4.4`, within the **linear** class $\widetilde{\beta} = 𝑨(𝑿)'𝒀$, unbiasedness $𝑨'𝑿\beta = \beta$ for all $\beta \in ℝ^{k}$ depends solely on $\beta \in ℝ^{k}$ varying over a spanning set of $ℝ^{k}$ (even at a single fixed error distribution!), yielding $𝑨'𝑿 = 𝑰 _ {k}$ and $𝑿'𝑪 = (𝑨'𝑿)' - 𝑰 _ {k} = 𝟎$ for $𝑪 = 𝑨 - 𝑿(𝑿'𝑿)^{-1}$. Moreover, for any $v \in ℝ^{k}$, $v'(\mathop{\mathrm{var}}\nolimits[\widetilde{\beta} \mid 𝑿] - \mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿])v = \sigma^{2}\Vert 𝑪v\Vert^{2} \ge 0$, so when $\sigma^{2} \gt 0$, OLS is the **strictly unique** BLUE ($\mathop{\mathrm{var}}\nolimits[\widetilde{\beta} \mid 𝑿] = \sigma^{2}(𝑿'𝑿)^{-1} \iff 𝑪 = 𝟎 \iff 𝑨 = 𝑿(𝑿'𝑿)^{-1}$). Note again that if only population linear projection $𝔼[X e] = 𝟎$ holds rather than linear CEF $𝔼[𝒆 \mid 𝑿] = 𝟎$, neither OLS nor $𝑨'𝒀$ is conditionally unbiased given $𝑿$.

**Note.** Section 4.8 proves the linear-estimator case by expressing the covariance difference as a positive semidefinite quadratic form. Its BUE statement refers to the general Theorem 4.4. Section 4.8 Gauss-Markov Theorem. Source passage: Ch_04/Ch_04.md, lines 378-378; proof lines 380-411; manuscript p. 105.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/FiniteSampleAndGaussMarkov.lean#L6013-L6096). Also: [`result_4_8_best_linear_unbiased_estimator_unbiased_iff`](../../../lean/Hansen_METRICS/Ch04/FiniteSampleAndGaussMarkov.lean#L6098-L6131)

---

### Definition (4.9 generalized linear regression covariance model)

**Depends on:** none

**Statement.**
Take the linear regression model in matrix format

$$
    𝒀=𝑿 \beta+𝒆 . \qquad (4.17)
$$

Consider a generalized situation where the observation errors are possibly correlated and/or heteroskedastic. Specifically, suppose that

$$
    \begin{gathered}
    𝔼[𝒆 \mid 𝑿]=0  \qquad (4.18)
    \end{gathered}
$$

$$
    \begin{gathered}
    \mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿]=\Sigma \sigma^{2} \qquad (4.19)
    \end{gathered}
$$

for some $n \times n$ matrix ${\Sigma\gt0}$, possibly a function of $𝑿$, and some scalar $\sigma^{2}$. This includes the independent sampling framework where $\Sigma$ is diagonal but allows for non-diagonal covariance matrices as well. As a scaled covariance matrix, $\Sigma$ is necessarily symmetric and positive semi-definite.

**Note (addendum).** Mathematical completion: Any conditional covariance matrix $\mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿]$ is automatically symmetric positive semidefinite ($\ge 𝟎$), while (4.19) **additionally requires strict positive definiteness** $\Sigma = \Sigma(𝑿) \gt 𝟎$ a.s. (`Matrix.PosDef`, along with $\sigma^{2} \gt 0$ and $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, $n \ge k \ge 1$) so that $\Sigma^{-1} \gt 𝟎$ and $\Sigma^{-1/2} \gt 𝟎$ exist in `Theorem 4.5` and (4.22). Note that $\sigma^{2}$ and $\Sigma$ are not separately identified from $\mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿] = \sigma^{2}\Sigma$ without a scale normalization such as $\mathop{\mathrm{tr}}\nolimits(\Sigma) = n$ or $\Sigma _ {11} = 1$, because $(c\sigma^{2})(c^{-1}\Sigma) = \sigma^{2}\Sigma$ for every $c \gt 0$; however, both $\widetilde{\beta} _ {\mathrm{gls}} = (𝑿'\Sigma^{-1}𝑿)^{-1}𝑿'\Sigma^{-1}𝒀$ and the lower bound $\sigma^{2}(𝑿'\Sigma^{-1}𝑿)^{-1}$ are completely invariant to this scale factor.

**Note.** Section 4.9 Generalized Least Squares. Source passage: Ch_04/Ch_04.md, lines 472-492; manuscript p. 107.

---

### Result (4.9 OLS moments with correlated errors)

**Depends on:** Definition (4.9 generalized linear regression covariance model), Exercise 4.5

**Regime.** Possibly correlated or heteroskedastic errors, zero conditional mean, scaled positive definite conditional covariance and full column rank.

**Delivers.** Conditional mean and conditional covariance of OLS with a general error covariance matrix.

**Statement.**
Under these assumptions, by arguments similar to the previous sections we can calculate the expectation and variance of the OLS estimator:

$$
    \begin{gathered}
    𝔼[\widehat{\beta} \mid 𝑿]=\beta  \qquad (4.20)
    \end{gathered}
$$

$$
    \begin{gathered}
    \mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿]=\sigma^{2}\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} \Sigma 𝑿\right)\left(𝑿^{\prime} 𝑿\right)^{-1} \qquad (4.21)
    \end{gathered}
$$

**Proof.** Not proved in source. The book says: “(see Exercise 4.5).”

**Note (addendum).** Mathematical completion (omitted proof of (4.20)–(4.21) and Zyskind's OLS = GLS equivalence): Assume $n \ge k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ on the conditioning event, $𝔼[𝒆 \mid 𝑿] = 𝟎$ a.s. (4.18), and $\mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿] = 𝔼[𝒆𝒆' \mid 𝑿] = \sigma^{2}\Sigma$ a.s. (4.19) for $0 \le \sigma^{2} \lt \infty$ and a $\sigma(𝑿)$-measurable symmetric matrix $\Sigma \ge 𝟎$ with $\mathop{\mathrm{tr}}\nolimits(\Sigma) \lt \infty$ a.s. (making the proof self-contained without unverified `Exercise 4.5`; note $\Sigma \gt 𝟎$ is not required for (4.20)–(4.21)). Substituting $𝒀 = 𝑿\beta + 𝒆$ into $\widehat{\beta} = (𝑿'𝑿)^{-1}𝑿'𝒀$ gives $\widehat{\beta} - \beta = (𝑿'𝑿)^{-1}𝑿'𝒆$. Pulling out the $\sigma(𝑿)$-measurable matrix $(𝑿'𝑿)^{-1}𝑿'$ via `Theorem 2.3` yields $𝔼[\widehat{\beta} - \beta \mid 𝑿] = (𝑿'𝑿)^{-1}𝑿'𝔼[𝒆 \mid 𝑿] = 𝟎$ a.s., proving (4.20), and $\mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿] = 𝔼[(\widehat{\beta} - \beta)(\widehat{\beta} - \beta)' \mid 𝑿] = (𝑿'𝑿)^{-1}𝑿'𝔼[𝒆𝒆' \mid 𝑿]𝑿(𝑿'𝑿)^{-1} = \sigma^{2}(𝑿'𝑿)^{-1}(𝑿'\Sigma 𝑿)(𝑿'𝑿)^{-1}$, proving (4.21). Furthermore, when $\Sigma \gt 𝟎$ and $\sigma^{2} \gt 0$, **Zyskind's theorem** (Zyskind (1967, Theorem 2)) characterizes when OLS loses no efficiency relative to GLS: $(𝑿'𝑿)^{-1}(𝑿'\Sigma 𝑿)(𝑿'𝑿)^{-1} = (𝑿'\Sigma^{-1}𝑿)^{-1}$ (equivalently $\widehat{\beta} = \widetilde{\beta} _ {\mathrm{gls}}$ for all $𝒀 \in ℝ^{n}$) **if and only if** $\Sigma 𝑷 = 𝑷\Sigma$ where $𝑷 = 𝑿(𝑿'𝑿)^{-1}𝑿'$, i.e., $\mathop{\mathrm{col}}\nolimits(𝑿)$ is a $\Sigma$-invariant subspace ($\Sigma 𝑿 = 𝑿𝑸$ for some $k \times k$ matrix $𝑸$).

**Note.** The book defers the proof to Exercise 4.5, which is marked UNVERIFIED (an exercise posed without a solution). Section 4.9 Generalized Least Squares. Source passage: Ch_04/Ch_04.md, lines 494-506; manuscript p. 107.

**Note (references).** (1) Zyskind, G. (1967). "On canonical forms, non-negative covariance matrices and best and simple least squares linear estimators in linear models." The Annals of Mathematical Statistics, 38(4), 1092–1109. · [DOI 10.1214/aoms/1177698779](https://doi.org/10.1214/aoms/1177698779)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/FiniteSampleAndGaussMarkov.lean#L6133-L6151)

---

[Previous part](part_01.md) · [Next part](part_03.md)
