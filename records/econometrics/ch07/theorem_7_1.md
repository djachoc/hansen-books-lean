[Econometrics: records](../README.md) / [`ch07`](README.md)

### Theorem 7.1

**Depends on:** Assumption 7.1, Definition (7.1 linear projection coefficient), Definition (7.2 OLS sample moments), Theorem 6.1, Theorem 6.2, Theorem 6.6

**Regime.** i.i.d. observations, finite second moments of Y and X, positive definite regressor moment matrix. Inherited: Assumption 7.1.

**Delivers.** Convergence in probability of the sample moments, the inverse regressor moment matrix and the OLS estimator.

**Statement.**
**Theorem 7.1 Consistency of Least Squares**. Under Assumption 7.1, $\widehat{𝑸} _ {X X} \xrightarrow[p]{ }$ $𝑸 _ {X X}, \widehat{𝑸} _ {X Y} \xrightarrow[p]{ } 𝑸 _ {X Y}, \widehat{𝑸} _ {X X}^{-1} \xrightarrow[p]{ } 𝑸 _ {X X}^{-1}, \widehat{𝑸} _ {X e} \xrightarrow[p]{ } 0$, and $\widehat{\beta} \xrightarrow[p]{ } \beta$ as $n \rightarrow \infty$.

**Referenced equations:**

$$
    \begin{aligned}
    \widehat{\beta} & =\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime}(𝑿 \beta+𝒆)\right) \cr
    & =\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝑿 \beta+\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝒆\right) \cr
    & =\beta+\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒆 . \qquad (4.6)
    \end{aligned}
$$

$$
    𝔼[X e]=0 . \qquad (2.25)
$$

**Proof.**
In this section we use the weak law of large numbers (WLLN, Theorem 6.1 and Theorem 6.2) and continuous mapping theorem (CMT, Theorem 6.6) to show that the least squares estimator $\widehat{\beta}$ is consistent for the projection coefficient $\beta$.

This derivation is based on three key components. First, the OLS estimator can be written as a continuous function of a set of sample moments. Second, the WLLN shows that sample moments converge in probability to population moments. And third, the CMT states that continuous functions preserve convergence in probability. We now explain each step in brief and then in greater detail.

First, observe that the OLS estimator

$$
    \widehat{\beta}=\left(\frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)^{-1}\left(\frac{1}{n} \sum _ {i=1}^{n} X _ {i} Y _ {i}\right)=\widehat{𝑸} _ {X X}^{-1} \widehat{𝑸} _ {X Y}
$$

is a function of the sample moments $\widehat{𝑸} _ {X X}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}$ and $\widehat{𝑸} _ {X Y}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i} Y _ {i}$.

Second, by an application of the WLLN these sample moments converge in probability to their population expectations. Specifically, the fact that $\left(Y _ {i}, X _ {i}\right)$ are mutually i.i.d. implies that any function of $\left(Y _ {i}, X _ {i}\right)$ is i.i.d., including $X _ {i} X _ {i}^{\prime}$ and $X _ {i} Y _ {i}$. These variables also have finite expectations under Assumption 7.1. Under these conditions, the WLLN implies that as $n \rightarrow \infty$,

$$
    \widehat{𝑸} _ {X X}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \underset{p}{\longrightarrow} 𝔼\left[X X^{\prime}\right]=𝑸 _ {X X} \qquad (7.1)
$$

and

$$
    \widehat{𝑸} _ {X Y}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i} Y _ {i} \underset{p}{\longrightarrow} 𝔼[X Y]=𝑸 _ {X Y} .
$$

Third, the CMT allows us to combine these equations to show that $\widehat{\beta}$ converges in probability to $\beta$. Specifically, as $n \rightarrow \infty$,

$$
    \widehat{\beta}=\widehat{𝑸} _ {X X}^{-1} \widehat{𝑸} _ {X Y} \underset{p}{\longrightarrow} 𝑸 _ {X X}^{-1} 𝑸 _ {X Y}=\beta \text {. } \qquad (7.2)
$$

We have shown that $\widehat{\beta} \xrightarrow[p]{ } \beta$ as $n \rightarrow \infty$. In words, the OLS estimator converges in probability to the projection coefficient vector $\beta$ as the sample size $n$ gets large.

To fully understand the application of the CMT we walk through it in detail. We can write

$$
    \widehat{\beta}=g\left(\widehat{𝑸} _ {X X}, \widehat{𝑸} _ {X Y}\right)
$$

where $g(𝑨, 𝒃)=𝑨^{-1} 𝒃$ is a function of $𝑨$ and $𝒃$. The function $𝒈(𝑨, 𝒃)$ is a continuous function of $𝑨$ and $𝒃$ at all values of the arguments such that $𝑨^{-1}$ exists. Assumption 7.1 specifies that $𝑸 _ {X X}$ is positive definite, which means that $𝑸 _ {X X}^{-1}$ exists. Thus $𝒈(𝑨, 𝒃)$ is continuous at $𝑨=𝑸 _ {X X}$. This justifies the application of the CMT in (7.2).

For a slightly different demonstration of (7.2) recall that (4.6) implies that

$$
    \widehat{\beta}-\beta=\widehat{𝑸} _ {X X}^{-1} \widehat{𝑸} _ {X e} \qquad (7.3)
$$

where

$$
    \widehat{𝑸} _ {X e}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i} e _ {i} .
$$

The WLLN and (2.25) imply

$$
    \widehat{𝑸} _ {X e} \xrightarrow[p]{ } 𝔼[X e]=0 .
$$

Therefore

$$
    \widehat{\beta}-\beta=\widehat{𝑸} _ {X X}^{-1} \widehat{𝑸} _ {X e} \underset{p}{\longrightarrow} 𝑸 _ {X X}^{-1} 0=0
$$

which is the same as $\widehat{\beta} \xrightarrow[p]{ } \beta$.

**Note (addendum).** Mathematical completion: Complete step-by-step verification under `Assumption 7.1`: (1) *Integrability and WLLN*: Because $(y, x) \mapsto (\mathop{\mathrm{vec}}\nolimits(xx'), xy, x(y - x'\beta))$ is continuous (hence Borel measurable), the sample summands are i.i.d. by part 1 of `Assumption 7.1`. By Cauchy–Schwarz and part 6 of `Theorem 2.9`, $𝔼\Vert XX'\Vert _ {F} = 𝔼\Vert X\Vert^{2} \lt \infty$, $𝔼\Vert XY\Vert = 𝔼[\Vert X\Vert\vert Y\vert] \le (𝔼\Vert X\Vert^{2})^{1/2}(𝔼[Y^{2}])^{1/2} \lt \infty$, and $𝔼[e^{2}] \le 𝔼[Y^{2}] \lt \infty$ so $𝔼\Vert Xe\Vert \le (𝔼\Vert X\Vert^{2})^{1/2}(𝔼[e^{2}])^{1/2} \lt \infty$ with $𝔼[X e] = 0$ by (2.25). Applying Khintchine's vector WLLN (`Theorem 6.2`; `hansen_2022_probabilitystatistics :: Theorem 7.4` and `hansen_2022_probabilitystatistics :: Theorem 7.6`) gives $\widehat{𝑸} _ {XX} \xrightarrow{p} 𝑸 _ {XX}$, $\widehat{𝑸} _ {XY} \xrightarrow{p} 𝑸 _ {XY}$, and $\widehat{𝑸} _ {Xe} \xrightarrow{p} 0$. (2) *Invertibility w.p.a. 1 and CMT on* $𝒮 _ {++}^{k}$: By Weyl's inequality $\vert\lambda _ {\min}(\widehat{𝑸} _ {XX}) - \lambda _ {\min}(𝑸 _ {XX})\vert \le \Vert\widehat{𝑸} _ {XX} - 𝑸 _ {XX}\Vert _ {F}$ (Horn and Johnson (2012, Corollary 6.3.8)) and `Theorem 6.6` (`hansen_2022_probabilitystatistics :: Theorem 7.7`), $\lambda _ {\min}(\widehat{𝑸} _ {XX}) \xrightarrow{p} \lambda _ {\min}(𝑸 _ {XX}) \gt 0$ (part 4 of `Assumption 7.1`), so $E _ {n} := \lbrace\lambda _ {\min}(\widehat{𝑸} _ {XX}) \ge \frac{1}{2}\lambda _ {\min}(𝑸 _ {XX})\rbrace \subseteq \lbrace\det\widehat{𝑸} _ {XX} \gt 0\rbrace$ satisfies $ℙ(E _ {n}) \to 1$. Extending $𝑨 \mapsto 𝑨^{-1}$ Borel-measurably outside the open set $\mathrm{GL} _ {k}(ℝ)$ (where Cramer's rule $𝑨^{-1} = (\det 𝑨)^{-1}\mathop{\mathrm{adj}}\nolimits(𝑨)$ is continuous), continuity at $𝑸 _ {XX} \in 𝒮 _ {++}^{k} \subset \mathrm{GL} _ {k}(ℝ)$ and `Theorem 6.6` yield $\widehat{𝑸} _ {XX}^{-1} \xrightarrow{p} 𝑸 _ {XX}^{-1}$, and joint convergence (`Result (6.2 componentwise convergence in probability)`) under $(𝑩, 𝒃) \mapsto 𝑩𝒃$ gives $\widehat{\beta} = \widehat{𝑸} _ {XX}^{-1}\widehat{𝑸} _ {XY} \xrightarrow{p} 𝑸 _ {XX}^{-1}𝑸 _ {XY} = \beta$ (and $\widehat{\beta} - \beta = \widehat{𝑸} _ {XX}^{-1}\widehat{𝑸} _ {Xe}\mathbb{1} _ {E _ {n}} + (\widehat{\beta} - \beta)\mathbb{1} _ {E _ {n}^{c}} \xrightarrow{p} 0$). Both moment finiteness and $𝑸 _ {XX} \gt 0$ are essential: if $X _ {i} \equiv 1$ and $e _ {i} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Cauchy}(0, 1)$, $\widehat{\beta} - \beta = \bar{e} \stackrel{d}{=} \mathrm{Cauchy}(0, 1) \overset{p\rule[-0.5ex]{0pt}{0pt}}{\nrightarrow} 0$, while if $\det 𝑸 _ {XX} = 0$, $\beta$ is not uniquely identified. Under clustered sampling (`Assumption 4.4`) with $G$ mutually independent clusters of sizes $n _ {g}$ ($\sum _ {g=1}^{G} n _ {g} = n$), Hansen and Lee (2019, Assumption 1), Hansen and Lee (2019, Theorem 1), and Hansen and Lee (2019, Theorem 8) show $\widehat{\beta} \xrightarrow{p} \beta$ holds provided $\max _ {1 \le g \le G} n _ {g}/n \to 0$ (necessary if within-cluster dependence is unrestricted), $\lambda _ {\min}(n^{-1}\sum _ {g=1}^{G}𝔼[𝑿 _ {g}'𝑿 _ {g}]) \ge c _ {0} \gt 0$, and $(Y _ {i g}, X _ {i g})$ have identical marginals with finite second moments (or uniformly bounded $(2+\delta)$-th moments).

**Note.** Section 7.2 gives the moment and continuous-mapping argument and then a second derivation using the projection error. The projection coefficient and the sample moments are specified in Sections 7.1–7.2. The theorem also states convergence of the regressor–error moment to zero. Section 7.2 Consistency of Least Squares Estimator. Source passage: Ch_07/Ch_07.md, lines 88-88; proof lines 22-86; manuscript p. 164.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Hansen, Bruce E. and Seojeong Lee (2019): “Asymptotic Theory for Clustered Samples,” *Journal of Econometrics*, 210, 268-290. · [DOI 10.1016/j.jeconom.2019.02.001](https://doi.org/10.1016/j.jeconom.2019.02.001) (3) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/ConsistencyAndCLT.lean#L496-L573)
