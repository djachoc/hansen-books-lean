[Econometrics: records](../README.md) / [`ch07`](../ch07.md) / part 1 of 5

### Definition (7.1 linear projection coefficient)

**Depends on:** none

**Statement.**
It turns out that the asymptotic theory of least squares estimation applies equally to the projection model and the linear CEF model. Therefore the results in this chapter will be stated for the broader projection model described in Section 2.18. Recall that the model is $Y=X^{\prime} \beta+e$ with the linear projection coefficient $\beta=\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼[X Y]$.

**Note (addendum).** Mathematical completion: Well-posedness of the population linear projection coefficient $\beta = (𝔼[XX'])^{-1}𝔼[XY] \in ℝ^{k}$ and residual $e := Y - X'\beta$ on $(\Omega, ℱ, ℙ)$ requires $(Y, X) : \Omega \to ℝ \times ℝ^{k}$ to be Borel measurable with $𝔼[Y^{2}] \lt \infty$, $𝔼\Vert X\Vert^{2} \lt \infty$ (`MemLp Y 2 P` and `MemLp X 2 P` in `Mathlib`, ensuring $\vert 𝔼[X _ {j}X _ {\ell}]\vert \le (𝔼[X _ {j}^{2}]𝔼[X _ {\ell}^{2}])^{1/2} \lt \infty$ and $\vert 𝔼[X _ {j}Y]\vert \le (𝔼[X _ {j}^{2}]𝔼[Y^{2}])^{1/2} \lt \infty$ by Cauchy–Schwarz), and $𝑸 _ {XX} := 𝔼[XX'] \gt 0$ (`Matrix.PosDef`). Under these conditions (`Theorem 2.9`), $\beta$ is the unique minimizer of $𝔼[(Y - X'b)^{2}]$ over $b \in ℝ^{k}$, and $e$ satisfies $𝔼[e^{2}] = 𝔼[Y^{2}] - \beta'𝑸 _ {XX}\beta \lt \infty$ together with population orthogonality $𝔼[X e] = 0$, which is strictly weaker than the linear CEF condition $𝔼[e \mid X] = 0$ a.s. whenever $𝔼[Y \mid X]$ is nonlinear in $X$.

**Note.** Section 2.18 supplies the linear projection model used throughout the chapter. The error is the projection residual. Section 7.1 Introduction. Source passage: Ch_07/Ch_07.md, lines 7-7; manuscript p. 162.

---

### Assumption 7.1

**Depends on:** none

**Regime.** i.i.d. observations, finite second moments of Y and X, positive definite regressor moment matrix.

**Statement.**
**Assumption 7.1**

1. The variables $\left(Y _ {i}, X _ {i}\right), i=1, \ldots, n$, are i.i.d.
2. $𝔼\left[Y^{2}\right]\lt\infty$.
3. $𝔼\Vert X\Vert^{2}\lt\infty$.
4. $𝑸 _ {X X}=𝔼\left[X X^{\prime}\right]$ is positive definite.

**Note (addendum).** Mathematical completion: Formally, $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ are mutually independent, identically distributed Borel-measurable random elements on $(\Omega, ℱ, ℙ)$ with common law matching $(Y, X) \in L^{2}(ℙ; ℝ) \times L^{2}(ℙ; ℝ^{k})$, where $\Vert X\Vert = (\sum _ {j=1}^{k} X _ {j}^{2})^{1/2}$ is the Euclidean norm (`Assumption 2.1`). Because $𝑸 _ {X X} = 𝔼[X X']$ is automatically symmetric positive semidefinite ($v'𝑸 _ {XX}v = 𝔼[(v'X)^{2}] \ge 0$ for all $v \in ℝ^{k}$), Condition 4 ($𝑸 _ {XX} \gt 0$, equivalently $\lambda _ {\min}(𝑸 _ {XX}) \gt 0$) holds if and only if $ℙ(v'X = 0) \lt 1$ for every nonzero $v \in ℝ^{k} \setminus \lbrace0\rbrace$ (no almost-sure linear dependence among the coordinates of $X$). Note that while Condition 2 ($𝔼[Y^{2}] \lt \infty$) is required for $\sigma^{2} = 𝔼[e^{2}] \lt \infty$ in `Theorem 7.4`, consistency $\widehat{\beta} \xrightarrow{p} \beta$ via $\widehat{\beta} - \beta = \widehat{𝑸} _ {XX}^{-1}\widehat{𝑸} _ {Xe}$ in `Theorem 7.1` requires only $𝔼\Vert X\Vert^{2} \lt \infty$, $𝑸 _ {XX} \gt 0$, and $𝔼\Vert Xe\Vert \lt \infty$ with $𝔼[X e] = 0$.

**Note.** Section 7.1 restates random sampling and finite second moments from Assumptions 1.2 and 2.1. Section 7.1 Introduction. Source passage: Ch_07/Ch_07.md, lines 11-16; manuscript p. 162.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/ConsistencyAndCLT.lean#L243-L252)

---

### Definition (7.2 OLS sample moments)

**Depends on:** Definition (7.1 linear projection coefficient)

**Statement.**
First, observe that the OLS estimator

$$
    \widehat{\beta}=\left(\frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)^{-1}\left(\frac{1}{n} \sum _ {i=1}^{n} X _ {i} Y _ {i}\right)=\widehat{𝑸} _ {X X}^{-1} \widehat{𝑸} _ {X Y}
$$

is a function of the sample moments $\widehat{𝑸} _ {X X}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}$ and $\widehat{𝑸} _ {X Y}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i} Y _ {i}$.

**Note (addendum).** Mathematical completion: Even under `Assumption 7.1` ($𝑸 _ {XX} \gt 0$), at any fixed $n$ the sample second-moment matrix $\widehat{𝑸} _ {XX} = n^{-1}\sum _ {i=1}^{n} X _ {i}X _ {i}' \ge 0$ can be singular with positive probability: deterministically whenever $n \lt k$ ($\mathop{\mathrm{rank}}\nolimits(\widehat{𝑸} _ {XX}) \le n \lt k$), and with positive probability for every $n \ge k$ when $X$ has discrete support (for instance, if $X _ {i} = (1, D _ {i})'$ with $D _ {i} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Bernoulli}(p)$, $p \in (0, 1)$, then $ℙ(\det\widehat{𝑸} _ {XX} = 0) = p^{n} + (1 - p)^{n} \gt 0$). Adopting `Mathlib`'s total matrix-inverse convention (`Matrix.inv`, which maps singular matrices to ${0}$) or the Moore–Penrose pseudoinverse $\widehat{𝑸} _ {XX}^{+}$ outside $E _ {n} := \lbrace\det\widehat{𝑸} _ {XX} \gt 0\rbrace$ makes $\widehat{\beta} = \widehat{𝑸} _ {XX}^{-1}\widehat{𝑸} _ {XY}$ a globally defined Borel-measurable $ℝ^{k}$-valued random vector for all $n \ge 1$, while $ℙ(E _ {n}) \to 1$ under `Assumption 7.1` ensures the $\text{off-}E _ {n}$ convention contributes $o _ {p}(1)$.

**Note.** The XX and XY subscripts denote the regressor second moment and the regressor–outcome cross moment. Section 7.2 Consistency of Least Squares Estimator. Source passage: Ch_07/Ch_07.md, lines 26-32; manuscript p. 163.

---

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

---

### Result (7.2 stochastic-order form of OLS consistency)

**Depends on:** Theorem 7.1

**Regime.** i.i.d. observations, finite second moments of Y and X, positive definite regressor moment matrix. Inherited: Assumption 7.1.

**Delivers.** A little-o probability representation of the OLS estimation error.

**Statement.**

$$
    \widehat{\beta}=\beta+o _ {p}(1) . \qquad (7.4)
$$

**Proof.**
Theorem 7.1 states that the OLS estimator $\widehat{\beta}$ converges in probability to $\beta$ as $n$ increases and thus $\widehat{\beta}$ is consistent for $\beta$. In the stochastic order notation, Theorem 7.1 can be equivalently written as

**Note (addendum).** Mathematical completion: Under `Assumption 7.1`, let $R _ {n} := \widehat{\beta} - \beta \in ℝ^{k}$ (defined Borel-measurably outside $\lbrace\det\widehat{𝑸} _ {XX} \gt 0\rbrace$). Extending `Definition (6.7 little o in probability)` to $ℝ^{k}$-valued sequences via the Euclidean norm $\Vert\cdot\Vert$ (`Result (6.2 componentwise convergence in probability)`), $R _ {n} = o _ {p}(1)$ means $R _ {n} \xrightarrow{p} 0 \in ℝ^{k}$, i.e., $\lim _ {n \to \infty}ℙ[\Vert\widehat{\beta} - \beta\Vert \gt \delta] = 0$ for every ${\delta \gt 0}$, which by `Definition 6.1` is equivalent to $\widehat{\beta} \xrightarrow{p} \beta$ (`Theorem 7.1`) and decomposes $\widehat{\beta} = \beta + R _ {n} = \beta + o _ {p}(1)$.

**Note.** The preceding sentence identifies this expression as the stochastic-order restatement of Theorem 7.1. Section 7.2 Consistency of Least Squares Estimator. Source passage: Ch_07/Ch_07.md, lines 92-94; proof lines 90-90; manuscript p. 164.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/ConsistencyAndCLT.lean#L575-L597)

---

### Definition (7.3 asymptotic distribution)

**Depends on:** none

**Statement.**
In this section we derive an approximation typically called the **asymptotic distribution**.

**Note (addendum).** Mathematical completion: Because consistency $\widehat{\beta} _ {n} \xrightarrow{p} \beta$ (`Theorem 7.1`) implies that the unscaled sampling law of $\widehat{\beta} _ {n}$ converges weakly to the degenerate Dirac mass $\delta _ {\beta}$ at $\beta$ (`hansen_2022_probabilitystatistics :: Result (8.2 convergence to a constant)`), the nondegenerate "asymptotic distribution" refers to the weak limit law (`Definition 6.2`) of the centered, $\sqrt{n}$-scaled sequence $\sqrt{n}(\widehat{\beta} _ {n} - \beta) \xrightarrow{d} \mathrm{N}(0, 𝑽 _ {\beta})$, which motivates the $\text{finite-}n$ normal approximation $\widehat{\beta} _ {n} \approx \mathrm{N}(\beta, n^{-1}𝑽 _ {\beta})$ pointwise for each fixed data-generating distribution $P$ satisfying `Assumption 7.2`.

**Note.** Here the object being approximated is the sampling distribution of the OLS estimator. Section 7.3 Asymptotic Normality. Source passage: Ch_07/Ch_07.md, lines 110-110; manuscript p. 165.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Definition (7.3 covariance of the regression score)

**Depends on:** Definition (7.1 linear projection coefficient)

**Statement.**
The random pairs $\left(Y _ {i}, X _ {i}\right)$ are i.i.d., meaning that they are independent across $i$ and identically distributed. Any function of $\left(Y _ {i}, X _ {i}\right)$ is also i.i.d. This includes $e _ {i}=Y _ {i}-X _ {i}^{\prime} \beta$ and the product $X _ {i} e _ {i}$. The latter is mean-zero $(𝔼[X e]=0)$ and has $k \times k$ covariance matrix

$$
    \Omega=𝔼\left[(X e)(X e)^{\prime}\right]=𝔼\left[X X^{\prime} e^{2}\right] .
$$

**Note (addendum).** Mathematical completion: For Borel-measurable $(Y, X)$ with $e = Y - X'\beta$, the regression score $U := Xe \in ℝ^{k}$ is Borel measurable; while `Assumption 7.1` guarantees $𝔼\Vert U\Vert \lt \infty$ and $𝔼[U] = 0$, well-posedness of the $k \times k$ covariance matrix $\Omega = \mathop{\mathrm{var}}\nolimits[Xe] = 𝔼[XX'e^{2}]$ requires the finite second score moment $𝔼\Vert U\Vert^{2} = 𝔼[\Vert X\Vert^{2}e^{2}] = \mathop{\mathrm{tr}}\nolimits(\Omega) \lt \infty$ (under which $\vert\Omega _ {j\ell}\vert \le (\Omega _ {jj}\Omega _ {\ell\ell})^{1/2} \le \mathop{\mathrm{tr}}\nolimits(\Omega) \lt \infty$). Whenever $𝔼[\Vert X\Vert^{2}e^{2}] \lt \infty$, $\Omega$ is symmetric positive semidefinite ($v'\Omega v = 𝔼[(v'X)^{2}e^{2}] \ge 0$), and ${\Omega \gt 0}$ (`Matrix.PosDef`) holds if and only if $ℙ((v'X)e = 0) \lt 1$ for all $v \in ℝ^{k} \setminus \lbrace0\rbrace$ (guaranteed when $𝑸 _ {XX} \gt 0$ and $𝔼[e^{2} \mid X] \ge c \gt 0$ a.s.).

**Note.** Section 7.3 Asymptotic Normality. Source passage: Ch_07/Ch_07.md, lines 122-126; manuscript p. 165.

---

### Assumption 7.2

**Depends on:** none

**Regime.** i.i.d. observations, finite fourth moments of Y and X, positive definite regressor moment matrix.

**Statement.**
**Assumption 7.2**

1. The variables $\left(Y _ {i}, X _ {𝒊}\right), i=1, \ldots, n$, are i.i.d..
2. $𝔼\left[Y^{4}\right]\lt\infty$.
3. $𝔼\Vert X\Vert^{4}\lt\infty$.
4. $𝑸 _ {X X}=𝔼\left[X X^{\prime}\right]$ is positive definite.

**Note (addendum).** Mathematical completion: By Lyapunov's inequality (`hansen_2022_probabilitystatistics :: Theorem 2.11`), $𝔼[Y^{2}] \le (𝔼[Y^{4}])^{1/2} \lt \infty$ and $𝔼\Vert X\Vert^{2} \le (𝔼\Vert X\Vert^{4})^{1/2} \lt \infty$, so `Assumption 7.2` strictly implies `Assumption 7.1`; moreover, $(a + b)^{4} \le 8a^{4} + 8b^{4}$ and Cauchy–Schwarz give $𝔼[e^{4}] = 𝔼[(Y - X'\beta)^{4}] \le 8𝔼[Y^{4}] + 8\Vert\beta\Vert^{4}𝔼\Vert X\Vert^{4} \lt \infty$ (part 6 of `Theorem 2.9`). Distinguish the exact role of fourth moments: `Assumption 7.1` alone does not imply $\Omega \lt \infty$ (counterexample: for $X \sim t _ {3}$ and $Y = \xi X$ with independent Rademacher ${\xi \in \lbrace\pm 1\rbrace}$, $\beta = 0$, $𝔼[Y^{2}] = 𝔼[X^{2}] = 3 \lt \infty$, yet $\Omega = 𝔼[X^{2}e^{2}] = 𝔼[X^{4}] = \infty$); marginal fourth moments in `Assumption 7.2` guarantee $𝔼[\Vert X\Vert^{2}e^{2}] \le (𝔼\Vert X\Vert^{4})^{1/2}(𝔼[e^{4}])^{1/2} \lt \infty$ under arbitrary conditional heteroskedasticity and directly yield the WLLN residual-replacement bound (7.23) in `Theorem 7.6` and the $o _ {p}(n^{-1/4})$ uniform residual rate in `Theorem 7.16`, whereas the sharper minimal condition $𝔼\Vert X\Vert^{2} \lt \infty$, $𝑸 _ {XX} \gt 0$, $𝔼[X e] = 0$, and $𝔼[\Vert X\Vert^{2}e^{2}] \lt \infty$ already suffices for both the CLT (`Theorem 7.2`, `Theorem 7.3`) and HC0–HC3 consistency (`Theorem 7.6`, `Theorem 7.7`).

**Note.** Fourth moments strengthen the second-moment conditions used for consistency. Section 7.3 Asymptotic Normality. Source passage: Ch_07/Ch_07.md, lines 136-141; manuscript p. 165.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/ConsistencyAndCLT.lean#L254-L263)

---

### Theorem 7.2

**Depends on:** Assumption 7.2, Definition (7.3 covariance of the regression score), Theorem 6.3, Theorem 2.9

**Regime.** i.i.d. observations, finite fourth moments of Y and X, positive definite regressor moment matrix. Inherited: Assumption 7.2.

**Delivers.** Finiteness of the score covariance and multivariate normal convergence of the normalized score sum.

**Statement.**
**Theorem 7.2** Assumption 7.2 implies that

$$
    \Omega\lt\infty \qquad (7.6)
$$

and

$$
    \frac{1}{\sqrt{n}} \sum _ {i=1}^{n} X _ {i} e _ {i} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0, \Omega) \qquad (7.7)
$$

as $n \rightarrow \infty$.

**Referenced equations:**

$$
    \Vert 𝔼[Y]\Vert \leq 𝔼\Vert Y\Vert . \qquad (\text{B.30})
$$

$$
    𝔼\left\Vert X^{\prime} Y\right\Vert \leq\left(𝔼\Vert X\Vert^{2}\right)^{1 / 2}\left(𝔼\Vert Y\Vert^{2}\right)^{1 / 2} . \qquad (\text{B.32})
$$

**Proof.**
We show below that $\Omega$ has finite elements under a strengthening of Assumption 7.1. Since $X _ {i} e _ {i}$ is i.i.d., mean zero, and finite variance, the central limit theorem (Theorem 6.3) implies

$$
    \frac{1}{\sqrt{n}} \sum _ {i=1}^{n} X _ {i} e _ {i} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0, \Omega) .
$$

Assumption 7.2 implies that $\Omega\lt\infty$. To see this, take its $j \ell^{t h}$ element, $𝔼\left[X _ {j} X _ {\ell} e^{2}\right]$. Theorem 2.9.6 shows that $𝔼\left[e^{4}\right]\lt\infty$. By the expectation inequality (B.30), the $j \ell^{th}$ element of $\Omega$ is bounded by

$$
    \left\vert 𝔼\left[X _ {j} X _ {\ell} e^{2}\right]\right\vert \leq 𝔼\left\vert X _ {j} X _ {\ell} e^{2}\right\vert=𝔼\left[\left\vert X _ {j}\right\vert\left\vert X _ {\ell}\right\vert e^{2}\right] .
$$

By two applications of the Cauchy-Schwarz inequality (B.32), this is smaller than

$$
    \left(𝔼\left[X _ {j}^{2} \mkern0mu X _ {\ell}^{2}\right]\right)^{1 / 2}\left(𝔼\left[e^{4}\right]\right)^{1 / 2} \leq\left(𝔼\left[X _ {j}^{4}\right]\right)^{1 / 4}\left(𝔼\left[X _ {\ell}^{4}\right]\right)^{1 / 4}\left(𝔼\left[e^{4}\right]\right)^{1 / 2}\lt\infty
$$

where the finiteness holds under Assumption 7.2.2 and 7.2.3. Thus $\Omega\lt\infty$.

An alternative way to show that the elements of $\Omega$ are finite is by using a matrix norm $\Vert\cdot\Vert$ (See Appendix A.23). Then by the expectation inequality, the Cauchy-Schwarz inequality, Assumption 7.2.3, and $𝔼\left[e^{4}\right]\lt\infty$,

$$
    \Vert\Omega\Vert \leq 𝔼\left\Vert X X^{\prime} e^{2}\right\Vert=𝔼\left[\Vert X\Vert^{2} e^{2}\right] \leq\left(𝔼\Vert X\Vert^{4}\right)^{1 / 2}\left(𝔼\left[e^{4}\right]\right)^{1 / 2}\lt\infty .
$$

This is a more compact argument (often described as more *elegant*) but such manipulations should not be done without understanding the notation and the applicability of each step of the argument.

Regardless, the finiteness of the covariance matrix means that we can apply the multivariate CLT (Theorem 6.3).

**Note (addendum).** Mathematical completion: In (7.6), the shorthand $\Omega \lt \infty$ denotes entrywise finiteness $\vert\Omega _ {j\ell}\vert \lt \infty$ for all $1 \le j, \ell \le k$ (equivalently $\mathop{\mathrm{tr}}\nolimits(\Omega) = 𝔼[\Vert X\Vert^{2}e^{2}] \lt \infty$), not a Loewner matrix inequality. In the matrix-norm derivation, the exact identity $\Vert XX'e^{2}\Vert = \Vert X\Vert^{2}e^{2}$ holds for both the Frobenius norm $\Vert 𝑨\Vert _ {F} = (\mathop{\mathrm{tr}}\nolimits(𝑨'𝑨))^{1/2}$ ($\Vert xx'\Vert _ {F} = ((x'x)^{2})^{1/2} = \Vert x\Vert^{2}$) and the spectral norm $\Vert 𝑨\Vert _ {\mathrm{op}} = \lambda _ {\max}(𝑨'𝑨)^{1/2}$ (Horn and Johnson (2012, Example 5.6.6)). Under `Assumption 7.2` (or the weaker condition $𝔼\Vert X\Vert^{2} \lt \infty$, $𝑸 _ {XX} \gt 0$, $𝔼[X e] = 0$, and $𝔼[\Vert X\Vert^{2}e^{2}] \lt \infty$), $U _ {i} := X _ {i}e _ {i}$ ($i \ge 1$) are i.i.d. Borel-measurable $ℝ^{k}$-valued random vectors with $𝔼[U _ {1}] = 0$ and $𝔼\Vert U _ {1}\Vert^{2} = 𝔼[\Vert X\Vert^{2}e^{2}] \lt \infty$, so the Multivariate Lindeberg–Lévy CLT (`Theorem 6.3`; `hansen_2022_probabilitystatistics :: Theorem 8.4` and `hansen_2022_probabilitystatistics :: Theorem 8.5` via Cramér–Wold and characteristic functions) yields $n^{-1/2}\sum _ {i=1}^{n} X _ {i}e _ {i} \xrightarrow{d} \mathrm{N}(0, \Omega)$, permitting singular ${\Omega \ge 0}$ (`Result (6.4 singular covariance in the CLT)`). If $𝔼[\Vert X\Vert^{2}e^{2}] = \infty$ (e.g., $X \sim t _ {3}$ and $e = \xi X$ with independent ${\xi \in \lbrace\pm 1\rbrace}$), $n^{-1/2}\sum _ {i=1}^{n} X _ {i}e _ {i}$ fails to converge to a normal law.

**Note.** Section 7.3 gives the CLT step and establishes finiteness both elementwise and by a matrix norm. Section 7.3 Asymptotic Normality. Source passage: Ch_07/Ch_07.md, lines 167-179; proof lines 128-132, 143-165; manuscript p. 166.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/ConsistencyAndCLT.lean#L726-L774). Also: [`theorem_7_2`](../../../lean/Hansen_METRICS/Ch07/ConsistencyAndCLT.lean#L686-L724)

---

### Theorem 7.3

**Depends on:** Assumption 7.2, Theorem 7.1, Theorem 7.2, Definition (7.2 OLS sample moments), Theorem 5.2

**Regime.** i.i.d. observations, finite fourth moments of Y and X, positive definite regressor moment matrix. Inherited: Assumption 7.2.

**Delivers.** Convergence in distribution of the centered, square-root-n scaled OLS estimator to a multivariate normal law with sandwich covariance.

**Statement.**
**Theorem 7.3 Asymptotic Normality of Least Squares Estimator**

Under Assumption 7.2, as $n \rightarrow \infty$

$$
    \sqrt{n}(\widehat{\beta}-\beta) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑽 _ {\beta}\right)
$$

where $𝑸 _ {X X}=𝔼\left[X X^{\prime}\right], \Omega=𝔼\left[X X^{\prime} e^{2}\right]$, and

$$
    𝑽 _ {\beta}=𝑸 _ {X X}^{-1} \Omega 𝑸 _ {X X}^{-1} . \qquad (7.8)
$$

**Referenced equations:**

$$
    \widehat{\beta}-\beta=\widehat{𝑸} _ {X X}^{-1} \widehat{𝑸} _ {X e} \qquad (7.3)
$$

$$
    \widehat{𝑸} _ {X X}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \underset{p}{\longrightarrow} 𝔼\left[X X^{\prime}\right]=𝑸 _ {X X} \qquad (7.1)
$$

$$
    \frac{1}{\sqrt{n}} \sum _ {i=1}^{n} X _ {i} e _ {i} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0, \Omega) \qquad (7.7)
$$

**Proof.**
The derivation starts by writing the estimator as a function of sample moments. One of the moments must be written as a sum of zero-mean random vectors and normalized so that the central limit theorem can be applied. The steps are as follows.

Take equation (7.3) and multiply it by $\sqrt{n}$. This yields the expression

$$
    \sqrt{n}(\widehat{\beta}-\beta)=\left(\frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)^{-1}\left(\frac{1}{\sqrt{n}} \sum _ {i=1}^{n} X _ {i} e _ {i}\right) . \qquad (7.5)
$$

This shows that the normalized and centered estimator $\sqrt{n}(\widehat{\beta}-\beta)$ is a function of the sample average $n^{-1} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}$ and the normalized sample average $n^{-1 / 2} \sum _ {i=1}^{n} X _ {i} e _ {i}$.

Putting together (7.1), (7.5), and (7.7),

$$
    \sqrt{n}(\widehat{\beta}-\beta) \underset{d}{\longrightarrow} 𝑸 _ {X X}^{-1} \mathrm{\nobreakspace N}(0, \Omega)=\mathrm{N}\left(0, 𝑸 _ {X X}^{-1} \Omega 𝑸 _ {X X}^{-1}\right)
$$

as $n \rightarrow \infty$. The final equality follows from the property that linear combinations of normal vectors are also normal (Theorem 5.2).

We have derived the asymptotic normal approximation to the distribution of the least squares estimator.

**Note (addendum).** Mathematical completion: Complete derivation of (7.8): Under `Assumption 7.2` (which implies `Assumption 7.1`), `Theorem 7.1` gives $\widehat{𝑸} _ {XX}^{-1} \xrightarrow{p} 𝑸 _ {XX}^{-1}$ and $ℙ(E _ {n}) \to 1$ where $E _ {n} := \lbrace\det\widehat{𝑸} _ {XX} \gt 0\rbrace$, while `Theorem 7.2` gives $S _ {n} := n^{-1/2}\sum _ {i=1}^{n} X _ {i}e _ {i} \xrightarrow{d} Z \sim \mathrm{N}(0, \Omega)$. On $\Omega$, decompose $\sqrt{n}(\widehat{\beta} - \beta) = \widehat{𝑸} _ {XX}^{-1}S _ {n} + R _ {n}$ where $R _ {n} := (\sqrt{n}(\widehat{\beta} - \beta) - \widehat{𝑸} _ {XX}^{-1}S _ {n})\mathbb{1} _ {E _ {n}^{c}}$ satisfies $ℙ(R _ {n} \ne 0) \le ℙ(E _ {n}^{c}) \to 0$, so $R _ {n} = o _ {p}(1)$. Because $\widehat{𝑸} _ {XX}^{-1}$ and $S _ {n}$ are dependent functions of the same sample, passing from marginal limits to the product uses multivariate Slutsky's theorem (`hansen_2022_probabilitystatistics :: Theorem 8.7`; van der Vaart (1998, Theorem 2.7) and van der Vaart (1998, Lemma 2.8)): since $𝑸 _ {X X}^{-1}$ is deterministic, $(\mathop{\mathrm{vec}}\nolimits(\widehat{𝑸} _ {XX}^{-1}), S _ {n}, R _ {n}) \xrightarrow{d} (\mathop{\mathrm{vec}}\nolimits(𝑸 _ {XX}^{-1}), Z, 0)$, and `Theorem 6.7` applied to $(𝑩, s, r) \mapsto 𝑩s + r$ together with `Theorem 5.2` yields $\sqrt{n}(\widehat{\beta} - \beta) \xrightarrow{d} 𝑸 _ {XX}^{-1}Z \sim \mathrm{N}(0, 𝑸 _ {XX}^{-1}\Omega 𝑸 _ {XX}^{-1})$, whence $\widehat{\beta} - \beta = O _ {p}(n^{-1/2})$ (`Definition (6.7 big O in probability)`). Note that the same proof holds under i.i.d. sampling with $𝔼\Vert X\Vert^{2} \lt \infty$, $𝑸 _ {XX} \gt 0$, $𝔼[X e] = 0$, and $𝔼[\Vert X\Vert^{2}e^{2}] \lt \infty$, and that $𝑽 _ {\beta} \gt 0$ is nondegenerate if and only if ${\Omega \gt 0}$ (Horn and Johnson (2012, Theorem 4.5.8)). Under clustered sampling (`Assumption 4.4`) with $G$ independent clusters of sizes $n _ {g}$ ($\sum _ {g=1}^{G} n _ {g} = n$), Hansen and Lee (2019, Assumption 2), Hansen and Lee (2019, Theorem 2), and Hansen and Lee (2019, Theorem 9) prove that if $(\sum _ {g=1}^{G} n _ {g}^{r})^{2/r}/n \le C \lt \infty$ and $\max _ {1 \le g \le G} n _ {g}^{2}/n \to 0$ for some $2 \le r \le s \lt \infty$ with uniformly bounded ${2}s$-th moments (and identical marginals or $r \lt s$), $\lambda _ {\min}(𝑸 _ {XX,n}) \ge c _ {0} \gt 0$, and $\lambda _ {\min}(\Omega _ {n}) \ge \lambda _ {0} \gt 0$ for $\Omega _ {n} = n^{-1}\sum _ {g=1}^{G}𝔼[𝑿 _ {g}'𝒆 _ {g}𝒆 _ {g}'𝑿 _ {g}]$, then $𝑽 _ {n}^{-1/2}\sqrt{n}(\widehat{\beta} - \beta) \xrightarrow{d} \mathrm{N}(0, 𝑰 _ {k})$ with $𝑽 _ {n} = 𝑸 _ {XX,n}^{-1}\Omega _ {n}𝑸 _ {XX,n}^{-1}$ even when components of $\widehat{\beta}$ converge at heterogeneous rates between $G^{-1/2}$ and $n^{-1/2}$.

**Note.** The argument rescales the normal equations, combines the weak-law and CLT limits, then applies a linear transformation to the Gaussian limit. Section 7.3 Asymptotic Normality. Source passage: Ch_07/Ch_07.md, lines 191-203; proof lines 112-120, 181-189; manuscript p. 166.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Hansen, Bruce E. and Seojeong Lee (2019): “Asymptotic Theory for Clustered Samples,” *Journal of Econometrics*, 210, 268-290. · [DOI 10.1016/j.jeconom.2019.02.001](https://doi.org/10.1016/j.jeconom.2019.02.001) (3) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (4) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/ConsistencyAndCLT.lean#L776-L992)

---

### Definition (7.3 asymptotic covariance matrix and sandwich form)

**Depends on:** Definition (7.2 OLS sample moments), Definition (7.3 covariance of the regression score)

**Statement.**
The matrix $𝑽 _ {\beta}=𝑸 _ {X X}^{-1} \Omega 𝑸 _ {X X}^{-1}$ is the variance of the asymptotic distribution of $\sqrt{n}(\widehat{\beta}-\beta)$. Consequently, $𝑽 _ {\beta}$ is often referred to as the **asymptotic covariance matrix** of $\widehat{\beta}$. The expression $𝑽 _ {\beta}=𝑸 _ {X X}^{-1} \Omega 𝑸 _ {X X}^{-1}$ is called a **sandwich** form as the matrix $\Omega$ is sandwiched between two copies of $𝑸 _ {X X}^{-1}$.

**Note (addendum).** Mathematical completion: Because $𝑸 _ {XX} \gt 0$ is symmetric (so $(𝑸 _ {X X}^{-1})' = 𝑸 _ {X X}^{-1}$) and $\Omega = 𝔼[XX'e^{2}] \ge 0$ is symmetric positive semidefinite, the sandwich congruence $𝑽 _ {\beta} = 𝑸 _ {XX}^{-1}\Omega(𝑸 _ {XX}^{-1})'$ is symmetric positive semidefinite with $\mathop{\mathrm{rank}}\nolimits(𝑽 _ {\beta}) = \mathop{\mathrm{rank}}\nolimits(\Omega)$ (`Theorem A.4`; Horn and Johnson (2012, Theorem 4.5.8)). Crucially, $𝑽 _ {\beta}$ is the covariance matrix of the limiting Gaussian law of $\sqrt{n}(\widehat{\beta} - \beta)$, *not* necessarily $\lim _ {n \to \infty}\mathop{\mathrm{var}}\nolimits[\sqrt{n}(\widehat{\beta} - \beta)]$: unconditional finite-sample second moments of $\widehat{\beta}$ can be infinite (e.g., for $k = 1$, $X _ {i} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(0, 1)$, and $n \in \lbrace1, 2\rbrace$, $𝔼[(\sum _ {i=1}^{n} X _ {i}^{2})^{-2}] = \infty$), and convergence of finite-sample moments to $𝑽 _ {\beta}$ requires uniform integrability of $\Vert\sqrt{n}(\widehat{\beta} - \beta)\Vert^{2}$ (`Theorem 6.14`).

**Note.** Section 7.3 Asymptotic Normality. Source passage: Ch_07/Ch_07.md, lines 207-207; manuscript p. 166.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Result (7.3 scaled conditional covariance)

**Depends on:** Assumption 7.2, Definition (7.3 asymptotic covariance matrix and sandwich form)

**Regime.** i.i.d. linear CEF model, finite fourth moments and nonsingular regressor second moment as in Section 7.3.

**Delivers.** Convergence in probability of n times the conditional OLS covariance to the asymptotic covariance.

**Statement.**
Indeed, as $n \rightarrow \infty, n 𝑽 _ {\widehat{\beta}} \xrightarrow[p]{ } 𝑽 _ {\beta}$.

**Referenced equations:**

$$
    𝑽 _ {\beta}=𝑸 _ {X X}^{-1} \Omega 𝑸 _ {X X}^{-1} . \qquad (7.8)
$$

$$
    𝑽 _ {\widehat{\beta}}=\mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿]=\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝑫 𝑿\right)\left(𝑿^{\prime} 𝑿\right)^{-1} \qquad (4.10)
$$

**Proof.**
It is useful to compare the variance of the asymptotic distribution given in (7.8) and the finite-sample conditional variance in the CEF model as given in (4.10):

$$
    𝑽 _ {\widehat{\beta}}=\mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿]=\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝑫 𝑿\right)\left(𝑿^{\prime} 𝑿\right)^{-1} . \qquad (7.9)
$$

Notice that $𝑽 _ {\widehat{\beta}}$ is the exact conditional variance of $\widehat{\beta}$ and $𝑽 _ {\beta}$ is the asymptotic variance of $\sqrt{n}(\widehat{\beta}-\beta)$. Thus $𝑽 _ {\beta}$ should be (roughly) $n$ times as large as $𝑽 _ {\widehat{\beta}}$, or $𝑽 _ {\beta} \approx n 𝑽 _ {\widehat{\beta}}$. Indeed, multiplying (7.9) by $n$ and distributing we find

$$
    n 𝑽 _ {\widehat{\beta}}=\left(\frac{1}{n} 𝑿^{\prime} 𝑿\right)^{-1}\left(\frac{1}{n} 𝑿^{\prime} 𝑫 𝑿\right)\left(\frac{1}{n} 𝑿^{\prime} 𝑿\right)^{-1}
$$

which looks like an estimator of $𝑽 _ {\beta}$.

**Note (addendum).** Mathematical completion: Formula (7.9) requires the linear CEF regression assumption $𝔼[e _ {i} \mid X _ {i}] = 0$ a.s. (`Assumption 4.1`) in addition to i.i.d. sampling with $𝔼\Vert X\Vert^{2} \lt \infty$, $𝑸 _ {XX} \gt 0$, and $𝔼[\Vert X\Vert^{2}e^{2}] \lt \infty$ (implied by `Assumption 7.2`), with $𝑫 = \mathop{\mathrm{diag}}\nolimits(\sigma^{2}(X _ {1}), \dots, \sigma^{2}(X _ {n}))$ and $\sigma^{2}(X _ {i}) := 𝔼[e _ {i}^{2} \mid X _ {i}]$. *Proof*: By the conditioning theorem and iterated expectations (`Theorem 2.1`, `Theorem 2.3`), $W _ {i} := X _ {i}X _ {i}'\sigma^{2}(X _ {i})$ ($i \ge 1$) are i.i.d. $\sigma(X _ {i})$-measurable symmetric matrices satisfying $𝔼\Vert W _ {1}\Vert _ {F} = 𝔼[\Vert X\Vert^{2}𝔼[e^{2} \mid X]] = 𝔼[\Vert X\Vert^{2}e^{2}] \lt \infty$ and $𝔼[W _ {1}] = 𝔼[𝔼[XX'e^{2} \mid X]] = \Omega$. Hence `Theorem 6.1` gives $n^{-1}𝑿'𝑫𝑿 = n^{-1}\sum _ {i=1}^{n} W _ {i} \xrightarrow{p} \Omega$, while `Theorem 7.1` gives $(n^{-1}𝑿'𝑿)^{-1} \xrightarrow{p} 𝑸 _ {XX}^{-1}$; applying `Theorem 6.6` to $(𝑨, 𝑩) \mapsto 𝑨𝑩𝑨$ yields $n𝑽 _ {\widehat{\beta}} \xrightarrow{p} 𝑸 _ {XX}^{-1}\Omega 𝑸 _ {XX}^{-1} = 𝑽 _ {\beta}$. (In a misspecified projection where $𝔼[e \mid X] = m(X) - X'\beta \ne 0$, $n\mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿] \xrightarrow{p} 𝑸 _ {XX}^{-1}𝔼[XX'\mathop{\mathrm{var}}\nolimits[Y \mid X]]𝑸 _ {XX}^{-1} \le 𝑽 _ {\beta}$, which is strictly smaller than $𝑽 _ {\beta}$ whenever $ℙ(X𝔼[e \mid X] \ne 0) \gt 0$.)

**Note.** The preceding comparison rescales the exact finite-sample covariance and identifies its sample-moment factors. Section 7.3 Asymptotic Normality. Source passage: Ch_07/Ch_07.md, lines 222-222; proof lines 209-219, 221-221; manuscript p. 167.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/ConsistencyAndCLT.lean#L1163-L1331). Also: [`result_7_3_scaled_conditional_covariance`](../../../lean/Hansen_METRICS/Ch07/ConsistencyAndCLT.lean#L994-L1161)

---

[Next part](part_02.md)
