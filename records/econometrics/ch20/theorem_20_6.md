[Econometrics: records](../README.md) / [`ch20`](README.md)

### Theorem 20.6

**Depends on:** Definition (20.1 linear series regression model and projection approximation), Definition (20.1 series least squares estimator), Definition 20.1, Definition (20.9 normalized regressor length), Definition (20.10 sample and standardized design matrices), Assumption 20.1, Theorem 20.5, Definition (20.11 integrated squared error), Result (Quadratic Inequality B.18)

**Regime.** i.i.d. sample with E[Y^2] < infinity (from (20.1) and proof); delta_K = o(1) as n, K -> infinity; inherited: Assumption 20.1

**Delivers.** ISE consistency of the series estimator: ISE(K) = o_p(1)

**Statement.**
**Theorem 20.6** Under Assumption 20.1 and $\delta _ {K}=o(1)$, then as $n, K \rightarrow \infty$,

$$
    \mathop{\mathrm{ISE}}\nolimits(K)=o _ {p}(1) . \qquad (20.23)
$$

**Referenced equations:**

$$
    r _ {K}(x)=m(x)-X _ {K}(x)^{\prime} \beta _ {K} \qquad (20.12)
$$

$$
    \left(X _ {K}^{\prime} \mkern0mu 𝑸 _ {K}^{-1} X _ {K}\right)^{1 / 2} \leq \zeta _ {K} . \qquad (20.17)
$$

$$
    \begin{aligned}
    \widetilde{X} _ {K i} & =𝑸 _ {K}^{-1 / 2} X _ {K i} \cr
    \widetilde{𝑸} _ {K} & =\frac{1}{n} \sum _ {i=1}^{n} \widetilde{X} _ {K i} \widetilde{X} _ {K i}^{\prime} .
    \end{aligned}
    \qquad (20.18)
$$

$$
    \lambda _ {\max }\left(\widetilde{𝑸} _ {K}^{-1}\right)=1 / \lambda _ {\min }\left(\widetilde{𝑸} _ {K}\right) \xrightarrow{p} 1 . \qquad (20.21)
$$

$$
    𝒃^{\prime} 𝑨 𝒃 \leq\Vert 𝑨\Vert 𝒃^{\prime} 𝒃 . \qquad (\text{B.18})
$$

**Proof.**
Using (20.12) we can write

$$
    \widehat{m} _ {K}(x)-m(x)=X _ {K}(x)^{\prime}\left(\widehat{\beta} _ {K}-\beta _ {K}\right)-r _ {K}(x) . \qquad (20.43)
$$

Since $e _ {K}=r _ {K}+e$ is a projection error it satisfies $𝔼\left[X _ {K} e _ {K}\right]=0$. Since $e$ is a regression error it satisfies $𝔼\left[X _ {K} e\right]=0$. We deduce $𝔼\left[X _ {K} r _ {K}\right]=0$. Hence $\int X _ {K}(x) r _ {K}(x) f(x) d x=𝔼\left[X _ {K} r _ {K}\right]=0$. Also observe that
$\int X _ {K}(x) X _ {K}(x)^{\prime} d F(x)=𝑸 _ {K}$ and $\int r _ {K}(x)^{2} d F(x)=𝔼\left[r _ {K}^{2}\right]=\delta _ {K}^{2}$. Then

$$
    \begin{aligned}
    \mathop{\mathrm{ISE}}\nolimits(K) & =\int\left(X _ {K}(x)^{\prime}\left(\widehat{\beta} _ {K}-\beta _ {K}\right)-r _ {K}(x)\right)^{2} d F(x) \cr
    & =\left(\widehat{\beta} _ {K}-\beta _ {K}\right)^{\prime}\left(\int X _ {K}(x) X _ {K}(x)^{\prime} d F(x)\right)\left(\widehat{\beta} _ {K}-\beta _ {K}\right) \cr
    & -2\left(\widehat{\beta} _ {K}-\beta _ {K}\right)^{\prime}\left(\int X _ {K}(x) r _ {K}(x) d F(x)\right)+\int r _ {K}(x)^{2} d F(x) \cr
    & =\left(\widehat{\beta} _ {K}-\beta _ {K}\right)^{\prime} 𝑸 _ {K}\left(\widehat{\beta} _ {K}-\beta _ {K}\right)+\delta _ {K}^{2} .
    \end{aligned}
    \qquad (20.44)
$$

We calculate that

$$
    \begin{aligned}
    \left(\widehat{\beta} _ {K}-\beta _ {K}\right)^{\prime} 𝑸 _ {K}\left(\widehat{\beta} _ {K}-\beta _ {K}\right) & =\left(𝒆 _ {K}^{\prime} 𝑿 _ {K}\right)\left(𝑿 _ {K}^{\prime} 𝑿 _ {K}\right)^{-1} 𝑸 _ {K}\left(𝑿 _ {K}^{\prime} 𝑿 _ {K}\right)^{-1}\left(𝑿 _ {K}^{\prime} 𝒆 _ {K}\right) \cr
    & =\left(𝒆 _ {K}^{\prime} \widetilde{𝑿} _ {K}\right)\left(\widetilde{𝑿} _ {K}^{\prime} \widetilde{𝑿} _ {K}\right)^{-1}\left(\widetilde{𝑿} _ {K}^{\prime} \widetilde{𝑿} _ {K}\right)^{-1}\left(\widetilde{𝑿} _ {K}^{\prime} 𝒆 _ {K}\right) \cr
    & =n^{-2}\left(𝒆 _ {K}^{\prime} \widetilde{𝑿} _ {K}\right) \widetilde{𝑸} _ {K}^{-1} \widetilde{𝑸} _ {K}^{-1}\left(\widetilde{𝑿} _ {K}^{\prime} 𝒆 _ {K}\right) \cr
    & \leq\left(\lambda _ {\max }\left(\widetilde{𝑸} _ {K}^{-1}\right)\right)^{2}\left(n^{-2} 𝒆 _ {K}^{\prime} \widetilde{𝑿} _ {K} \widetilde{𝑿} _ {K}^{\prime} 𝒆 _ {K}\right) \cr
    & \leq O _ {p}(1)\left(n^{-2} 𝒆 _ {K}^{\prime} 𝑿 _ {K} 𝑸 _ {K}^{-1} \mkern0mu 𝑿 _ {K}^{\prime} 𝒆 _ {K}\right)
    \end{aligned}
    \qquad (20.45)
$$

where $\widetilde{𝑿} _ {K}$ and $\widetilde{𝑸} _ {K}$ are the orthogonalized regressors as defined in (20.18). The first inequality is the Quadratic Inequality (B.18), the second is (20.21).

Using the fact that $X _ {K} e _ {K}$ are mean zero and uncorrelated, (20.17), $𝔼\left[e _ {K}^{2}\right] \leq 𝔼\left[Y^{2}\right]\lt\infty$, and Assumption 20.1.2,

$$
    \begin{aligned}
    𝔼\left[n^{-2} 𝒆 _ {K}^{\prime} 𝑿 _ {K} 𝑸 _ {K}^{-1} \mkern0mu 𝑿 _ {K}^{\prime} 𝒆 _ {K}\right] & =n^{-1} 𝔼\left[X _ {K}^{\prime} \mkern0mu 𝑸 _ {K}^{-1} X _ {K} e _ {K}^{2}\right] \cr
    & \leq \frac{\zeta _ {K}^{2}}{n} 𝔼\left[e _ {K}^{2}\right] \leq o(1) .
    \end{aligned}
    \qquad (20.46)
$$

This shows that (20.45) is $o _ {p}(1)$. Combined with (20.44) we find $\mathop{\mathrm{ISE}}\nolimits(K)=o _ {p}(1)$ as claimed.

**Note (addendum).** Mathematical completion: Implicitly assumes $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ are i.i.d. with $ℙ[X _ {i} \in S] = 1$, $𝔼[Y^{2}] \lt \infty$ (so orthogonal projection gives $𝔼[m(X)^{2}] \le 𝔼[Y^{2}] \lt \infty$, $\delta _ {K}^{2} \lt \infty$, and $𝔼[e^{2}] \lt \infty$), and $K = K _ {n} \to \infty$ (if $K$ were fixed at $K = 1$, $\log K = 0$ in Part 2 of `Assumption 20.1` would not imply $\zeta _ {1}^{2}/n \to 0$, though at fixed $K$ we already have $\zeta _ {K}^{2}/n = O(n^{-1}) \to 0$). Two steps in the proof warrant explicit Lean-4 verification: (1) although line 1151 writes $\int X _ {K}(x)r _ {K}(x)f(x)\thinspace dx = 0$ as if $X$ had a Lebesgue density $f$, no density is needed—for any Borel law $F = P _ {X}$, $\int X _ {K}(x)r _ {K}(x)\thinspace dF(x) = 𝔼[X _ {K}(m(X) - X _ {K}^{\prime}\beta _ {K})] = 𝔼[X _ {K}e _ {K}] - 𝔼[X _ {K}𝔼[e \mid X]] = 0$ by `Theorem 2.3`, establishing (20.44) and $𝔼[\widetilde{X} _ {Ki}r _ {Ki}] = 𝑸 _ {K}^{-1/2}𝔼[X _ {K}r _ {K}(X)] = 0$; (2) (20.45) holds w.p.a. 1 on $E _ {n} = \lbrace\lambda _ {\min}(\widetilde{𝑸} _ {K}) \ge 1/2\rbrace$ (`Theorem 20.5`), where $\Vert\widetilde{𝑸} _ {K}^{-1}\Vert \le 2$, and combining $𝔼\Vert n^{-1}\sum _ {i=1}^{n}\widetilde{X} _ {Ki}r _ {Ki}\Vert _ {2}^{2} = n^{-1}𝔼[\zeta _ {K}(X)^{2}r _ {K}(X)^{2}] \le (\zeta _ {K}^{2}/n)\delta _ {K}^{2} = o(\delta _ {K}^{2})$ (using $\zeta _ {K}^{2}/n \le \zeta _ {K}^{2}\log(K)/n \to 0$ for $K \ge 3$) with $𝔼[\Vert n^{-1}\sum _ {i=1}^{n}\widetilde{X} _ {Ki}e _ {i}\Vert _ {2}^{2} \mid 𝑿] = n^{-2}\sum _ {i=1}^{n}\widetilde{X} _ {Ki}^{\prime}\widetilde{X} _ {Ki}\sigma^{2}(X _ {i})$ yields $(\widehat{\beta} _ {K} - \beta _ {K})^{\prime}𝑸 _ {K}(\widehat{\beta} _ {K} - \beta _ {K}) \le 8\Vert n^{-1}\sum _ {i=1}^{n}\widetilde{X} _ {Ki}r _ {Ki}\Vert _ {2}^{2} + 8\Vert n^{-1}\sum _ {i=1}^{n}\widetilde{X} _ {Ki}e _ {i}\Vert _ {2}^{2}$ on $E _ {n}$ via $\Vert\widetilde{𝑸} _ {K}^{-1}\Vert \le 2$ with `Result (Quadratic Inequality B.18)` and $(a + b)^{2} \le 2a^{2} + 2b^{2}$ (`Result (c2 Inequality B.10)`), whose second term has conditional expectation $\frac{8}{n^{2}}\sum _ {i=1}^{n}\zeta _ {K}(X _ {i})^{2}\sigma^{2}(X _ {i})$ and unconditional expectation bounded by $\frac{8\bar{\sigma}^{2}K}{n}$ whenever $\sigma^{2}(X) \le \bar{\sigma}^{2}$.

**Note.** Section 20.11 Consistent Estimation. Source passage: Ch_20/Ch_20.md, lines 483-487; proof lines 1145-1189; manuscript p. 720.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch20/SeriesRiskBounds.lean#L324-L331)
