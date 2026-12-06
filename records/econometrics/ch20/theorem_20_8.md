[Econometrics: records](../README.md) / [`ch20`](README.md)

### Theorem 20.8

**Depends on:** Definition 20.1, Definition (20.9 normalized regressor length), Theorem 20.4, Theorem 20.5, Definition (20.13 linear functional estimator and variance), Assumption 20.2, Theorem 6.4, Result (Schwarz Inequality B.12), Result (Schwarz Matrix Inequality B.15), Result (Quadratic Inequality B.18)

**Regime.** i.i.d. sample; linear functional theta = a(m) with a_K != 0; n, K -> infinity; inherited: Assumption 20.2 (including Assumption 20.1)

**Delivers.** asymptotic normality of bias-adjusted series functional estimator: sqrt(n) (theta_hat_K - theta + a(r_K)) / V_K^{1/2} ->\_d N(0, 1)

**Statement.**
**Theorem 20.8** Under Assumption 20.2, as $n \rightarrow \infty$,

$$
    \frac{\sqrt{n}\left(\widehat{\theta} _ {K}-\theta+a\left(r _ {K}\right)\right)}{V _ {K}^{1 / 2}} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0,1) . \qquad (20.26)
$$

**Referenced equations:**

$$
    r _ {K}(x)=m(x)-X _ {K}(x)^{\prime} \beta _ {K} \qquad (20.12)
$$

$$
    \left(X _ {K}^{\prime} \mkern0mu 𝑸 _ {K}^{-1} X _ {K}\right)^{1 / 2} \leq \zeta _ {K} . \qquad (20.17)
$$

$$
    \lambda _ {\max }\left(\widetilde{𝑸} _ {K}^{-1}\right)=1 / \lambda _ {\min }\left(\widetilde{𝑸} _ {K}\right) \xrightarrow{p} 1 . \qquad (20.21)
$$

**Proof.**
Using (20.12) and linearity

$$
    \theta=a(m)=a\left(Z _ {K}(x)^{\prime} \beta _ {K}\right)+a\left(r _ {K}\right)=a _ {K}^{\prime} \beta _ {K}+a\left(r _ {K}\right) .
$$

Thus

$$
    \begin{aligned}
    \sqrt{\frac{n}{V _ {K}}}\left(\widehat{\theta} _ {K}-\theta+a\left(r _ {K}\right)\right) & =\sqrt{\frac{n}{V _ {K}}} a _ {K}^{\prime}\left(\widehat{\beta} _ {K}-\beta _ {K}\right) \cr
    & =\sqrt{\frac{1}{n V _ {K}}} a _ {K}^{\prime} \widehat{𝑸} _ {K}^{-1} 𝑿 _ {K}^{\prime} 𝒆 _ {K} \cr
    & =\frac{1}{\sqrt{n V _ {K}}} a _ {K}^{\prime} 𝑸 _ {K}^{-1} 𝑿 _ {K}^{\prime} 𝒆
    \end{aligned}
    \qquad (20.47)
$$

$$
    +\frac{1}{\sqrt{n V _ {K}}} a _ {K}^{\prime}\left(\widehat{𝑸} _ {K}^{-1}-𝑸 _ {K}^{-1}\right) 𝑿 _ {K}^{\prime} 𝒆 \qquad (20.48)
$$

$$
    +\frac{1}{\sqrt{n V _ {K}}} a _ {K}^{\prime} \widehat{𝑸} _ {K}^{-1} 𝑿 _ {K}^{\prime} 𝒓 _ {K} \qquad (20.49)
$$

where we have used $𝒆 _ {K}=𝒆+𝒓 _ {K}$. We take the terms in (20.47)-(20.49) separately. We show that (20.47) is asymptotically normal and (20.48)-(20.49) are asymptotically negligible.

First, take (20.47). We can write

$$
    \frac{1}{\sqrt{n V _ {K}}} a _ {K}^{\prime} 𝑸 _ {K}^{-1} 𝑿 _ {K}^{\prime} 𝒆=\frac{1}{\sqrt{n}} \sum _ {i=1}^{n} \frac{1}{\sqrt{V _ {K}}} a _ {K}^{\prime} 𝑸 _ {K}^{-1} X _ {K i} e _ {i} . \qquad (20.50)
$$

Observe that $a _ {K}^{\prime} 𝑸 _ {K}^{-1} X _ {K i} e _ {i} / \sqrt{V _ {K}}$ are independent across $i$, mean zero, and have variance 1. We will apply Theorem 6.4, for which it is sufficient to verify Lindeberg's condition: For all ${\epsilon\gt0}$

$$
    𝔼\left[\frac{\left(a _ {K}^{\prime} \mkern0mu 𝑸 _ {K}^{-1} X _ {K} e\right)^{2}}{V _ {K}} \mathbb{1}\left\lbrace\frac{\left(a _ {K}^{\prime} \mkern0mu 𝑸 _ {K}^{-1} X _ {K} e\right)^{2}}{V _ {K}} \geq n \epsilon\right\rbrace\right] \rightarrow 0 . \qquad (20.51)
$$

Pick ${\eta\gt0}$. Set $B$ sufficiently large so that $𝔼\left[e^{2} \mathbb{1}\left\lbrace e^{2}\gt B\right\rbrace \mid X\right] \leq \underline{\sigma}^{2} \eta$ which is feasible by Assumption 20.2.1. Pick $n$ sufficiently large so that $\zeta _ {K}^{2} / n \leq \epsilon \underline{\sigma}^{2} / B$, which is feasible under Assumption 20.1.2.

By Assumption 20.2.2

$$
    \begin{aligned}
    V _ {K} & =𝔼\left[\left(a _ {K}^{\prime} \mkern0mu 𝑸 _ {K}^{-1} X _ {K}\right)^{2} e^{2}\right] \cr
    & =𝔼\left[\left(a _ {K}^{\prime} \mkern0mu 𝑸 _ {K}^{-1} X _ {K}\right)^{2} \sigma\left(X^{2}\right)\right] \cr
    & \geq 𝔼\left[\left(a _ {K}^{\prime} \mkern0mu 𝑸 _ {K}^{-1} X _ {K}\right)^{2} \underline{\sigma}^{2}\right] \cr
    & =a _ {K}^{\prime} 𝑸 _ {K}^{-1} 𝔼\left[X _ {K} X _ {K}^{\prime}\right] 𝑸 _ {K}^{-1} a _ {K} \underline{\sigma}^{2} \cr
    & =a _ {K}^{\prime} 𝑸 _ {K}^{-1} a _ {K} \underline{\sigma}^{2} .
    \end{aligned}
    \qquad (20.52)
$$

Then by the Schwarz Inequality, (20.17), (20.52), and $\zeta _ {K}^{2} / n \leq \epsilon \underline{\sigma}^{2} / B$

$$
    \frac{\left(a _ {K}^{\prime} \mkern0mu 𝑸 _ {K}^{-1} X _ {K}\right)^{2}}{V _ {K}} \leq \frac{\left(a _ {K}^{\prime} \mkern0mu 𝑸 _ {K}^{-1} a _ {K}\right)\left(X _ {K}^{\prime} \mkern0mu 𝑸 _ {K}^{-1} X _ {K}\right)}{V _ {K}} \leq \frac{\zeta _ {K}^{2}}{\underline{\sigma}^{2}} \leq \frac{\epsilon}{B} n .
$$

Then the left-side of (20.51) is smaller than

$$
    \begin{aligned}
    𝔼\left[\frac{\left(a _ {K}^{\prime} \mkern0mu 𝑸 _ {K}^{-1} X _ {K}\right)^{2}}{V _ {K}} e^{2} \mathbb{1}\left\lbrace e^{2} \geq B\right\rbrace\right] & =𝔼\left[\frac{\left(a _ {K}^{\prime} \mkern0mu 𝑸 _ {K}^{-1} X _ {K}\right)^{2}}{V _ {K}} 𝔼\left[e^{2} \mathbb{1}\left\lbrace e^{2} \geq B\right\rbrace \mid X\right]\right] \cr
    & \leq 𝔼\left[\frac{\left(a _ {K}^{\prime} \mkern0mu 𝑸 _ {K}^{-1} X _ {K}\right)^{2}}{V _ {K}}\right] \underline{\sigma}^{2} \eta \cr
    & \leq \frac{a _ {K}^{\prime} 𝑸 _ {K}^{-1} a _ {K}}{V _ {K}} \underline{\sigma}^{2} \eta \leq \eta
    \end{aligned}
$$

the final inequality by (20.52). Since $\eta$ is arbitrary this verifies (20.51) and we conclude

$$
    \frac{1}{\sqrt{n V _ {K}}} a _ {K}^{\prime} 𝑸 _ {K}^{-1} 𝑿 _ {K}^{\prime} 𝒆 \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0,1) . \qquad (20.53)
$$

Second, take (20.48). Assumption 20.2 implies $𝔼\left[e^{2} \mid X\right] \leq \bar{\sigma}^{2}\lt\infty$. Since $𝔼[𝒆 \mid 𝑿]=0$, applying $𝔼\left[e^{2} \mid X\right] \leq \bar{\sigma}^{2}$, the Schwarz and Norm Inequalities, (20.52), and Theorems 20.4 and 20.5,

$$
    \begin{aligned}
    & 𝔼\left[\left.\left(\frac{1}{\sqrt{n V _ {K}}} a _ {K}^{\prime}\left(\widehat{𝑸} _ {K}^{-1}-𝑸 _ {K}^{-1}\right) 𝑿 _ {K}^{\prime} 𝒆\right)^{2} \right\rvert\thinspace 𝑿\right] \cr
    & =\frac{1}{n V _ {K}} a _ {K}^{\prime}\left(\widehat{𝑸} _ {K}^{-1}-𝑸 _ {K}^{-1}\right) 𝑿 _ {K}^{\prime} 𝔼\left[𝒆 𝒆^{\prime} \mid 𝑿\right] 𝑿 _ {K}\left(\widehat{𝑸} _ {K}^{-1}-𝑸 _ {K}^{-1}\right) a _ {K} \cr
    & \leq \frac{\bar{\sigma}^{2}}{V _ {K}} a _ {K}^{\prime}\left(\widehat{𝑸} _ {K}^{-1}-𝑸 _ {K}^{-1}\right) \widehat{𝑸} _ {K}\left(\widehat{𝑸} _ {K}^{-1}-𝑸 _ {K}^{-1}\right) a _ {K} \cr
    & \leq \frac{\bar{\sigma}^{2} a _ {K}^{\prime} 𝑸 _ {K}^{-1} a _ {K}}{V _ {K}}\left\Vert\left(\widehat{𝑸} _ {K}^{-1}-𝑸 _ {K}^{-1}\right) \widehat{𝑸} _ {K}\left(\widehat{𝑸} _ {K}^{-1}-𝑸 _ {K}^{-1}\right)\right\Vert \cr
    & =\frac{\bar{\sigma}^{2} a _ {K}^{\prime} 𝑸 _ {K}^{-1} a _ {K}}{V _ {K}}\left\Vert\left(𝑰 _ {K}-\widetilde{𝑸} _ {K}\right)\left(\widetilde{𝑸} _ {K}^{-1}-𝑰 _ {K}\right)\right\Vert \cr
    & \leq \frac{\bar{\sigma}^{2}}{\underline{\sigma}^{2}}\left\Vert 𝑰 _ {K}-\widetilde{𝑸} _ {K}\right\Vert\left\Vert\widetilde{𝑸} _ {K}^{-1}-𝑰 _ {K}\right\Vert \cr
    & \leq \frac{\bar{\sigma}^{2}}{\underline{\sigma}^{2}} o _ {p}(1) .
    \end{aligned}
$$

This establishes that (20.48) is $o _ {p}(1)$.

Third, take (20.49). By the Cauchy-Schwarz inequality, the Quadratic Inequality, (20.52), and (20.21),

$$
    \begin{aligned}
    \left(\frac{1}{\sqrt{n v _ {K}}} a _ {K}^{\prime} \mkern0mu \widehat{𝑸} _ {K}^{-1} \mkern0mu 𝑿 _ {K}^{\prime} 𝒓 _ {K}\right)^{2} & \leq \frac{a _ {K}^{\prime} 𝑸 _ {K}^{-1} a _ {K}}{n v _ {K}} 𝒓 _ {K}^{\prime} 𝑿 _ {K} \widehat{𝑸} _ {K}^{-1} 𝑸 _ {K} \widehat{𝑸} _ {K}^{-1} 𝑿 _ {K}^{\prime} 𝒓 _ {K} \cr
    & \leq \frac{1}{\underline{\sigma}^{2}}\left(\lambda _ {\max } \widetilde{𝑸} _ {K}^{-1}\right)^{2} \frac{1}{n} 𝒓 _ {K}^{\prime} 𝑿 _ {K} 𝑸 _ {K}^{-1} 𝑿 _ {K}^{\prime} 𝒓 _ {K} \cr
    & \leq O _ {p}(1) \frac{1}{n} 𝒓 _ {K}^{\prime} 𝑿 _ {K} 𝑸 _ {K}^{-1} 𝑿 _ {K}^{\prime} 𝒓 _ {K} .
    \end{aligned}
    \qquad (20.54)
$$

Observe that because the observations are independent, $𝔼\left[X _ {K} r _ {K}\right]=0, X _ {K i}^{\prime} 𝑸 _ {K}^{-1} X _ {K i} \leq \zeta _ {K}^{2}$, and $𝔼\left[r _ {K}^{2}\right]=\delta _ {K}^{2}$,

$$
    \begin{aligned}
    𝔼\left[\frac{1}{n} 𝒓 _ {K}^{\prime} 𝑿 _ {K} 𝑸 _ {K}^{-1} \mkern0mu 𝑿 _ {K}^{\prime} 𝒓 _ {K}\right] & =𝔼\left[\frac{1}{n} \sum _ {i=1}^{n} r _ {K i} X _ {K i}^{\prime} \mkern0mu 𝑸 _ {K}^{-1} \mkern0mu \sum _ {i j=1}^{n} X _ {K j} r _ {K j}\right] \cr
    & =𝔼\left[X _ {K}^{\prime} \mkern0mu 𝑸 _ {K}^{-1} X _ {K} r _ {K}^{2}\right] \cr
    & \leq \zeta _ {K}^{2} 𝔼\left[r _ {K}^{2}\right]=\zeta _ {K}^{2} \delta _ {K}^{2}=o(1)
    \end{aligned}
$$

under Assumption 20.2.3. Thus $\frac{1}{n} 𝒓 _ {K}^{\prime} 𝑿 _ {K} 𝑸 _ {K}^{-1} 𝑿 _ {K}^{\prime} 𝒓 _ {K}=o _ {p}(1)$, (20.54) is $o _ {p}(1)$, and (20.49) is $o _ {p}(1)$.

Together, we have shown that

$$
    \sqrt{\frac{n}{V _ {K}}}\left(\widehat{\theta} _ {K}-\theta _ {K}+a\left(r _ {K}\right)\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0,1)
$$

as claimed.

**Note (printed slip).** In the opening display of the proof, the series approximation argument inside $a(\cdot)$ prints $Z _ K(x)^{\prime} \beta _ K$; read $X _ K(x)^{\prime} \beta _ K$.

**Note (printed slip).** In the variance lower-bound display (20.52), the conditional variance prints $\sigma(X^2)$; read $\sigma^2(X)$.

**Note (printed slip).** In display (20.54) of the proof, the variance normalization in the denominator prints lowercase $v _ K$; read $V _ K$.

**Note (printed slip).** In the expectation expansion immediately following (20.54), the second summation index prints $\sum _ {i j=1}^{n}$; read $\sum _ {j=1}^{n}$.

**Note (printed slip).** In the concluding display of the proof, the target functional prints $\theta _ K$; read $\theta$ as in (20.26) and (20.47).

**Note (addendum).** Mathematical completion (valid proof repairing an algebraic error in (20.48); the (20.54) step is valid as printed): Assume $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ are i.i.d. with $ℙ[X _ {i} \in S] = 1$, $K = K _ {n} \to \infty$, and $a _ {K} \ne 0$ for all large $K$ (so $V _ {K} \ge \underline{\sigma}^{2}a _ {K}^{\prime}𝑸 _ {K}^{-1}a _ {K} \gt 0$). Audit of the printed proof uncovers one purely algebraic error, in $R _ {n1}$, while the $R _ {n2}$ step is valid: (1) *Repair of line 1292 (*$R _ {n1}$): After (20.53), line 1291 obtains $\frac{\bar{\sigma}^{2}}{V _ {K}}a _ {K}^{\prime}(\widehat{𝑸} _ {K}^{-1} - 𝑸 _ {K}^{-1})\widehat{𝑸} _ {K}(\widehat{𝑸} _ {K}^{-1} - 𝑸 _ {K}^{-1})a _ {K}$ (using $\sup _ {x \in S}\sigma^{2}(x) \le \bar{\sigma}^{2} \lt \infty$ from Part 1 of `Assumption 20.2`), and line 1292 claims this is $\le \frac{\bar{\sigma}^{2}}{V _ {K}}(a _ {K}^{\prime}𝑸 _ {K}^{-1}a _ {K})\Vert(\widehat{𝑸} _ {K}^{-1} - 𝑸 _ {K}^{-1})\widehat{𝑸} _ {K}(\widehat{𝑸} _ {K}^{-1} - 𝑸 _ {K}^{-1})\Vert$ and equates that spectral norm to $\Vert(𝑰 _ {K} - \widetilde{𝑸} _ {K})(\widetilde{𝑸} _ {K}^{-1} - 𝑰 _ {K})\Vert$. Both the inequality and equality on line 1292 are false whenever $𝑸 _ {K} \ne 𝑰 _ {K}$ (at $K = 1, 𝑸 _ {1} = 2, \widehat{𝑸} _ {1} = 1, a _ {1} = 1$, line 1291 is $\frac{\bar{\sigma}^{2}}{4V _ {1}}$, line 1292 is $\frac{\bar{\sigma}^{2}}{8V _ {1}}$, and line 1293 is $\frac{\bar{\sigma}^{2}}{4V _ {1}}$). To prove line 1293 validly on $E _ {n} := \lbrace\lambda _ {\min}(\widetilde{𝑸} _ {K}) \ge 1/2\rbrace$ ($ℙ(E _ {n}) \to 1$ by `Theorem 20.5`), set $\widetilde{a} _ {K} := 𝑸 _ {K}^{-1/2}a _ {K}$ ($\Vert\widetilde{a} _ {K}\Vert _ {2}^{2} = a _ {K}^{\prime}𝑸 _ {K}^{-1}a _ {K}$) and substitute $\widehat{𝑸} _ {K} = 𝑸 _ {K}^{1/2}\widetilde{𝑸} _ {K}𝑸 _ {K}^{1/2}$ directly into line 1291: $a _ {K}^{\prime}(\widehat{𝑸} _ {K}^{-1} - 𝑸 _ {K}^{-1})\widehat{𝑸} _ {K}(\widehat{𝑸} _ {K}^{-1} - 𝑸 _ {K}^{-1})a _ {K} = \widetilde{a} _ {K}^{\prime}(\widetilde{𝑸} _ {K}^{-1} - 𝑰 _ {K})\widetilde{𝑸} _ {K}(\widetilde{𝑸} _ {K}^{-1} - 𝑰 _ {K})\widetilde{a} _ {K} = \widetilde{a} _ {K}^{\prime}(𝑰 _ {K} - \widetilde{𝑸} _ {K})(\widetilde{𝑸} _ {K}^{-1} - 𝑰 _ {K})\widetilde{a} _ {K} \le \Vert\widetilde{a} _ {K}\Vert _ {2}^{2}\Vert\widetilde{𝑸} _ {K} - 𝑰 _ {K}\Vert\Vert\widetilde{𝑸} _ {K}^{-1} - 𝑰 _ {K}\Vert$, giving $𝔼[R _ {n1}^{2}\mathbb{1} _ {E _ {n}} \mid 𝑿] \le \frac{\bar{\sigma}^{2}}{\underline{\sigma}^{2}}\Vert\widetilde{𝑸} _ {K} - 𝑰 _ {K}\Vert\Vert\widetilde{𝑸} _ {K}^{-1} - 𝑰 _ {K}\Vert \xrightarrow{p} 0$ and hence $R _ {n1} \xrightarrow{p} 0$ via conditional Markov's inequality. (2) *Step (20.54) (*$R _ {n2}$*) is valid as printed*: the Quadratic Inequality first gives $\widehat{𝑸} _ {K}^{-1}𝑸 _ {K}\widehat{𝑸} _ {K}^{-1} \le \lambda _ {\max}(\widetilde{𝑸} _ {K}^{-1})^{2}𝑸 _ {K}^{-1}$ with $\lambda _ {\max}(\widetilde{𝑸} _ {K}^{-1}) = O _ {p}(1)$, after which only the nonrandom population matrix $𝑸 _ {K}^{-1}$ remains inside the expectation, so the $i \ne j$ cross terms vanish by independence and $𝔼[X _ {K}r _ {K}] = 0$, and $𝔼[n^{-1}𝒓 _ {K}^{\prime}𝑿 _ {K}𝑸 _ {K}^{-1}𝑿 _ {K}^{\prime}𝒓 _ {K}] = 𝔼[X _ {K}^{\prime}𝑸 _ {K}^{-1}X _ {K}r _ {K}^{2}] \le \zeta _ {K}^{2}\delta _ {K}^{2} = o(1)$ by Part 3 of `Assumption 20.2`; no extra rate condition is needed (the Belloni, Chernozhukov, Chetverikov, and Kato (2015, Lemma 4.1) rate $\sqrt{\zeta _ {K}^{2}\log K/n}\thinspace\zeta _ {K}\delta _ {K} \to 0$ already follows from Part 2 of `Assumption 20.1` and Part 3 of `Assumption 20.2`). (3) *Lindeberg step*: Choosing $B \gt 0$ so $\sup _ {x \in S}𝔼[e^{2}\mathbb{1}\lbrace e^{2} \gt B/2\rbrace \mid X = x] \le \epsilon\underline{\sigma}^{2}$ handles strict vs weak $\lbrace e _ {i}^{2} \ge B\rbrace \subseteq \lbrace e _ {i}^{2} \gt B/2\rbrace$ on line 1272 and verifies (20.51) and yields (20.53), hence (20.26), via the triangular-array Lindeberg CLT (`hansen_2022_probabilitystatistics :: Theorem 9.1`).

**Note.** Section 20.13 Asymptotic Normality. Source passage: Ch_20/Ch_20.md, lines 545-549; proof lines 1209-1330; manuscript p. 723.

**Note (references).** (1) Belloni, Alexandre, Victor Chernozhukov, Denis Chetverikov, and Kengo Kato (2015): “Some new asymptotic theory for least squares series: Pointwise and uniform results,” *Journal of Econometrics*, 186, 345-366. · [DOI 10.1016/j.jeconom.2015.02.014](https://doi.org/10.1016/j.jeconom.2015.02.014) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch20/SeriesSplineAndFunctionalForms.lean#L132-L170). Also: [`theorem_20_8`](../../../lean/Hansen_METRICS/Ch20/SeriesFunctionalNormality.lean#L349-L359)
