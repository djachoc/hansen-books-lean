[Econometrics: records](../README.md) / [`ch20`](../ch20.md) / part 4 of 6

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

---

### Theorem 20.9

**Depends on:** Definition (20.1 series least squares estimator), Definition 20.1, Definition (20.13 linear functional estimator and variance), Assumption 20.2, Theorem 20.8

**Regime.** i.i.d. sample; fixed evaluation point x with X_K(x) != 0; n, K -> infinity; inherited: Assumption 20.2

**Delivers.** pointwise asymptotic normality with approximation bias: sqrt(n) (m_hat_K(x) - m(x) + r_K(x)) / V_K^{1/2}(x) ->\_d N(0, 1)

**Statement.**
**Theorem 20.9** Under Assumption 20.2, as $n \rightarrow \infty$,

$$
    \frac{\sqrt{n}\left(\hat{m} _ {K}(x)-m(x)+r _ {K}(x)\right)}{V _ {K}^{1 / 2}(x)} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0,1) \qquad (20.27)
$$

where $V _ {K}(x)=X _ {K}(x)^{\prime} 𝑸 _ {K}^{-1} \Omega _ {K} 𝑸 _ {K}^{-1} X _ {K}(x)$.

**Proof.**
A special yet important example of a linear estimator is the regression function at a fixed point $x$. In the notation of the previous section, $a(m)=m(x)$ and $a _ {K}=X _ {K}(x)$. The series estimator of $m(x)$ is $\widehat{\theta} _ {K}=\widehat{m} _ {K}(x)=X _ {K}(x)^{\prime} \widehat{\beta} _ {K}$. As this is a key problem of interest we restate the asymptotic result of Theorem 20.8 for this estimator.

**Note (addendum).** Mathematical completion: Specializing `Theorem 20.8` to pointwise evaluation $a(m) = m(x)$ at fixed $x \in S$ ($a _ {K} = X _ {K}(x)$, $a(m _ {K}) = m _ {K}(x){}$) additionally requires $X _ {K}(x) \ne 0$ for all large $K$ so $V _ {K}(x) \ge \underline{\sigma}^{2}\zeta _ {K}(x)^{2} \gt 0$ (guaranteed for all $x$ whenever $1 \in \mathop{\mathrm{span}}\nolimits(X _ {K})$ as in polynomial and spline bases, whereas pure sine series $X _ {K}(x) = (\sin(\pi x), \dots, \sin(K\pi x))^{\prime}$ fail at $x = 0$ where $V _ {K}(0) = 0$); no further rate condition is needed, since the printed proof of `Theorem 20.8` is valid under `Assumption 20.2`. Under `Assumption 20.1` and `Assumption 20.2`, $\underline{\sigma}^{2}\zeta _ {K}(x)^{2} \le V _ {K}(x) \le \bar{\sigma}^{2}\zeta _ {K}(x)^{2}$, so $\widehat{m} _ {K}(x) - m _ {K}(x) = O _ {p}(\zeta _ {K}(x)/\sqrt{n})$ converges at rate $O _ {p}(\sqrt{K/n})$ at interior points and for quasi-uniform B-splines, slowing to $O _ {p}(K/\sqrt{n})$ at boundary points $x \in \lbrace a, b\rbrace$ of polynomial series (Li and Racine (2007, Theorem 15.2)).

**Note.** Derived in the paragraph immediately preceding the theorem box by specializing Theorem 20.8 to the evaluation functional $a(m) = m(x)$ with $a _ K = X _ K(x)$ (assuming $X _ K(x) \neq 0$). Commentary notes that under conditional homoskedasticity $V _ K(x) = \sigma^2 \zeta _ K(x)^2$, explaining elevated boundary variance. Section 20.14 Regression Estimation. Source passage: Ch_20/Ch_20.md, lines 565-571; proof lines 563-563; manuscript p. 723.

**Note (references).** (1) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch20/SeriesSplineAndFunctionalForms.lean#L172-L194). Also: [`theorem_20_9`](../../../lean/Hansen_METRICS/Ch20/SeriesFunctionalNormality.lean#L361-L367)

---

### Theorem 20.10

**Depends on:** Definition (20.8 best uniform approximation error), Definition 20.1, Definition (20.9 normalized regressor length), Assumption 20.2, Theorem 20.9, Result (Schwarz Inequality B.12)

**Regime.** i.i.d. sample; fixed evaluation point x (proof uses zeta_K(x) >= 1, e.g. when X_K(x) includes an intercept); undersmoothing rate n delta_K^{*2} -> 0 as n, K -> infinity; inherited: Assumption 20.2

**Delivers.** centered pointwise asymptotic normality without bias term: sqrt(n) (m_hat_K(x) - m(x)) / V_K^{1/2}(x) ->\_d N(0, 1)

**Statement.**
**Theorem 20.10** Under Assumption 20.2, if in addition $n \delta _ {K}^{\ast 2} \rightarrow 0$ then

$$
    \frac{\sqrt{n}\left(\hat{m} _ {K}(x)-m(x)\right)}{V _ {K}^{1 / 2}(x)} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0,1) . \qquad (20.28)
$$

**Referenced equations:**

$$
    \delta _ {K}^{\ast} \stackrel{\text { def }}{=} \inf _ {\beta} \sup _ {x \in S}\left\vert m(x)-X _ {K}(x)^{\prime} \beta\right\vert=\sup _ {x \in S}\left\vert m(x)-X _ {K}(x)^{\prime} \beta _ {K}^{\ast}\right\vert=\sup _ {x \in S}\left\vert r _ {K}^{\ast}(x)\right\vert . \qquad (20.10)
$$

$$
    \zeta _ {K}(x)=\left(X _ {K}(x)^{\prime} 𝑸 _ {K}^{-1} X _ {K}(x)\right)^{1 / 2} \qquad (20.15)
$$

**Proof.**
It is sufficient to show that

$$
    \frac{\sqrt{n}}{V _ {K}^{1 / 2}(x)} r _ {K}(x)=o(1) . \qquad (20.55)
$$

Notice that by Assumption 20.2.2

$$
    \begin{aligned}
    V _ {K}(x) & =X _ {K}(x)^{\prime} 𝑸 _ {K}^{-1} \boldsymbol{\Omega} _ {K} 𝑸 _ {K}^{-1} X _ {K}(x) \cr
    & =𝔼\left[\left(X _ {K}(x)^{\prime} 𝑸 _ {K}^{-1} X _ {K}\right)^{2} e^{2}\right] \cr
    & =𝔼\left[\left(X _ {K}(x)^{\prime} 𝑸 _ {K}^{-1} X _ {K}\right)^{2} \sigma^{2}(X)\right] \cr
    & \geq 𝔼\left[\left(X _ {K}(x)^{\prime} 𝑸 _ {K}^{-1} X _ {K}\right)^{2}\right] \underline{\sigma}^{2} \cr
    & =X _ {K}(x)^{\prime} 𝑸 _ {K}^{-1} 𝔼\left[X _ {K} X _ {K}^{\prime}\right] 𝑸 _ {K}^{-1} X _ {K}(x) \underline{\sigma}^{2} \cr
    & =X _ {K}(x)^{\prime} 𝑸 _ {K}^{-1} X _ {K}(x) \underline{\sigma}^{2} \cr
    & =\zeta _ {K}(x)^{2} \underline{\sigma}^{2} .
    \end{aligned}
    \qquad (20.56)
$$

Using the definitions for $\beta _ {K}^{\ast}, r _ {K}^{\ast}(x)$, and $\delta _ {K}^{\ast}$ from Section 20.8, note that

$$
    r _ {K}(x)=m(x)-X _ {K}^{\prime}(x) \beta _ {K}=r _ {K}^{\ast}(x)+X _ {K}^{\prime}(x)\left(\beta _ {K}^{\ast}-\beta _ {K}\right) .
$$

By the Triangle Inequality, the definition (20.10), the Schwarz Inequality, and definition (20.15)

$$
    \begin{aligned}
    \left\vert r _ {K}(x)\right\vert & \leq\left\vert r _ {K}^{\ast}(x)\right\vert+\left\vert X _ {K}^{\prime}(x)\left(\beta _ {K}^{\ast}-\beta _ {K}\right)\right\vert \cr
    & \leq \delta _ {K}^{\ast}+\left\vert X _ {K}^{\prime}(x) 𝑸 _ {K}^{-1} \mkern0mu X _ {K}^{\prime}(x)\right\vert^{1 / 2}\left\vert\left(\beta _ {K}^{\ast}-\beta _ {K}\right)^{\prime} 𝑸 _ {K}\left(\beta _ {K}^{\ast}-\beta _ {K}\right)\right\vert^{1 / 2} \cr
    & =\delta _ {K}^{\ast}+\zeta _ {K}(x)\left\vert\left(\beta _ {K}^{\ast}-\beta _ {K}\right)^{\prime} 𝑸 _ {K}\left(\beta _ {K}^{\ast}-\beta _ {K}\right)\right\vert^{1 / 2} .
    \end{aligned}
$$

The coefficients satisfy the relationship

$$
    \beta _ {K}=𝔼\left[X _ {K} X _ {K}^{\prime}\right]^{-1} 𝔼\left[X _ {K} m(X)\right]=\beta _ {K}^{\ast}+𝔼\left[X _ {K} X _ {K}^{\prime}\right]^{-1} 𝔼\left[X _ {K} r _ {K}^{\ast}\right] .
$$

Thus

$$
    \left(\beta _ {K}^{\ast}-\beta _ {K}\right)^{\prime} 𝑸 _ {K}\left(\beta _ {K}^{\ast}-\beta _ {K}\right)=𝔼\left[r _ {K}^{\ast} \mkern0mu X _ {K}^{\prime}\right] 𝔼\left[X _ {K} X _ {K}^{\prime}\right]^{-1} 𝔼\left[X _ {K} r _ {K}^{\ast}\right] \leq 𝔼\left[r _ {K}^{2 \ast}\right] \leq \delta _ {K}^{\ast 2} .
$$

The first inequality is because $𝔼\left[r _ {K}^{\ast} \mkern0mu X _ {K}^{\prime}\right] 𝔼\left[X _ {K} X _ {K}^{\prime}\right]^{-1} 𝔼\left[X _ {K} r _ {K}^{\ast}\right]$ is a projection. The second inequality follows from the definition (20.10). We deduce that

$$
    \left\vert r _ {K}(x)\right\vert \leq\left(1+\zeta _ {K}(x)\right) \delta _ {K}^{\ast} \leq 2 \zeta _ {K}(x) \delta _ {K}^{\ast} . \qquad (20.57)
$$

Equations (20.56), (20.57), and $n \delta _ {K}^{\ast 2}=o(1)$ together imply that

$$
    \frac{n}{V _ {K}(x)} r _ {K}^{2}(x) \leq \frac{4}{\underline{\sigma}^{2}} n \delta _ {K}^{\ast 2}=o(1)
$$

which is (20.55), as required.

**Note (printed slip).** In the Cauchy-Schwarz step of the proof bounding $\vert r _ K(x)\vert$, the quadratic form prints $\vert X _ K^{\prime}(x) 𝑸 _ K^{-1} X _ K^{\prime}(x)\vert^{1/2}$ with a transpose prime on the second factor; read $\vert X _ K(x)^{\prime} 𝑸 _ K^{-1} X _ K(x)\vert^{1/2} = \zeta _ K(x)$.

**Note (addendum).** Mathematical completion: Retains the hypotheses of `Theorem 20.9` (including $1 \in \mathop{\mathrm{span}}\nolimits(X _ {K})$, or $\liminf _ {K\to\infty}\zeta _ {K}(x) \gt 0$) and adds $n\delta _ {K}^{\ast2} \to 0$. In the proof's step (20.57), $\vert r _ {K}(x)\vert \le (1 + \zeta _ {K}(x))\delta _ {K}^{\ast} \le 2\zeta _ {K}(x)\delta _ {K}^{\ast}$ relies on $\zeta _ {K}(x) \ge 1$, which holds identically for every $x$ whenever $1 \in \mathop{\mathrm{span}}\nolimits(X _ {K})$ (`Definition (20.9 normalized regressor length)`; if $1 \notin \mathop{\mathrm{span}}\nolimits(X _ {K})$ and $\zeta _ {K}(x) \to 0$, $\sqrt{n}\vert r _ {K}(x)\vert/V _ {K}^{1/2}(x)$ can diverge under $n\delta _ {K}^{\ast2} \to 0$ alone). Notice how sharp the localized Cauchy-Schwarz step $\vert X _ {K}(x)^{\prime}(\beta _ {K}^{\ast} - \beta _ {K})\vert \le \zeta _ {K}(x)\delta _ {K}^{\ast}$ in (20.57) is for pointwise evaluation: it yields $\frac{\sqrt{n}\vert r _ {K}(x)\vert}{V _ {K}^{1/2}(x)} \le \frac{2}{\underline{\sigma}}\sqrt{n}\delta _ {K}^{\ast} \to 0$ under $n\delta _ {K}^{\ast2} \to 0$ without the extra $\zeta _ {K}$ factor appearing in generic-functional bounds $\sup _ {x}\vert r _ {K}(x)\vert = O(\zeta _ {K}\delta _ {K}^{\ast})$ (Newey (1997, Theorem 2)), while for quasi-uniform B-splines whose $L^{2}(P _ {X})$ projection is uniformly bounded in $L^{\infty}$ (Huang (2003, Theorem 2.2)), $\vert r _ {K}(x)\vert = O(\delta _ {K}^{\ast})$ and $\zeta _ {K}(x) \asymp K^{1/2}$ further relax undersmoothing from $nK^{-2\alpha} \to 0$ to $\frac{n}{K}K^{-2\alpha} \to 0$, i.e., $K \gg n^{1/(2\alpha + 1)}$ strictly above the ISE-optimal order (Li and Racine (2007, Assumption 15.5)).

**Note.** Under uniformly continuous $m^{\prime\prime}(x)$, the undersmoothing condition $n \delta _ K^{\ast2} \rightarrow 0$ holds when $K \sim n^{1/4}$ for polynomials and quadratic splines, and when $K$ diverges faster than $n^{1/4}$ for linear splines (printed as $K^{1/4}$ in the manuscript commentary following Theorem 20.10). Section 20.15 Undersmoothing. Source passage: Ch_20/Ch_20.md, lines 583-587; proof lines 1332-1393; manuscript p. 724.

**Note (references).** (1) Huang, Jianhua Z. (2003): “Local asymptotics for polynomial spline regression,” *The Annals of Statistics*, 31, 1600-1635. · [DOI 10.1214/aos/1065705120](https://doi.org/10.1214/aos/1065705120) (2) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics) (3) Newey, Whitney K. (1997): “Convergence rates and asymptotic normality for series estimators,” *Journal of Econometrics*, 79, 147-168. · [DOI 10.1016/s0304-4076(97)00011-0](https://doi.org/10.1016/s0304-4076%2897%2900011-0)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch20/SeriesFunctionalNormality.lean#L369-L379). Also: [`theorem_20_10_of_constant_in_span`](../../../lean/Hansen_METRICS/Ch20/SeriesSplineAndFunctionalForms.lean#L196-L218)

---

### Definition (20.15 undersmoothed series estimator)

**Depends on:** Definition (20.1 series least squares estimator), Definition (20.8 best uniform approximation error)

**Statement.**
Because $n \delta _ {K}^{\ast 2} \rightarrow 0$ means that $K$ is larger than optimal we say that $\widehat{m} _ {K}(x)$ is **undersmoothed** relative to the optimal series estimator.

**Note (addendum).** Mathematical completion: Existence of a sequence $K = K _ {n} \to \infty$ simultaneously satisfying `Assumption 20.1` ($\frac{\zeta _ {K}^{2}\log K}{n} \to 0$) and `Theorem 20.10`'s undersmoothing condition $n\delta _ {K}^{\ast2} \to 0$ imposes a minimum smoothness requirement on $m$: when $\delta _ {K}^{\ast} = O(K^{-\alpha})$ (`Theorem 20.1`), $nK^{-2\alpha} \to 0$ requires $K \gg n^{1/(2\alpha)}$, whereas $\frac{\zeta _ {K}^{2}\log K}{n} \to 0$ (`Theorem 20.3`) requires $K \ll (n/\log n)^{1/2}$ for polynomials (compatible if and only if ${\alpha \gt 1}$) and $K \ll n/\log n$ for quasi-uniform splines (compatible if and only if $\alpha \gt 1/2$, or ${\alpha \gt 0}$ under B-spline $L^{\infty}$-projection stability where undersmoothing requires only $K \gg n^{1/(2\alpha + 1)}$). At the MSE-optimal balance $K \asymp n^{1/(2\alpha + 1)}$ where $\frac{n}{K}K^{-2\alpha} \asymp 1$, the standardized bias $\sqrt{n}(m _ {K}(x) - m(x))/V _ {K}^{1/2}(x)$ converges to a non-zero finite constant rather than ${0}$, shifting the asymptotic normal distribution off-center unless one undersmooths or applies bias correction.

**Note.** Defines $\widehat{m} _ K(x)$ to be undersmoothed relative to the ISE-optimal series estimator when $K$ grows faster than optimal so that $n \delta _ K^{\ast2} \rightarrow 0$. Section 20.15 Undersmoothing. Source passage: Ch_20/Ch_20.md, lines 593-593; manuscript p. 724.

---

[Previous part](part_03.md) · [Next part](part_05.md)
