[Econometrics: records](../README.md) / [`ch29`](README.md)

### Theorem 29.3

**Depends on:** Definition (29.4 vector p-norms and 0-norm), Result (29.4 p-norm additivity), Result (29.4 Holder inequality), Result (29.4 Minkowski inequality), Result (29.4 1-norm bound via 2-norm and 0-norm), Definition (29.8 Lasso estimator), Definition (29.11 sparse high-dimensional projection model), Definition (29.11 Lasso regression fit), Definition (29.11 restricted eigenvalue cone), Assumption 29.1, Result (Boole's Inequality (Union Bound) B.24), Result (Jensen's Inequality B.27), Result (Gaussian Tail Inequality (Chernoff Bound) B.39)

**Regime.** High-dimensional projection model (29.11) with p > 1, standardized regressors n^{-1} X_j'X_j = 1, conditional Gaussian errors e &#124; X ~ N(0, sigma^2(X)) with sigma^2(x) <= sigma-bar^2 < infinity, lambda = C sqrt(n log p) for large C; inherited: Assumption 29.1.

**Delivers.** Finite-sample high-probability convergence rate bounds for the Lasso regression fit, 1-norm error, and 2-norm error.

**Statement.**
**Theorem 29.3** Suppose model (29.11) holds with $p\gt1$ and Assumption 29.1 holds. Assume that each regressor has been standardized so that $n^{-1} 𝑿 _ {j}^{\prime} 𝑿 _ {j}=1$ before applying the Lasso. Suppose $e \mid X \sim \mathrm{\nobreakspace N}\left(0, \sigma^{2}(X)\right)$ where $\sigma^{2}(x) \leq \bar{\sigma}^{2}\lt\infty$. For some $C$ sufficiently large set

$$
    \lambda=C \sqrt{n \log p} . \qquad (29.14)
$$

Then there is $D\lt\infty$ such that with probability arbitrarily close to 1,

$$
    \begin{gathered}
    \left(\widehat{\beta} _ {\text {Lasso }}-\beta\right)^{\prime} 𝑸 _ {n}\left(\widehat{\beta} _ {\text {Lasso }}-\beta\right) \leq D\Vert\beta\Vert _ {0} \frac{\log p}{n},  \qquad (29.15)
    \end{gathered}
$$

$$
    \begin{gathered}
    \left\Vert\widehat{\beta} _ {\text {Lasso }}-\beta\right\Vert _ {1} \leq D\Vert\beta\Vert _ {0} \sqrt{\frac{\log p}{n}}, \qquad (29.16)
    \end{gathered}
$$

and

$$
    \left\Vert\widehat{\beta} _ {\text {Lasso }}-\beta\right\Vert _ {2} \leq D\Vert\beta\Vert _ {0}^{1 / 2} \sqrt{\frac{\log p}{n}} . \qquad (29.17)
$$

**Referenced equations:**

$$
    \left\vert a^{\prime} b\right\vert \leq\Vert a\Vert _ {1}\Vert b\Vert _ {\infty} . \qquad (29.2)
$$

$$
    \Vert a+b\Vert _ {p} \leq\Vert a\Vert _ {p}+\Vert b\Vert _ {p} . \qquad (29.3)
$$

$$
    \Vert a\Vert _ {1}=\sum _ {j=1}^{k}\left\vert a _ {j}\right\vert \mathbb{1}\left\lbrace a _ {j} \neq 0\right\rbrace \leq\Vert a\Vert _ {2}\Vert a\Vert _ {0}^{1 / 2} . \qquad (29.4)
$$

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e \cr
    𝔼[X e] & =0 \qquad (29.11)
    \end{aligned}
$$

$$
    ℙ[A \cup B] \leq ℙ[A]+ℙ[B] . \qquad (\text{B.24})
$$

$$
    ℙ[X\gt t] \leq \exp \left(-\frac{t^{2}}{2}\right) . \qquad (\text{B.39})
$$

**Proof.**
Define $V _ {n j}=n^{-1} \sum _ {i=1}^{n} X _ {j i}^{2} \sigma^{2}\left(X _ {i}\right)$. The normality assumption implies that for each $j,\left(n V _ {n j}\right)^{-1 / 2} 𝑿 _ {j}^{\prime} 𝒆 \sim \mathrm{N}(0,1)$. The Gaussian Tail inequality (B.39) implies that for any $x$

$$
    ℙ\left[\left\vert\frac{1}{\sqrt{n V _ {n j}}} 𝑿 _ {j}^{\prime} 𝒆\right\vert\gt x\right] \leq 2 \exp \left(-\frac{x^{2}}{2}\right) . \qquad (29.29)
$$

By Boole's inequality (B.24), (29.29), Jensen's inequality, $V _ {n j} \leq \bar{\sigma}^{2}$, and (29.14),

$$
    \begin{aligned}
    ℙ\left[\left.\left\Vert\frac{1}{n} 𝑿^{\prime} 𝒆\right\Vert _ {\infty}\gt\frac{\lambda}{4 n} \right\rvert\thinspace 𝑿\right] & =ℙ\left[\left.\max _ {1 \leq j \leq p}\left\vert\frac{1}{n} 𝑿 _ {j}^{\prime} 𝒆\right\vert\gt\frac{\lambda}{4 n} \right\rvert\thinspace 𝑿\right] \cr
    & =ℙ\left[\left.\bigcup _ {1 \leq j \leq p}\left\vert\frac{1}{\sqrt{n V _ {n j}}} 𝑿 _ {j}^{\prime} 𝒆\right\vert\gt\frac{\lambda}{4 \sqrt{n V _ {n j}}} \right\rvert\thinspace 𝑿\right] \cr
    & \leq \sum _ {j=1}^{p} ℙ\left[\left.\left\vert\frac{1}{\sqrt{n V _ {n j}}} 𝑿 _ {j}^{\prime} 𝒆\right\vert\gt\frac{\lambda}{4 \sqrt{n V _ {n j}}} \right\rvert\thinspace 𝑿\right] \cr
    & \leq \sum _ {j=1}^{p} 2 \exp \left(-\frac{\lambda^{2}}{16 n V _ {n j}}\right) \cr
    & \leq 2 p \exp \left(-\frac{C^{2}}{16 \bar{\sigma}^{2}} \log p\right) \cr
    & =2 p^{1-C^{2} / 16 \bar{\sigma}^{2}} . \qquad (29.30)
    \end{aligned}
$$

Since $p\gt1$ this can be made arbitrarily small by selecting $C$ sufficiently large. This shows that

$$
    \left\Vert\frac{1}{n} 𝑿^{\prime} 𝒆\right\Vert _ {\infty} \leq \frac{\lambda}{4 n} \qquad (29.31)
$$

holds with arbitrarily large probability. The remainder of the proof is algebraic, based on manipulations of the estimation criterion function, conditional on the event (29.31).

Since $\widehat{\beta}$ minimizes $\mathop{\mathrm{SSE}}\nolimits _ {1}(\beta, \lambda)$ it satisfies $\mathop{\mathrm{SSE}}\nolimits _ {1}(\widehat{\beta}, \lambda) \leq \mathop{\mathrm{SSE}}\nolimits _ {1}(\beta, \lambda)$ or

$$
    (𝒀-𝑿 \widehat{\beta})^{\prime}(𝒀-𝑿 \widehat{\beta})+\lambda\Vert\widehat{\beta}\Vert _ {1} \leq 𝒆^{\prime} 𝒆+\lambda\Vert\beta\Vert _ {1} .
$$

Writing out the left side, dividing by $n$, and re-arranging and defining $R _ {n}=(\widehat{\beta}-\beta)^{\prime} 𝑸 _ {n}(\widehat{\beta}-\beta)$, this implies

$$
    \begin{aligned}
    R _ {n}+\frac{\lambda}{n}\Vert\widehat{\beta}\Vert _ {1} & \leq \frac{2}{n} 𝒆^{\prime} 𝑿(\widehat{\beta}-\beta)+\frac{\lambda}{n}\Vert\beta\Vert _ {1} \cr
    & \leq 2\left\Vert\frac{1}{n} 𝑿^{\prime} 𝒆\right\Vert _ {\infty}\Vert\widehat{\beta}-\beta\Vert _ {1}+\frac{\lambda}{n}\Vert\beta\Vert _ {1} \cr
    & \leq \frac{\lambda}{2 n}\Vert\widehat{\beta}-\beta\Vert _ {1}+\frac{\lambda}{n}\Vert\beta\Vert _ {1} .
    \end{aligned}
$$

The second inequality is Hölder's (29.2) and the third holds by (29.31).

Partition $\widehat{\beta}=\left(\widehat{\beta} _ {0}, \widehat{\beta} _ {1}\right)$ conformably with $\beta=\left(\beta _ {0}, \beta _ {1}\right)$. Using the additivity property of the 1-norm and the fact $\beta _ {0}=0$, the above expression implies

$$
    \begin{aligned}
    R _ {n}+\frac{\lambda}{2 n}\left\Vert\widehat{\beta} _ {0}-\beta _ {0}\right\Vert _ {1} & \leq \frac{\lambda}{2 n}\left\Vert\widehat{\beta} _ {1}-\beta _ {1}\right\Vert _ {1}+\frac{\lambda}{n}\left(\left\Vert\beta _ {1}\right\Vert _ {1}-\left\Vert\widehat{\beta} _ {1}\right\Vert _ {1}\right) \cr
    & \leq \frac{3 \lambda}{2 n}\left\Vert\widehat{\beta} _ {1}-\beta _ {1}\right\Vert _ {1} \qquad (29.32)
    \end{aligned}
$$

the second inequality using the fact $\Vert\beta\Vert _ {1} \leq\left\Vert\widehat{\beta} _ {1}-\beta _ {1}\right\Vert _ {1}+\left\Vert\widehat{\beta} _ {1}\right\Vert _ {1}$ which follows from (29.3).

An implication of (29.32) is $\left\Vert\widehat{\beta} _ {0}-\beta _ {0}\right\Vert _ {1} \leq 3\left\Vert\widehat{\beta} _ {1}-\beta _ {1}\right\Vert _ {1}$. Thus $\widehat{\beta}-\beta \in B$. A consequence is that we can apply Assumption 29.1 to obtain

$$
    R _ {n}=(\widehat{\beta}-\beta)^{\prime} 𝑸 _ {n}(\widehat{\beta}-\beta) \geq c^{2}\Vert\widehat{\beta}-\beta\Vert _ {2}^{2} . \qquad (29.33)
$$

This is the only (but key) point in the proof where Assumption 29.1 is used.

Together with (29.32), (29.33) implies

$$
    \begin{aligned}
    c^{2}\Vert\widehat{\beta}-\beta\Vert _ {2}^{2} & \leq \frac{3 \lambda}{2 n}\left\Vert\widehat{\beta} _ {1}-\beta _ {1}\right\Vert _ {1} \cr
    & \leq \frac{3 \lambda}{2 n}\left\Vert\widehat{\beta} _ {1}-\beta _ {1}\right\Vert _ {2}\left\Vert\widehat{\beta} _ {1}-\beta _ {1}\right\Vert _ {0}^{1 / 2} \cr
    & \leq \frac{3 \lambda}{2 n}\Vert\widehat{\beta}-\beta\Vert _ {2}\Vert\beta\Vert _ {0}^{1 / 2} .
    \end{aligned}
$$

The second inequality is (29.4). The third is $\left\Vert\widehat{\beta} _ {1}-\beta _ {1}\right\Vert _ {2} \leq\Vert\widehat{\beta}-\beta\Vert _ {2}$ and $\left\Vert\widehat{\beta} _ {1}-\beta _ {1}\right\Vert _ {0}=\left\Vert\beta _ {1}\right\Vert _ {0}=\Vert\beta\Vert _ {0}$. Rearranging and using (29.14) we obtain

$$
    \Vert\widehat{\beta}-\beta\Vert _ {2} \leq \frac{3 \lambda}{2 c^{2} n}\Vert\beta\Vert _ {0}^{1 / 2}=\frac{3 C}{2 c^{2}}\Vert\beta\Vert _ {0}^{1 / 2} \sqrt{\frac{\log p}{n}}
$$

which is (29.17) with $D=3 C / 2 c^{2}$.
(29.32), (29.4), (29.17) and (29.14) imply

$$
    \begin{aligned}
    R _ {n}+\frac{\lambda}{2 n}\left\Vert\widehat{\beta} _ {0}-\beta _ {0}\right\Vert _ {1} & \leq \frac{3 \lambda}{2 n}\left\Vert\widehat{\beta} _ {1}-\beta _ {1}\right\Vert _ {2}\left\Vert\widehat{\beta} _ {1}-\beta _ {1}\right\Vert _ {0}^{1 / 2} \cr
    & \leq \frac{3 \lambda}{2 n}\Vert\widehat{\beta}-\beta\Vert _ {2}\Vert\beta\Vert _ {0}^{1 / 2} \cr
    & \leq \frac{9 C}{4 c^{2}} \frac{\lambda}{n}\Vert\beta\Vert _ {0} \sqrt{\frac{\log p}{n}}  \qquad (29.34)\cr
    & =\frac{9 C^{2}}{4 c^{2}}\Vert\beta\Vert _ {0} \frac{\log p}{n} .
    \end{aligned}
$$

This implies (29.15) with $D=9 C^{2} / 4 c^{2}$.

Equation (29.34) also implies

$$
    \left\Vert\widehat{\beta} _ {0}-\beta _ {0}\right\Vert _ {1} \leq \frac{9 C}{2 c^{2}}\Vert\beta\Vert _ {0} \sqrt{\frac{\log p}{n}} .
$$

Using (29.4) and (29.17)

$$
    \left\Vert\widehat{\beta} _ {1}-\beta _ {1}\right\Vert _ {1} \leq\left\Vert\widehat{\beta} _ {1}-\beta _ {1}\right\Vert _ {2}\left\Vert\widehat{\beta} _ {1}-\beta _ {1}\right\Vert _ {0}^{1 / 2} \leq\Vert\widehat{\beta}-\beta\Vert _ {2}\Vert\beta\Vert _ {0}^{1 / 2} \leq \frac{3 C}{2 c^{2}}\Vert\beta\Vert _ {0} \sqrt{\frac{\log p}{n}} .
$$

Hence

$$
    \Vert\widehat{\beta}-\beta\Vert _ {1}=\left\Vert\widehat{\beta} _ {0}-\beta _ {0}\right\Vert _ {1}+\left\Vert\widehat{\beta} _ {1}-\beta _ {1}\right\Vert _ {1} \leq \frac{6 C}{c^{2}}\Vert\beta\Vert _ {0} \sqrt{\frac{\log p}{n}}
$$

which is (29.16) with $D=6 C / c^{2}$.

**Note (addendum).** Mathematical completion (audit of Gaussian tail constant in (29.30), implicit hypotheses, and sub-Gaussian / slow-rate / selection extensions): Four points make the statement and proof completely formal: (1) *Implicit hypotheses*: Conditional normality $(nV _ {nj})^{-1/2}𝑿 _ {j}^{\prime}𝒆 \mid 𝑿 \sim \mathrm{N}(0, 1)$ requires cross-sectional conditional independence of $(e _ {1}, \dots, e _ {n})$ given $𝑿$ (e.g., independent observations $(Y _ {i}, X _ {i}) _ {i=1}^{n}$, which with $e _ {i} \mid X _ {i} \sim \mathrm{N}(0, \sigma^{2}(X _ {i}))$ and $𝔼\Vert X _ {i}\Vert _ {2}^{2} \lt \infty$ also implies (29.11)); if $V _ {n j} = 0$ for some $j$ (allowed since only $\sigma^{2}(x) \le \bar{\sigma}^{2}$ is assumed), then $𝑿 _ {j}^{\prime}𝒆 = 0$ a.s. given $𝑿$, so $ℙ[\vert n^{-1}𝑿 _ {j}^{\prime}𝒆\vert \gt \lambda/(4n) \mid 𝑿] = 0$ without dividing by $\sqrt{nV _ {nj}}$ (and if $\bar{\sigma}^{2} = 0$, $𝒆 = 0$ a.s. makes (29.31) hold with probability ${1}$ for any ${\lambda \gt 0}$). (2) *Exponent arithmetic in (29.30) and support step in line 1068*: Substituting $x = \lambda/(4\sqrt{nV _ {nj}})$ into (29.29) $ℙ[\vert Z\vert \gt x] \le 2\exp(-x^{2}/2)$ gives $-\frac{x^{2}}{2} = -\frac{\lambda^{2}}{32nV _ {nj}}$ (with denominator ${32}$, rather than ${16}$ as printed in line 1007); using $V _ {nj} = n^{-1}\sum _ {i=1}^{n}X _ {ji}^{2}\sigma^{2}(X _ {i}) \le \bar{\sigma}^{2}(n^{-1}𝑿 _ {j}^{\prime}𝑿 _ {j}) = \bar{\sigma}^{2}$ and monotonicity of $v \mapsto \exp(-\lambda^{2}/(32nv))$ (note Jensen's inequality is not used) yields $ℙ[\Vert n^{-1}𝑿^{\prime}𝒆\Vert _ {\infty} \gt \lambda/(4n) \mid 𝑿] \le 2p\exp(-(C^{2}/(32\bar{\sigma}^{2}))\log p) = 2p^{1-C^{2}/(32\bar{\sigma}^{2})}$, and taking expectations via $ℙ[E] = 𝔼[ℙ[E \mid 𝑿]]$ makes this unconditionally $\le \varepsilon$ whenever $C \ge 4\bar{\sigma}\sqrt{2(1 + \log(2/\varepsilon)/\log p)}$. In line 1068, read $\Vert\widehat{\beta} _ {1} - \beta _ {1}\Vert _ {0} \le \dim(\beta _ {1}) = \Vert\beta _ {1}\Vert _ {0} = \Vert\beta\Vert _ {0}$ (an inequality, since $\widehat{\beta} _ {1,j} = \beta _ {1,j}$ can occur; if $\Vert\beta\Vert _ {0} = 0$, (29.32) directly forces $\widehat{\beta} _ {\mathrm{Lasso}} = 0 = \beta$). Intersecting (29.31) with the `Assumption 29.1` event gives (29.15)–(29.17) simultaneously with $D = \max\lbrace9C^{2}/(4c^{2}), 6C/c^{2}, 3C/(2c^{2})\rbrace$ (Bickel, Ritov, and Tsybakov (2009, Theorem 7.2); Wainwright (2019, Theorem 7.13) and Wainwright (2019, Theorem 7.20)). (3) *Sub-Gaussian errors and design-free slow rate*: Normality relaxes immediately to conditional $\bar{\sigma}$-sub-Gaussianity $𝔼[\exp(te _ {i}) \mid X _ {i}] \le \exp(t^{2}\bar{\sigma}^{2}/2)$ ($t \in ℝ$), which yields the identical Chernoff bound (29.29) and expected maximum $𝔼[\Vert n^{-1}𝑿^{\prime}𝒆\Vert _ {\infty} \mid 𝑿] \le \bar{\sigma}\sqrt{2(\log(2p))/n}$ (Boucheron, Lugosi, and Massart (2013, Theorem 2.5)); moreover, even *without* `Assumption 29.1` or sparsity, on event (29.31) the basic inequality yields the slow prediction rate $R _ {n} \le (6\lambda/n)\Vert\beta\Vert _ {1} = 6C\Vert\beta\Vert _ {1}\sqrt{(\log p)/n}$ (Wainwright (2019, Theorem 7.20) part (a)), whereas dropping `Assumption 29.1` falsifies (29.16)–(29.17) under collinearity (`Exercise 29.7`). (4) *Exact sign/support recovery*: `Assumption 29.1` suffices for $\ell _ {2}\text{/}\ell _ {1}$ estimation but *not* for exact variable selection $ℙ[\mathop{\mathrm{sgn}}\nolimits(\widehat{\beta} _ {\mathrm{Lasso}}) = \mathop{\mathrm{sgn}}\nolimits(\beta)] \to 1$, which is guaranteed by the Mutual Incoherence / Irrepresentable Condition $\max _ {j \in S^{c}}\Vert(𝑿 _ {S}^{\prime}𝑿 _ {S})^{-1}𝑿 _ {S}^{\prime}𝑿 _ {j}\Vert _ {1} \le 1 - \alpha \lt 1$ plus beta-min $\min _ {j \in S}\vert\beta _ {j}\vert \gg \sqrt{(\log p)/n}$ (Zhao and Yu (2006, Theorem 1); Wainwright (2019, Theorem 7.21)); the necessary condition (Zhao and Yu (2006)) is only the weak sign-irrepresentable condition $\vert(𝑿 _ {S}^{\prime}𝑿 _ {S})^{-1}𝑿 _ {S}^{\prime}𝑿 _ {j} \cdot \mathop{\mathrm{sgn}}\nolimits(\beta _ {S})\vert \le 1$ for $j \in S^{c}$, with no margin.

**Note.** Section 29.11 Asymptotic Theory for the Lasso. Source passage: Ch_29/Ch_29.md, lines 463-487; proof lines 994-1106; manuscript p. 936.

**Note (references).** (1) Bickel, Peter J., Ya’acov Ritov, and Alexandre B. Tsybakov (2009): “Simultaneous analysis of Lasso and Dantzig selector,” *The Annals of Statistics*, 37, 1705-1732. · [DOI 10.1214/08-aos620](https://doi.org/10.1214/08-aos620) (2) Boucheron, S., Lugosi, G. and Massart, P. (2013). "Concentration Inequalities: A Nonasymptotic Theory of Independence." Oxford University Press. · [DOI 10.1093/acprof:oso/9780199535255.001.0001](https://doi.org/10.1093/acprof:oso/9780199535255.001.0001) (3) Wainwright, M.J. (2019). "High-Dimensional Statistics: A Non-Asymptotic Viewpoint." Cambridge Series in Statistical and Probabilistic Mathematics 48. Cambridge University Press. · [DOI 10.1017/9781108627771](https://doi.org/10.1017/9781108627771) (4) Zhao, Peng and Bin Yu (2006): “On model selection consistency of Lasso,” *Journal of Machine Learning Research*, 7, 2541-2563. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch29/LassoRates.lean#L95-L211)
