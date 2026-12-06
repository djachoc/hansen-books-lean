[Econometrics: records](../README.md) / [`ch18`](README.md)

### Definition (18.6 difference-in-difference models with heterogeneous linear trends)

**Depends on:** Definition (18.2 difference-in-difference model with controls)

**Statement.**
One way to think about this is in terms of overidentification. For simplicity suppose there are no controls and the panel is balanced. Then there are $N T$ observations. The two-way model with a policy effect has $N+T$ coefficients. Unless $N=T=2$ this model is overidentified. In addition to considering heterogeneous treatment effects it is reasonable to consider heterogeneous trends.

One generalization is to include interactions of a linear trend with a control variable. This model is

$$
    Y _ {i t}=\theta D _ {i t}+X _ {i t}^{\prime} \beta+Z _ {i}^{\prime} \delta t+u _ {i}+v _ {t}+\varepsilon _ {i t} .
$$

It specifies that the trend in $Y _ {i t}$ differs across units depending on the controls $Z _ {i}$.

A broader generalization is to include unit-specific linear time trends. This model is

$$
    Y _ {i t}=\theta D _ {i t}+X _ {i t}^{\prime} \beta+u _ {i}+v _ {t}+t w _ {i}+\varepsilon _ {i t} . \qquad (18.6)
$$

In this model $w _ {i}$ is a time trend fixed effect which varies across units. If there are no controls this model has ${2} N+T$ coefficients and is identified as long as $T \geq 4$.

**Referenced equations:**

$$
    Y _ {i t}=\theta D _ {i t}+X _ {i t}^{\prime} \beta+u _ {i}+v _ {t}+\varepsilon _ {i t} \qquad (18.5)
$$

**Note (addendum).** Without controls, the model $Y _ {i t} = \theta D _ {i t} + u _ i + v _ t + t w _ i + \varepsilon _ {i t}$ has two exact collinearities among the unit intercepts $u _ i$, unit slopes $t w _ i$, and unrestricted time effects $v _ t$ (replacing $u _ i$ by $u _ i + c _ 0$, $w _ i$ by $w _ i + c _ 1$, and $v _ t$ by $v _ t - c _ 0 - c _ 1 t$ leaves $u _ i + v _ t + t w _ i$ unchanged), so it has ${2} N + T - 1$ free parameters rather than ${2} N + T$ as printed. Consequently, $\theta$ is already identified when $T = 3$ (for $N \geq 2$ with variation in the second difference of $D _ {i t}$) rather than requiring $T \geq 4$.

**Note (addendum).** Mathematical completion: Let $𝑴 _ {\mathrm{trend}}$ denote the orthogonal projector annihilating $\mathop{\mathrm{span}}\nolimits\lbrace d _ {i}, d _ {i}t, S _ {t} : 1 \le i \le N, 1 \le t \le T\rbrace$, which in a balanced $N \times T$ panel ($N \ge 2, T \ge 3$) has rank $(N - 1)(T - 2)$. Sample identification of $(\theta, \beta)$ in (18.6) holds if and only if $𝑴 _ {\mathrm{trend}}[𝑫, 𝑿]$ has full column rank; in particular, for $T = 3$ with common treatment at $t = 3$ for group $G _ {i} \in \lbrace0, 1\rbrace$ ($N _ {1} \ge 1$ controls, $N _ {2} \ge 1$ treated) and no controls, the second difference $\Delta^{2}Y _ {i3} := Y _ {i3} - 2Y _ {i2} + Y _ {i1}$ annihilates $u _ {i} + t w _ {i}$ and yields the exact closed form $\widehat{\theta} = N _ {2}^{-1}\sum _ {G _ {i}=1}\Delta^{2}Y _ {i3} - N _ {1}^{-1}\sum _ {G _ {i}=0}\Delta^{2}Y _ {i3} = [(\bar{Y} _ {13} - \bar{Y} _ {12}) - (\bar{Y} _ {03} - \bar{Y} _ {02})] - [(\bar{Y} _ {12} - \bar{Y} _ {11}) - (\bar{Y} _ {02} - \bar{Y} _ {01})]$, which subtracts the pre-treatment ($t = 1, 2$) DiD from the post-treatment ($t = 2, 3$) DiD (Wooldridge (2025, Eqs. 8.2–8.3)). Causally, if treatment effects evolve dynamically across post-treatment periods, estimating a single static dummy $\theta D _ {it}$ alongside unit-specific linear trends $t w _ {i}$ absorbs post-treatment effect growth into the fitted slopes $\widehat{w} _ {i}$ and biases $\widehat{\theta}$ (Wolfers (2006)); separately identifying cohort-specific linear trends and dynamic ATTs requires at least two pre-treatment periods per cohort and cohort-by-period treatment dummies (Wooldridge (2025, Eq. 8.1 and Section 8)).

**Note.** Section 18.6 Trend Specification. Source passage: Ch_18/Ch_18.md, lines 217-233; manuscript p. 662.

**Note (references).** (1) Wolfers, Justin (2006): “Did unilateral divorce laws raise divorce rates? A reconciliation and new results,” *American Economic Review*, 96, 1802-1820. · [DOI 10.1257/aer.96.5.1802](https://doi.org/10.1257/aer.96.5.1802) (2) Wooldridge, J. M. (2025). "Two-way fixed effects, the two-way Mundlak regression, and difference-in-differences estimators." Empirical Economics, 69, 2545–2587. · [DOI 10.1007/s00181-025-02807-z](https://doi.org/10.1007/s00181-025-02807-z)
