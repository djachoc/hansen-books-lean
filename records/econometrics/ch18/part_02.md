[Econometrics: records](../README.md) / [`ch18`](../ch18.md) / part 2 of 2

### Definition (18.4 heterogeneous treatment effect and homogeneous control restriction)

**Depends on:** Definition (18.2 basic difference-in-difference model)

**Statement.**
The basic difference-in-difference model has two aggregate units (e.g. states) and two time periods. Additional information can be obtained if there are multiple units or multiple time periods. In this section we focus on the case of multiple units. There can be multiple treatment units, multiple control units, or both. In this section we suppose that the number of periods is $T=2$. Let $N _ {1} \geq 1$ be the number of untreated (control) units, and $N _ {2} \geq 1$ be the number of treated units, with $N=N _ {1}+N _ {2}$.

The basic regression model

$$
    Y _ {i t}=\theta D _ {i t}+u _ {i}+v _ {t}+\varepsilon _ {i t}
$$

imposes two strong restrictions. First, that all units are equally affected by time as $v _ {t}$ is common across $i$. Second, that the treatment effect $\theta$ is common across all treated units.

In contrast, when the treatment effect $\theta$ varies we call this a **heterogeneous treatment effect**. It is not a violation of the treatment effect framework but it can be considerably more complicated to analyze. (A model which incorrectly imposes a homogeneous treatment effect is misspecified and produces inconsistent estimates.)

In contrast, if the control effect were heterogeneous then the difference-in-difference estimation strategy is misspecified. The method relies on the ability to identify a credible control sample. Therefore if a test for equal control effects rejects the hypothesis of homogeneous control effects this should be taken as evidence against interpretation of the difference-in-difference parameter as a treatment effect.

**Note (addendum).** Mathematical completion: The parenthetical remark that imposing a homogeneous $\theta$ "produces inconsistent estimates" requires distinguishing $\mathrm{ATT}$ from $\mathrm{ATE}$ and $T = 2$ common timing from general panels. In the balanced $T = 2$ common-timing design of Section 18.4 ($D _ {i1} = 0$, $D _ {i2} = G _ {i} \in \lbrace0, 1\rbrace$, $N _ {1} \ge 1$ control units, $N _ {2} \ge 1$ treated units, no controls) with heterogeneous treatment effects $\theta _ {i} := Y _ {i2}(1) - Y _ {i2}(0)$ and homogeneous expected control trend $𝔼[Y _ {i2}(0) - Y _ {i1}(0) \mid 𝑮] = \delta _ {0}$, two-way fixed effects OLS on (18.3) equals $\widehat{\theta} _ {\mathrm{TWFE}} = N _ {2}^{-1}\sum _ {G _ {i}=1}(Y _ {i2} - Y _ {i1}) - N _ {1}^{-1}\sum _ {G _ {i}=0}(Y _ {i2} - Y _ {i1})$, which *is* conditionally unbiased ($𝔼[\widehat{\theta} _ {\mathrm{TWFE}} \mid 𝑮] = N _ {2}^{-1}\sum _ {G _ {i}=1}𝔼[\theta _ {i} \mid 𝑮]$) and consistent (as $N _ {1}, N _ {2} \to \infty$ under i.i.d. sampling) for $\mathrm{ATT} _ {2} = 𝔼[\theta _ {i} \mid G _ {i} = 1]$ (with micro-data across $N _ {2}$ treated regions of sizes $m _ {r}$, it estimates the restaurant-weighted convex average $\sum _ {r=1}^{N _ {2}}(m _ {r}/\sum _ {s=1}^{N _ {2}} m _ {s})\mathrm{ATT} _ {2,r}$). Inconsistency arises relative to the overall $\mathrm{ATE} _ {2} = 𝔼[\theta _ {i}]$ when $𝔼[\theta _ {i} \mid G _ {i} = 1] \ne 𝔼[\theta _ {i} \mid G _ {i} = 0]$, or relative to any convexly weighted treatment effect under staggered adoption ($T \ge 3$; Wooldridge (2025, Eq. 5.8)) or uninteracted covariates / multi-unit group treatment shares (Arkhangelsky and Imbens (2024, Sections 2.1–2.2)). Conversely, if untreated trend means $𝔼[Y _ {i2}(0) - Y _ {i1}(0) \mid R _ {i} = r] = \delta _ {r}$ vary across sub-groups, parallel trends fails whenever treated and control units weight $\delta _ {r}$ differently, biasing $\widehat{\theta} _ {\mathrm{TWFE}}$ by $𝔼[\Delta Y _ {i}(0) \mid G _ {i} = 1] - 𝔼[\Delta Y _ {i}(0) \mid G _ {i} = 0]$.

**Note.** Section 18.4 Multiple Units. Source passage: Ch_18/Ch_18.md, lines 141-149, 157-157, 161-161; manuscript p. 658-659.

**Note (references).** (1) Arkhangelsky, D. and Imbens, G. W. (2024). "Fixed effects and the generalized Mundlak estimator." The Review of Economic Studies, 91(5), 2545–2571. · [DOI 10.1093/restud/rdad089](https://doi.org/10.1093/restud/rdad089) (2) Wooldridge, J. M. (2025). "Two-way fixed effects, the two-way Mundlak regression, and difference-in-differences estimators." Empirical Economics, 69, 2545–2587. · [DOI 10.1007/s00181-025-02807-z](https://doi.org/10.1007/s00181-025-02807-z)

---

### Procedure (18.4 regression exclusion tests for homogeneous treatment and control effects)

**Depends on:** Definition (18.4 heterogeneous treatment effect and homogeneous control restriction), Example (18.4 Card-Krueger regional employment breakdown)

**Statement.**
We can test the assumption of equal treatment effect $\theta$ by a regression exclusion test. This can be done by adding interaction dummies to the regression and testing for the exclusion of the interactions. As there are three treated regions in New Jersey we include two of the three New Jersey region dummies interacted with the time index. In general we would include $N _ {2}-1$ such interactions. These coefficients measure the treatment effect difference across regions. Testing that these two coefficients are zero we obtain a p-value of 0.60 which is far from significant. Thus we accept the hypothesis that the treatment effect $\theta$ is common across the New Jersey regions.

A more serious problem arises if the control effect is heterogeneous. The control effect is the change in the control group. Table 18.2 breaks down the estimated control effect across the two Pennsylvania regions. While both estimates are negative they are somewhat different from one another. If the effects are distinct there is not a homogeneous control effect. We can test the assumption of equal control effects by a regression exclusion test. As there are two Pennsylvania regions we include the interaction of one of the Pennsylvania regions with the time index. (In general we would include $N _ {1}-1$ interactions.) This coefficient measures the difference in the control effect across the regions. We test that this coefficient is zero obtaining a t-statistic of 1.2 and a p-value of 0.23. It is not statistically significant, meaning that we cannot reject the hypothesis that the control effect is homogeneous.

**Note (addendum).** Mathematical completion: For $T = 2$ ($\mathit{Time} _ {t} = \mathbb{1}\lbrace t = 2\rbrace$, $D _ {it} = \mathit{State} _ {i}\mathit{Time} _ {t}$), partition the control units ($\mathit{State} _ {i} = 0$) into $N _ {1} \ge 2$ regions with indicators $R _ {i,1}, \dots, R _ {i,N _ {1}}$ and the treated units ($\mathit{State} _ {i} = 1$) into $N _ {2} \ge 2$ regions with indicators $R _ {i,N _ {1}+1}, \dots, R _ {i,N _ {1}+N _ {2}}$, requiring $m _ {r} \ge 1$ balanced-panel units in every region $r$ for full column rank. Augmenting $Y _ {it} = \theta D _ {it} + v _ {2}\mathit{Time} _ {t} + u _ {i} + \varepsilon _ {it}$ with $\sum _ {r=N _ {1}+2}^{N _ {1}+N _ {2}}\gamma _ {r}(R _ {ir}\mathit{Time} _ {t})$ yields $\widehat{\gamma} _ {r} = \overline{\Delta Y} _ {r} - \overline{\Delta Y} _ {N _ {1}+1}$ to test $H _ {0} : \gamma _ {N _ {1}+2} = \dots = \gamma _ {N _ {1}+N _ {2}} = 0$, while augmenting with $\sum _ {r=2}^{N _ {1}}\psi _ {r}(R _ {ir}\mathit{Time} _ {t})$ yields $\widehat{\psi} _ {r} = \overline{\Delta Y} _ {r} - \overline{\Delta Y} _ {1}$ to test $H _ {0} : \psi _ {2} = \dots = \psi _ {N _ {1}} = 0$. Valid asymptotic $\chi^{2}$ / normal p-values for these exclusion tests (`0.60` and `0.23`) require clustering at the micro-unit level ($G = 410$ restaurants, with $m _ {r} \to \infty$ in each region and mutually independent errors across restaurants; Hansen and Lee (2019, Theorem 9)): if regional shocks correlate restaurants within regions (`Result (4.21 Moulton variance formula)`), restaurant-clustered Wald tests over-reject, whereas clustering at the region level ($G = N _ {1} + N _ {2} = 5$) leaves each interaction $R _ {ir}\mathit{Time} _ {t}$ active in only one cluster and induces the single-treated-cluster variance degeneracy of `Result (18.9 cluster-robust variance degeneracy with a single treated unit)`.

**Note.** Applies to two-period difference-in-difference regressions with N_2 >= 2 treated units or N_1 >= 2 control units; does not specify the variance-covariance estimator used for the exclusion test. Exercise 18.4 asks why N_2 - 1 and N_1 - 1 rather than N_2 and N_1 interactions are included. Section 18.4 Multiple Units. Source passage: Ch_18/Ch_18.md, lines 155-155, 159-159; manuscript p. 659.

**Note (references).** (1) Hansen, Bruce E. and Seojeong Lee (2019): “Asymptotic Theory for Clustered Samples,” *Journal of Econometrics*, 210, 268-290. · [DOI 10.1016/j.jeconom.2019.02.001](https://doi.org/10.1016/j.jeconom.2019.02.001)

---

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

---

### Procedure (18.6 estimation of difference-in-difference model with unit-specific linear trends)

**Depends on:** Definition (18.6 difference-in-difference models with heterogeneous linear trends)

**Statement.**
Estimation of model (18.6) can be done one of three ways. If $N$ is small (for example, applications with state-level data) the regression can be estimated using the explicit dummy variable approach. Let $d _ {i}$ and $S _ {t}$ be dummy variables indicating the $i^{t h}$ unit and $t^{t h}$ time period. Set $d _ {i t}=d _ {i} t$, the interaction of the individual dummy with the time trend. The equation is estimated by regression of $Y _ {i t}$ on $D _ {i t}, X _ {i t}$, $d _ {i}, S _ {t}$, and $d _ {i t}$. Equivalently, one can apply one-way fixed effects with regressors $D _ {i t}, X _ {i t}, S _ {t}$, and $d _ {i t}$.

When $N$ is large a computationally more efficient approach is to use residual regression. For each unit $i$, estimate a time trend model for each variable $Y _ {i t}, D _ {i t}, X _ {i t}$ and $S _ {t}$. That is, for each $i$ estimate

$$
    Y _ {i t}=\widehat{\alpha} _ {0}+\widehat{\alpha} _ {1} t+\dot{Y} _ {i t} .
$$

This is a generalized within transformation. The residuals $\dot{Y} _ {i t}$ are used in place of the original observations. Regress $\dot{Y} _ {i t}$ on $\dot{D} _ {i t}, \dot{X} _ {i t}$, and $\dot{S} _ {t}$ to obtain the estimates of (18.6).

The relevance of the trend fixed effects $v _ {t}$ can be assessed by a significance test. Specifically, the hypothesis that the coefficients on the period dummies are zero can be tested using a standard exclusion test. Similarly, trend interaction terms can be tested for significance using standard exclusion tests. If the tests are statistically significant this indicates that their inclusion is relevant for correct specification. Unfortunately, the unit-specific linear time trends cannot be tested for significance when the covariance matrix is clustered at the unit level. This is similar to the problem of testing the significance of a dummy variable with a single observation. The unit-specific time trends can only be tested for significance if the covariance matrix is clustered at a finer level. Otherwise the covariance matrix estimate is singular and biased downwards. Naïve tests will over-state significance.

Our discussion for simplicity has focused on the case of balanced panels. The methods equally apply to unbalanced panels, using standard panel data estimation.

**Referenced equations:**

$$
    Y _ {i t}=\theta D _ {i t}+X _ {i t}^{\prime} \beta+u _ {i}+v _ {t}+t w _ {i}+\varepsilon _ {i t} . \qquad (18.6)
$$

**Note (addendum).** Mathematical completion: (1) *Collinearity normalizations and unbalanced panels*: Because $\sum _ {i=1}^{N} d _ {i} = \sum _ {t=1}^{T} S _ {t} = 1$ and $\sum _ {i=1}^{N} d _ {i}t = \sum _ {t=1}^{T} tS _ {t} = t$, *two* period dummies (e.g., $S _ {1}, S _ {2}$) must be omitted in the explicit dummy regression, one-way fixed effects regression, and residualized regression (since $\sum _ {t=1}^{T}\dot{S} _ {it} = \sum _ {t=1}^{T} t\dot{S} _ {it} = 0$ identically). In an unbalanced panel where unit $i$ is observed on $T _ {i}$ distinct periods $𝒯 _ {i}$, unit-by-unit OLS detrending $Y _ {it} = \widehat{\alpha} _ {0i} + \widehat{\alpha} _ {1i}t + \dot{Y} _ {it}$ requires $T _ {i} \ge 2$ for $\sum _ {t \in 𝒯 _ {i}}(1, t)^{\prime}(1, t)$ to be invertible, and units with $T _ {i} \le 2$ yield $\dot{Y} _ {it} = \dot{D} _ {it} = \dot{X} _ {it} = \dot{S} _ {it} = 0$ identically, so identification requires at least two units with $T _ {i} \ge 3$ and full-rank residualized regressors $(\dot{D} _ {it}, \dot{X} _ {it}, \dot{S} _ {(-1,-2),it})$. Partitioning the full design into $𝑾 _ {1} = [𝑫 _ {\mathrm{unit}}, 𝑫 _ {\mathrm{trend}}]$ and $𝑾 _ {2} = [𝑫, 𝑿, 𝑺 _ {(-1,-2)}]$, block-diagonality of $𝑾 _ {1}^{\prime}𝑾 _ {1}$ across units implies that `Theorem 3.5` (Frisch–Waugh–Lovell) delivers identical $(\widehat{\theta}, \widehat{\beta})$ and residuals $\widehat{\varepsilon} _ {it}$ across all three methods (with residual degrees of freedom $n - 2N _ {2}^{\ast} - (T - 2) - \dim(\theta, \beta)$ when $N _ {2}^{\ast}$ units satisfy $T _ {i} \ge 2$). (2) *Proof of unit-clustered singularity for testing homogeneous trends* $H _ {0} : w _ {1} = \dots = w _ {N}$: Normalizing $w _ {N} = 0$ so $d _ {1t}, \dots, d _ {N-1,t}$ estimate $\widetilde{w} _ {g} = w _ {g} - w _ {N}$, each regressor $d _ {g}$ ($1 \le g \le N$) and $d _ {g t}$ ($1 \le g \le N - 1$) is nonzero solely on cluster $g$. By the OLS normal equations $𝟏 _ {T _ {g}}^{\prime}\widehat{\boldsymbol{\varepsilon}} _ {g} = 0$ and $𝒕 _ {g}^{\prime}\widehat{\boldsymbol{\varepsilon}} _ {g} = 0$, the $(d _ {1}, \dots, d _ {N}, d _ {1t}, \dots, d _ {N-1,t})$ entries of every unit-cluster score $\widehat{𝒔} _ {c} = 𝒁 _ {c}^{\prime}\widehat{\boldsymbol{\varepsilon}} _ {c}$ ($1 \le c \le N$) vanish *identically*. Hence $\widehat{\boldsymbol{\Omega}} _ {\mathrm{cl}} = \sum _ {c=1}^{N}\widehat{𝒔} _ {c}\widehat{𝒔} _ {c}^{\prime}$ has rank at most $1 + \dim X + T - 2$, forcing $\mathop{\mathrm{rank}}\nolimits(\widehat{𝑽} _ {\mathrm{cl}}(\widehat{\widetilde{w}})) \le \min(N - 1,\thinspace \dim X + T - 1)$ (strictly singular whenever $N \gt \dim X + T$) and omitting each unit's direct trend variance $(\sum _ {t}(t - \bar{t} _ {g})^{2})^{-2}\mathop{\mathrm{var}}\nolimits(𝒕 _ {g}^{\prime}\boldsymbol{\varepsilon} _ {g})$.

**Note.** Covers estimation and trend-exclusion testing for (18.6) in balanced and unbalanced panels; see Example (Section 18.7 Do Blue Laws Affect Liquor Sales) for an empirical comparison of (18.5) and (18.6) on state liquor-sales data. Section 18.6 Trend Specification. Source passage: Ch_18/Ch_18.md, lines 235-247; manuscript p. 662.

---

### Result (18.9 cluster-robust variance degeneracy with a single treated unit)

**Depends on:** Definition (18.2 basic difference-in-difference model)

**Regime.** panel difference-in-difference regression with cluster-robust covariance estimation at the unit level and a single treated unit

**Delivers.** singularity of the standard cluster-robust covariance matrix estimator and severe downward bias of the reported treatment-effect standard error

**Statement.**
Another challenge arises when treatment $\left(D _ {i t}=1\right)$ applies to only a small number of units. The most extreme case is where there is only one treated unit. This could arise, for example, when you are interested in measuring the effect of a policy which only one state has adopted. This situation is particularly treacherous and is algebraically identical to the problem of robust covariance matrix estimation with sparse dummy variables. (See Section 4.16.) As we learned from that analysis, in the extreme case of a single treated unit the robust covariance matrix estimator is singular and highly biased towards zero. The problem is because the variance of the sub-group is estimated from a single observation.

The same analysis applies to cluster-variance estimators. If there is a single treated unit then the standard clustered covariance matrix estimator will be singular. If you calculate a standard error for the sub-group mean it will be algebraically zero despite being the most imprecisely estimated coefficient. The treatment effect will have a non-zero reported standard error but it will be incorrect and highly biased towards zero. For a more detailed analysis and recommendations for inference see Conley and Taber (2011).

**Proof.** Not proved in source. The book says: "For a more detailed analysis and recommendations for inference see Conley and Taber (2011)."

**Note (addendum).** Mathematical completion (omitted proof of cluster-robust variance degeneracy with a single treated unit): Consider a balanced $N \times T$ panel ($N \ge 2, T \ge 2$) clustered by unit $i \in \lbrace1, \dots, N\rbrace$, where unit ${1}$ is the unique treated unit ($G _ {i} = \mathbb{1}\lbrace i = 1\rbrace$) treated on a proper post-period subset $𝒯 _ {1} \subsetneq \lbrace1, \dots, T\rbrace$ ($1 \le T _ {\mathrm{post}} := \vert 𝒯 _ {1}\vert \lt T$, $T _ {\mathrm{pre}} := T - T _ {\mathrm{post}} \ge 1$, $P _ {t} := \mathbb{1}\lbrace t \in 𝒯 _ {1}\rbrace$, $D _ {i t} = G _ {i}P _ {t}$), and set $\Delta\bar{W} _ {i} := T _ {\mathrm{post}}^{-1}\sum _ {P _ {t}=1} W _ {it} - T _ {\mathrm{pre}}^{-1}\sum _ {P _ {t}=0} W _ {it}$. (1) *Singularity and algebraically zero sub-group SE*: Writing (18.1) in the orthogonal cell-indicator basis $B _ {gp}(i, t) = \mathbb{1}\lbrace G _ {i} = g, P _ {t} = p\rbrace$ with cell means $(\mu _ {00}, \mu _ {01}, \mu _ {10}, \mu _ {11})$ and OLS residuals $\widehat{e} _ {it} = Y _ {it} - \bar{Y} _ {G _ {i},P _ {t}}$, $B _ {10}$ and $B _ {11}$ vanish for $i \ge 2$ while unit ${1}$'s normal equations give $\sum _ {P _ {t}=0}\widehat{e} _ {1t} = \sum _ {P _ {t}=1}\widehat{e} _ {1t} = 0$. Thus $\widehat{𝒔} _ {1} = 𝑩 _ {1}^{\prime}\widehat{𝒆} _ {1} = (0, 0, 0, 0)^{\prime}$ and the third and fourth entries of $\widehat{𝒔} _ {i}$ vanish for every $i \ge 2$, so $\widehat{\boldsymbol{\Omega}} _ {\mathrm{cl}} = \sum _ {i=1}^{N}\widehat{𝒔} _ {i}\widehat{𝒔} _ {i}^{\prime}$ has rank ${\le 2 \lt 4}$. Hence for any scalar adjustment $d _ {n} \gt 0$, $\widehat{𝑽} _ {\mathrm{cl}} = d _ {n}(𝑩^{\prime}𝑩)^{-1}\widehat{\boldsymbol{\Omega}} _ {\mathrm{cl}}(𝑩^{\prime}𝑩)^{-1}$ is strictly singular with $\widehat{\mathop{\mathrm{var}}\nolimits} _ {\mathrm{cl}}(\widehat{\mu} _ {10}) = \widehat{\mathop{\mathrm{var}}\nolimits} _ {\mathrm{cl}}(\widehat{\mu} _ {11}) = 0$ identically, despite $\mathop{\mathrm{var}}\nolimits(\widehat{\mu} _ {11}) = \mathop{\mathrm{var}}\nolimits(\bar{\varepsilon} _ {1,\mathrm{post}}) \gt 0$. (2) *Exact downward bias of* $\widehat{\mathop{\mathrm{var}}\nolimits} _ {\mathrm{cl}}(\widehat{\theta})$ *in (18.1) and TWFE (18.3)*: In (18.3), $\widehat{\theta} = \Delta\bar{Y} _ {1} - (N - 1)^{-1}\sum _ {i=2}^{N}\Delta\bar{Y} _ {i}$ and $\ddot{D} _ {it} = (G _ {i} - N^{-1})(P _ {t} - \bar{P})$ ($\bar{P} = T _ {\mathrm{post}}/T$). By the TWFE normal equations $\sum _ {t=1}^{T}\widehat{\varepsilon} _ {it} = 0$, $\sum _ {i=1}^{N}\widehat{\varepsilon} _ {it} = 0$, and $\sum _ {P _ {t}=1}\widehat{\varepsilon} _ {1t} = 0$, the within-transformed cluster score $\sum _ {t=1}^{T}\ddot{D} _ {it}\widehat{\varepsilon} _ {it} = (G _ {i} - N^{-1})\sum _ {P _ {t}=1}\widehat{\varepsilon} _ {it}$ vanishes identically for $i = 1$ (with $\widehat{\varepsilon} _ {11} = \widehat{\varepsilon} _ {12} = 0$ when $T = 2$), while for $i \ge 2$ dividing by $\sum _ {j,t}\ddot{D} _ {jt}^{2} = \frac{N-1}{N}\frac{T _ {\mathrm{pre}}T _ {\mathrm{post}}}{T}$ gives $\frac{\sum _ {t}\ddot{D} _ {it}\widehat{\varepsilon} _ {it}}{\sum _ {j,t}\ddot{D} _ {jt}^{2}} = -\frac{1}{N-1}\bigl(\Delta\bar{\varepsilon} _ {i} - \frac{1}{N-1}\sum _ {j=2}^{N}\Delta\bar{\varepsilon} _ {j}\bigr)$. Hence in *both* (18.1) and (18.3), $\widehat{\mathop{\mathrm{var}}\nolimits} _ {\mathrm{cl}}(\widehat{\theta}) = \frac{d _ {n}}{(N - 1)^{2}}\sum _ {i=2}^{N}\bigl(\Delta\bar{\varepsilon} _ {i} - \frac{1}{N-1}\sum _ {j=2}^{N}\Delta\bar{\varepsilon} _ {j}\bigr)^{2}$. Under independent clusters with $\sigma _ {\Delta,i}^{2} := \mathop{\mathrm{var}}\nolimits(\Delta\bar{\varepsilon} _ {i}) \gt 0$, the true variance is $\mathop{\mathrm{var}}\nolimits(\widehat{\theta}) = \sigma _ {\Delta,1}^{2} + (N - 1)^{-2}\sum _ {i=2}^{N}\sigma _ {\Delta,i}^{2}$ (so for equal $\sigma _ {\Delta,i}^{2} \equiv \sigma _ {\Delta}^{2}$, $\mathop{\mathrm{var}}\nolimits(\widehat{\theta}) = \frac{N}{N-1}\sigma _ {\Delta}^{2} = O(1)$ and $\widehat{\theta}$ is inconsistent as $N \to \infty$ with fixed $T$), whereas $𝔼[\widehat{\mathop{\mathrm{var}}\nolimits} _ {\mathrm{cl}}(\widehat{\theta})] = d _ {n}\frac{N - 2}{(N - 1)^{2}}\sigma _ {\Delta}^{2} = O(N^{-1}) \to 0$ omits $\sigma _ {\Delta,1}^{2}$ completely (for $d _ {n} = \frac{N}{N-1}$, the expectation-to-truth ratio is $\frac{N-2}{(N-1)^{2}} \approx 0.020$ at $N = 50$, causing null $t$-statistics to diverge at rate $\sqrt{N}$ as shown by Conley and Taber (2011), because cluster ${1}$ carries $(N - 1)/N \to 1$ of the total score variance and violates the Lindeberg condition of `hansen_2022_probabilitystatistics :: Theorem 9.1` and the non-degeneracy condition of Hansen and Lee (2019, Theorem 9)).

**Note.** Preceding paragraphs in Section 18.9 also review the Moulton (1990) equicorrelated-group variance-inflation factor 1 + rho(N - 1) from (4.53), the Bertrand, Duflo, and Mullainathan (2004) demonstration of over-rejection without state-level clustering, rank deficiency of cluster-robust covariance estimators when the number of estimated coefficients exceeds the number of clusters, and impossibility of state-level clustering with only two states; the single-treated-unit degeneracy is noted to be algebraically identical to heteroskedasticity-robust variance estimation with a singleton dummy in Section 4.16. Section 18.9 Inference. Source passage: Ch_18/Ch_18.md, lines 324-326; manuscript p. 666.

**Note (references).** (1) Bertrand, Marianne, Esther Duflo, and Sendhil Mullainathan (2004): “How much should we trust differences-in-differences estimates?” *Quarterly Journal of Economics*, 119, 249-275. · [DOI 10.1162/003355304772839588](https://doi.org/10.1162/003355304772839588) (2) Conley, Timothy G. and Christopher R. Taber (2011): “Inference with ‘difference in differences’ with a small number of policy changes,” *Review of Economics and Statistics*, 93, 113-125. · [DOI 10.1162/rest_a_00049](https://doi.org/10.1162/rest_a_00049) (3) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (4) Hansen, Bruce E. and Seojeong Lee (2019): “Asymptotic Theory for Clustered Samples,” *Journal of Econometrics*, 210, 268-290. · [DOI 10.1016/j.jeconom.2019.02.001](https://doi.org/10.1016/j.jeconom.2019.02.001) (5) Moulton, Brent R. (1990): “An illustration of a pitfall in estimating the effects of aggregate variables on micro units,” *Review of Economics and Statistics*, 72, 334-338. · [DOI 10.2307/2109724](https://doi.org/10.2307/2109724)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch18/DifferenceInDifferences.lean#L940-L1006). Also: [`clusteredDiDBiasRatio_tendsto_zero`](../../../lean/Hansen_METRICS/Ch18/DifferenceInDifferences.lean#L1018-L1042), [`result_18_9_cluster_robust_variance_degeneracy`](../../../lean/Hansen_METRICS/Ch18/DifferenceInDifferences.lean#L904-L937)

---

[Previous part](part_01.md) · End of [`ch18`](../ch18.md)
