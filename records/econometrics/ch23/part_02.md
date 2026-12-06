[Econometrics: records](../README.md) / [`ch23`](../ch23.md) / part 2 of 2

### Definition (23.5 estimated linearized regressor)

**Depends on:** Definition (23.3 nonlinear least squares estimator), Definition (23.4 linearized regressor and asymptotic variance matrices)

**Statement.**
The asymptotic covariance matrix $𝑽$ is estimated similarly to linear regression with the adjustment that we use an estimate of the linearized regressor $m _ {\theta i}$. This estimate is

$$
    \widehat{m} _ {\theta i}=m _ {\theta}\left(X _ {i}, \widehat{\theta}\right)=\frac{\partial}{\partial \theta} m\left(X _ {i}, \widehat{\theta}\right) .
$$

It is best if the derivative is calculated algebraically but a numerical derivative (a discrete derivative) can substitute.

**Note (addendum).** Mathematical completion: Well-posedness of $\widehat{m} _ {\theta i} = m _ {\theta}(X _ {i}, \widehat{\theta})$ requires $\widehat{\theta} \in 𝒩$ (the differentiability neighborhood of $\theta _ {0}$), an event of probability tending to ${1}$ whenever $\widehat{\theta} \xrightarrow{p} \theta _ {0} \in 𝒩$. When a forward numerical derivative $\widetilde{m} _ {\theta i, j}(\epsilon _ {n}) := \epsilon _ {n}^{-1}[m(X _ {i}, \widehat{\theta} + \epsilon _ {n}𝒆 _ {j}) - m(X _ {i}, \widehat{\theta})]$ ($j = 1, \dots, k$; `hansen_2022_probabilitystatistics :: Definition (12.2 numerical derivative)`) substitutes for $\widehat{m} _ {\theta i}$ under $m(X _ {i}, \cdot) \in C^{2}(\overline{B}(\theta _ {0}, r _ {0}))$ with $\sup _ {\theta \in \overline{B}(\theta _ {0}, r _ {0})}\Vert m _ {\theta\theta}(X _ {i}, \theta)\Vert \le M _ {2}(X _ {i}) \in L^{4}(P)$, Taylor's theorem gives $\Vert\widetilde{m} _ {\theta i}(\epsilon _ {n}) - \widehat{m} _ {\theta i}\Vert \le \frac{\sqrt{k}}{2}\vert\epsilon _ {n}\vert M _ {2}(X _ {i})$ whenever $\widehat{\theta}$ and $\widehat{\theta} + \epsilon _ {n}𝒆 _ {j}$ lie in $\overline{B}(\theta _ {0}, r _ {0})$, so any step size $\epsilon _ {n} \to 0$ in exact arithmetic (with floating-point step $\vert\epsilon _ {n}\vert \asymp u^{1/2}$ for forward differences or $u^{1/3}$ for centered differences under unit roundoff $u$) preserves consistency of $\widehat{𝑸}$ and $\widehat{\Omega}$.

**Note.** Section 23.5 Covariance Matrix Estimation. Source passage: Ch_23/Ch_23.md, lines 193-199; manuscript p. 778.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Definition (23.5 NLLS covariance matrix estimators)

**Depends on:** Definition (23.3 nonlinear least squares estimator), Definition (23.4 linearized regressor and asymptotic variance matrices), Definition (23.5 estimated linearized regressor)

**Statement.**
The covariance matrix components are estimated as

$$
    \begin{aligned}
    & \widehat{𝑸}=\frac{1}{n} \sum _ {i=1}^{n} \widehat{m} _ {\theta i} \widehat{m} _ {\theta i}^{\prime} \cr
    & \widehat{\Omega}=\frac{1}{n} \sum _ {i=1}^{n} \widehat{m} _ {\theta i} \widehat{m} _ {\theta i}^{\prime} \widehat{e} _ {i}^{2} \cr
    & \widehat{𝑽}=\widehat{𝑸}^{-1} \widehat{\Omega} \widehat{𝑸}^{-1} \qquad (23.6)
    \end{aligned}
$$

where $\widehat{e} _ {i}=Y _ {i}-m\left(X _ {i}, \widehat{\theta}\right)$ are the NLLS residuals. Standard errors are calculated conventionally as the square roots of the diagonal elements of $n^{-1} \widehat{𝑽}$.

If the error is homoskedastic the covariance matrix can be estimated using the formula

$$
    \begin{aligned}
    & \widehat{𝑽}^{0}=\widehat{𝑸}^{-1} \widehat{\sigma}^{2} \cr
    & \widehat{\sigma}^{2}=\frac{1}{n} \sum _ {i=1}^{n} \widehat{e} _ {i}^{2} .
    \end{aligned}
$$

If the observations satisfy cluster dependence then a standard cluster variance estimator can be used, again treating the linearized regressor estimate $\widehat{m} _ {\theta i}$ as the effective regressor.

**Note (addendum).** Mathematical completion: By outer-product construction, $\widehat{𝑸} \ge 0$ and $\widehat{\Omega} \ge 0$ are symmetric positive semidefinite; algebraic existence of $\widehat{𝑸}^{-1}$ in (23.6) requires $\mathop{\mathrm{rank}}\nolimits[\widehat{m} _ {\theta 1}, \dots, \widehat{m} _ {\theta n}] = k$ (hence $n \ge k$), which holds w.p.a. 1 whenever $\widehat{𝑸} \xrightarrow{p} 𝑸 \gt 0$, ensuring $\widehat{𝑽} \ge 0$ and $\widehat{𝑽}^{0} \ge 0$. Under `Assumption 23.1` and the local supremum-envelope form of `Assumption 23.2` on $\overline{B}(\theta _ {0}, r _ {0})$ with $\theta \mapsto m _ {\theta}(X, \theta)$ a.s. continuous on $\overline{B}(\theta _ {0}, r _ {0})$, we have $\Vert m _ {\theta}(X, \theta)m _ {\theta}(X, \theta)^{\prime}\Vert \le M _ {1}(X)^{2} \in L^{2} \subset L^{1}$, $(Y - m(X, \theta))^{2} \le 2Y^{2} + 2M _ {0}(X)^{2} \in L^{2} \subset L^{1}$, and $\Vert m _ {\theta}(X, \theta)m _ {\theta}(X, \theta)^{\prime}(Y - m(X, \theta))^{2}\Vert \le M _ {1}(X)^{2}(2Y^{2} + 2M _ {0}(X)^{2}) \in L^{1}$ by `Result (Cauchy-Schwarz Inequality B.32)`. Applying `Theorem 22.2` (or Newey and McFadden (1994, Lemma 4.3)) with $\widehat{\theta} \xrightarrow{p} \theta _ {0}$ gives $\widehat{𝑸} \xrightarrow{p} 𝑸$, $\widehat{\Omega} \xrightarrow{p} \Omega$, and $\widehat{\sigma}^{2} \xrightarrow{p} \sigma^{2}$, so `Theorem 6.6` yields $\widehat{𝑽} \xrightarrow{p} 𝑽$ (and $\widehat{𝑽}^{0} \xrightarrow{p} \sigma^{2}𝑸^{-1}$ under $𝔼[e^{2} \mid X] = \sigma^{2}$). Two cautions apply: (1) under *misspecification* ($m(X, \theta _ {0}) \ne 𝔼[Y \mid X]$), $\widehat{𝑸}$ in (23.6) omits $-n^{-1}\sum _ {i=1}^{n}m _ {\theta\theta}(X _ {i}, \widehat{\theta})\widehat{e} _ {i}$ and is inconsistent for $𝑸 _ {\text{mis}}$, requiring the full-Hessian sandwich estimator of `Definition (22.8 sandwich covariance matrix estimator)` (White (1982b)); (2) under cluster dependence across $G$ independent clusters ($n = \sum _ {g=1}^{G}n _ {g}$), replacing $\widehat{\Omega}$ by $\widehat{\Omega} _ {\text{cl}} = n^{-1}\sum _ {g=1}^{G}\bigl(\sum _ {j=1}^{n _ {g}}\widehat{m} _ {\theta, gj}\widehat{e} _ {gj}\bigr)\bigl(\sum _ {j=1}^{n _ {g}}\widehat{m} _ {\theta, gj}\widehat{e} _ {gj}\bigr)^{\prime} \ge 0$ is consistent as $G \to \infty$ when $(\max _ {1\le g\le G}n _ {g}^{2})/n \to 0$ (Hansen and Lee (2019)).

**Note.** Section 23.5 Covariance Matrix Estimation. Source passage: Ch_23/Ch_23.md, lines 225-246; manuscript p. 778-779.

**Note (references).** (1) Hansen, Bruce E. and Seojeong Lee (2019): “Asymptotic Theory for Clustered Samples,” *Journal of Econometrics*, 210, 268-290. · [DOI 10.1016/j.jeconom.2019.02.001](https://doi.org/10.1016/j.jeconom.2019.02.001) (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (3) White, Halbert (1982): “Maximum likelihood estimation of misspecified models,” *Econometrica*, 50, 1-25. · [DOI 10.2307/1912526](https://doi.org/10.2307/1912526)

---

### Definition (23.6 nonlinear panel models and transformations)

**Depends on:** Definition (23.1 nonlinear regression model), Definition (23.3 nonlinear least squares estimator)

**Statement.**
Consider the nonlinear regression model with an additive individual effect

$$
    \begin{aligned}
    Y _ {i t} & =m\left(X _ {i t}, \theta\right)+u _ {i}+\varepsilon _ {i t} \cr
    𝔼\left[\varepsilon _ {i t} \mid X _ {i t}\right] & =0 .
    \end{aligned}
$$

To eliminate the individual effect we can apply the within or first-differencing transformations. Applying the within transformation we obtain

$$
    \dot{Y} _ {i t}=\dot{m}\left(X _ {i t}, \theta\right)+\dot{\varepsilon} _ {i t} \qquad (23.7)
$$

where

$$
    \dot{m}\left(X _ {i t}, \theta\right)=m\left(X _ {i t}, \theta\right)-\frac{1}{T _ {i}} \sum _ {t \in S _ {i}} m\left(X _ {i t}, \theta\right)
$$

using the panel data notation. Thus $\dot{m}\left(X _ {i t}, \theta\right)$ is the within transformation applied to $m\left(X _ {i t}, \theta\right)$. It is not $m\left(\dot{X} _ {i t}, \theta\right)$. Equation (23.7) is a nonlinear panel model. The coefficient can be estimated by NLLS. The estimator is appropriate when $X _ {i t}$ is strictly exogenous, as $\dot{m}\left(X _ {i t}, \theta\right)$ is a function of $X _ {i s}$ for all time periods.

An alternative is to apply the first-difference transformation. Thus yields

$$
    \Delta Y _ {i t}=\Delta m\left(X _ {i t}, \theta\right)+\Delta \varepsilon _ {i t} \qquad (23.8)
$$

where $\Delta m\left(X _ {i t}, \theta\right)=m\left(X _ {i t}, \theta\right)-m\left(X _ {i, t-1}, \theta\right)$. Equation (23.8) can be estimated by NLLS. Again this requires that $X _ {i t}$ is strictly exogenous for consistent estimation.

If the regressors $X _ {i t}$ contains a lagged dependent variable $Y _ {i, t-1}$ then NLLS is not an appropriate estimator. GMM can be applied to (23.8) similar to linear dynamic panel regression models.

**Note (addendum).** Mathematical completion: Contemporaneous exogeneity $𝔼[\varepsilon _ {it} \mid X _ {it}] = 0$ as displayed in the first block is *not* sufficient for consistency of within-transformed NLLS on (23.7) or first-differenced NLLS on (23.8) as $N \to \infty$ with fixed $T _ {i} \ge 2$: because $\dot{m}(X _ {it}, \theta) = m(X _ {it}, \theta) - T _ {i}^{-1}\sum _ {s \in S _ {i}}m(X _ {is}, \theta)$ depends on the entire regressor trajectory $𝑿 _ {i} := \lbrace X _ {is}\rbrace _ {s \in S _ {i}}$ (and $\Delta m(X _ {it}, \theta)$ depends on $(X _ {i t}, X _ {i,t-1}){}$), population orthogonality $𝔼[\dot{\varepsilon} _ {it}\dot{m} _ {\theta}(𝑿 _ {i}, t, \theta _ {0})] = 0$ requires *strict exogeneity* $𝔼[\varepsilon _ {it} \mid 𝑿 _ {i}, u _ {i}] = 0$ (or $𝔼[\varepsilon _ {it} \mid 𝑿 _ {i}] = 0$ after eliminating $u _ {i}$; for example, if $T = 2$, $X _ {i1} = 0$, $X _ {i2} = \varepsilon _ {i1}$ with $\varepsilon _ {i1}, \varepsilon _ {i2} \stackrel{\text{i.i.d.}}{\sim} \mathrm{N}(0, 1)$, and $m(x, \theta) = e^{\theta x}$ at $\theta _ {0} = 0$, then $𝔼[\varepsilon _ {it} \mid X _ {it}] = 0$ holds for $t = 1, 2$ yet $𝔼[\Delta\varepsilon _ {i2}\Delta m _ {\theta}(X _ {i2}, 0)] = 𝔼[(\varepsilon _ {i2} - \varepsilon _ {i1})\varepsilon _ {i1}] = -1 \ne 0$, rendering both FD-NLLS and FE-NLLS inconsistent). Furthermore, both transformations annihilate any additive constant or time-invariant regressor in $m(X _ {it}, \theta)$, induce within-unit error correlation ($\mathop{\mathrm{cov}}\nolimits(\dot{\varepsilon} _ {it}, \dot{\varepsilon} _ {is} \mid 𝑿 _ {i}) = -\sigma^{2}/T _ {i}$ for $t \ne s$ and $\mathop{\mathrm{cov}}\nolimits(\Delta\varepsilon _ {it}, \Delta\varepsilon _ {i,t-1} \mid 𝑿 _ {i}) = -\sigma^{2}$ under i.i.d. $\varepsilon _ {it}$) so standard errors must be clustered at the individual level $i$, and eliminate $u _ {i}$ only because $u _ {i}$ enters *additively* outside $m(X _ {it}, \theta)$ (non-additive $m(X _ {it}, \theta, u _ {i})$ estimated with fixed effects suffers the incidental-parameters bias for fixed $T$, Neyman and Scott (1948)).

**Note.** Section 23.6 Panel Data. Source passage: Ch_23/Ch_23.md, lines 254-285; manuscript p. 779.

**Note (references).** (1) Neyman, Jerzy and Elizabeth L. Scott (1948): “Consistent estimates based on partially consistent observations,” *Econometrica*, 16, 1-32. · [DOI 10.2307/1914288](https://doi.org/10.2307/1914288)

---

### Definition (23.7 threshold regression model)

**Depends on:** Definition (23.1 nonlinear regression model), Definition (23.1 regression kink model)

**Statement.**
A threshold regression model takes the form

$$
    \begin{aligned}
    Y & =\beta _ {1}^{\prime} X _ {1}+\beta _ {2}^{\prime} X _ {2} \mathbb{1}\lbrace Q \geq \gamma\rbrace+e \cr
    𝔼[e \mid X] & =0
    \end{aligned}
$$

where $X _ {1}$ and $X _ {2}$ are $k _ {1} \times 1$ and $k _ {2} \times 1$, respectively, and $Q$ is scalar. The variable $Q$ is called the **threshold variable** and $\gamma$ is called the **threshold**.

Typically, both $X _ {1}$ and $X _ {2}$ contain an intercept, and $X _ {2}$ and $Q$ are subsets of $X _ {1}$. In the latter case $\beta _ {2}$ is the change in the slope at the threshold. The threshold variable $Q$ should be either continuously distributed or ordinal.

In a full threshold specification $X _ {1}=X _ {2}=X$. In this case all coefficients switch at the threshold. This regression can alternatively be written as

$$
    Y= \begin{cases}\theta _ {1}^{\prime} X+e, & Q\lt\gamma \cr \theta _ {2}^{\prime} X+e, & Q \geq \gamma\end{cases}
$$

where $\theta _ {1}=\beta _ {1}$ and $\theta _ {2}=\beta _ {1}+\beta _ {2}$.

A simple yet full threshold model arises when there is only a single regressor $X$. The regression can be written as

$$
    Y=\alpha _ {1}+\beta _ {1} X+\alpha _ {2} \mathbb{1}\lbrace X \geq \gamma\rbrace+\beta _ {2} X \mathbb{1}\lbrace X \geq \gamma\rbrace+e .
$$

This resembles a Regression Kink model, but is more general as it allows for a discontinuity at $X=\gamma$. The Regression Kink model imposes the restriction $\alpha+\beta \gamma=0$.

**Note (printed slip).** The final sentence prints the continuity restriction for the Regression Kink model as $\alpha+\beta \gamma=0$; in the single-regressor display $Y=\alpha _ {1}+\beta _ {1} X+\alpha _ {2} \mathbb{1}\lbrace X \geq \gamma\rbrace+\beta _ {2} X \mathbb{1}\lbrace X \geq \gamma\rbrace+e$, continuity at $X=\gamma$ imposes $\alpha _ {2}+\beta _ {2} \gamma=0$.

**Note (addendum).** Mathematical completion: Let $X$ collect $(X _ {1}, X _ {2}, Q)$ so $𝔼[e \mid X _ {1}, X _ {2}, Q] = 0$ a.s., and restrict $\gamma$ to a compact interval $\Gamma = [\underline{\gamma}, \overline{\gamma}]$. Point identification of $(\beta _ {1}, \beta _ {2}, \gamma _ {0})$ requires three conditions: (1) a non-zero regime shift $\beta _ {2,0} \ne 0$ (if $\beta _ {2,0} = 0$, $m(X, \beta _ {1}, 0, \gamma) = \beta _ {1}^{\prime}X _ {1}$ is independent of $\gamma$ and $\gamma _ {0}$ is unidentified); (2) positive local probability mass around $\gamma _ {0}$ on which $\beta _ {2,0}^{\prime}X _ {2} \ne 0$, meaning $ℙ[\min(\gamma, \gamma _ {0}) \le Q \lt \max(\gamma, \gamma _ {0}) \text{ and } \beta _ {2,0}^{\prime}X _ {2} \ne 0] \gt 0$ for every $\gamma \in \Gamma \setminus \lbrace\gamma _ {0}\rbrace$ (for continuously distributed $Q$, $f _ {Q}(\gamma _ {0}) \gt 0$ and $𝔼[(\beta _ {2,0}^{\prime}X _ {2})^{2} \mid Q = \gamma _ {0}] \gt 0$; if $Q$ is ordinal/discrete, $\gamma _ {0}$ is point identified only when $\Gamma$ is restricted to the support points of $Q$, since all $\gamma$ strictly between adjacent support points induce the identical partition); and (3) positive definiteness of the stacked regime design matrix $𝔼[Z(\gamma)Z(\gamma)^{\prime}] \gt 0$ for $Z(\gamma) := (X _ {1}^{\prime}, X _ {2}^{\prime}\mathbb{1}\lbrace Q \ge \gamma\rbrace)^{\prime}$ across $\gamma \in \Gamma$ (in the full threshold model $X _ {1} = X _ {2} = X$, both $𝔼[XX^{\prime}\mathbb{1}\lbrace Q \lt \gamma\rbrace] \gt 0$ and $𝔼[XX^{\prime}\mathbb{1}\lbrace Q \ge \gamma\rbrace] \gt 0$, requiring $\underline{\gamma} \gt \inf\mathop{\mathrm{supp}}\nolimits(Q)$ and $\overline{\gamma} \le \sup\mathop{\mathrm{supp}}\nolimits(Q)$ and motivating interior quantile trimming in finite samples). Because $\gamma \mapsto \mathbb{1}\lbrace Q \ge \gamma\rbrace$ jumps at $\gamma = Q$, `Assumption 23.1` Part 2 and `Assumption 23.2` Part 3 fail samplewise, and consistency rests on VC-class uniform laws of large numbers (Chan (1993)).

**Note.** Section 23.7 Threshold Models. Source passage: Ch_23/Ch_23.md, lines 291-318; manuscript p. 780.

**Note (references).** (1) Chan, Kung-Sik (1993): “Consistency and limiting distribution of the least squares estimator of a threshold autoregressive model,” *The Annals of Statistics*, 21, 520-533. · [DOI 10.1214/aos/1176349040](https://doi.org/10.1214/aos/1176349040)

---

### Result (23.7 asymptotic distribution of threshold F statistic)

**Depends on:** Definition (23.3 nested minimization and concentrated criterion), Definition (23.7 threshold regression model)

**Regime.** Correctly specified threshold regression; independent homoskedastic observations; continuous threshold variable $Q$; small-threshold-effect asymptotic framework of B. E. Hansen (2000) (with fixed-threshold $O _ {p}(n^{-1})$ rate from Chan 1993).

**Delivers.** Asymptotic distribution $\xi$ with CDF $(1 - \exp(-x/2))^{2}$ and closed-form critical values $c _ {1-\alpha} = -2\log(1 - \sqrt{1-\alpha})$ for the F statistic testing $ℍ _ {0}: \gamma = \gamma _ {0}$.

**Statement.**
The asymptotic theory of threshold regression is non-standard. Chan (1993) showed that under correct specification the threshold estimator $\widehat{\gamma}$ converges in probability to $\gamma$ at the fast rate $O _ {p}\left(n^{-1}\right)$ and that the other parameter estimators have conventional asymptotic distributions, justifying the standard errors as reported in Table 23.2. He also showed that the threshold estimator $\widehat{\gamma}$ has a non-standard asymptotic distribution which cannot be used for confidence interval construction.

B. E. Hansen (2000) derived the asymptotic distribution of $\widehat{\gamma}$ and associated test statistics under a "small threshold effect" asymptotic framework for a continuous threshold variable $Q$. This distribution theory permits simple construction of an asymptotic confidence interval for $\gamma$. In brief, he shows that under correct specification, independent observations, and homoskedasticity, the F statistic for testing the hypothesis $ℍ _ {0}: \gamma=\gamma _ {0}$ has the asymptotic distribution

$$
    \frac{n\left(S _ {n}^{\ast}\left(\gamma _ {0}\right)-S _ {n}^{\ast}(\widehat{\gamma})\right)}{S _ {n}^{\ast}(\widehat{\gamma})} \underset{d}{\longrightarrow} \xi
$$

where $ℙ[\xi \leq x]=(1-\exp (-x / 2))^{2}$. The $1-\alpha$ quantile of $\xi$ can be found by solving $\left(1-\exp \left(-c _ {1-\alpha} / 2\right)\right)^{2}=$ $1-\alpha$, and equals $c _ {1-\alpha}=-2 \log (1-\sqrt{1-\alpha})$. For example, $c _ {.95}=7.35$ and $c _ {.99}=10.6$.

**Proof.** Not proved in source. The book cites Chan (1993) and B. E. Hansen (2000) without reproducing their derivations.

**Note (addendum).** Mathematical completion (omitted proof of Hansen (2000, Theorems 1–2)): Assume $(Y _ {i}, X _ {1i}, X _ {2i}, Q _ {i}) _ {i=1}^{n}$ are i.i.d. from $Y _ {i} = \beta _ {1}^{\prime}X _ {1i} + \beta _ {2n}^{\prime}X _ {2i}\mathbb{1}\lbrace Q _ {i} \ge \gamma _ {0}\rbrace + e _ {i}$ with $𝔼[e _ {i} \mid X _ {1i}, X _ {2i}, Q _ {i}] = 0$, conditional homoskedasticity $𝔼[e _ {i}^{2} \mid X _ {1i}, X _ {2i}, Q _ {i}] = \sigma^{2} \gt 0$, finite fourth moments of $X _ {i}$ and $X _ {i}e _ {i}$ with $𝔼[\lVert X _ {i}\mathclose{\Vert}^{4} \mid Q _ {i}]$ and $𝔼[\lVert X _ {i}e _ {i}\mathclose{\Vert}^{4} \mid Q _ {i}]$ bounded on $\lbrace Q _ {i} \in \Gamma\rbrace$, $𝔼[Z(\gamma)Z(\gamma)^{\prime}] \gt 0$ for $Z(\gamma) := (X _ {1i}^{\prime}, X _ {2i}^{\prime}\mathbb{1}\lbrace Q _ {i} \ge \gamma\rbrace)^{\prime}$ and every $\gamma \in \Gamma$, identification of the break ($𝔼[(c^{\prime}X _ {2i}\mathbb{1}\lbrace Q _ {i} \ge \gamma _ {0}\rbrace - b^{\prime}Z(\gamma))^{2}] \gt 0$ for every $b$ and every $\gamma \in \Gamma \setminus \lbrace\gamma _ {0}\rbrace$; automatic in the full threshold design $X _ {1} = X _ {2}$ of Hansen (2000), but not in general: with $X _ {2} = 1$ and $X _ {1} = (1, \mathbb{1}\lbrace Q \ge \gamma _ {0}\rbrace - \mathbb{1}\lbrace Q \ge \gamma _ {1}\rbrace)^{\prime}$ the breaks at $\gamma _ {0}$ and $\gamma _ {1}$ fit identically), $\gamma _ {0} \in \mathop{\mathrm{int}}\nolimits(\Gamma)$, continuous density $f _ {Q}$ near $\gamma _ {0}$ with $f _ {Q}(\gamma _ {0}) \gt 0$, continuous $𝑫(\gamma) := 𝔼[X _ {2i}X _ {2i}^{\prime} \mid Q _ {i} = \gamma]$, and drifting threshold effect $\beta _ {2n} = cn^{-\alpha}$ for $\alpha \in (0, 1/2)$ and $c \ne 0$ with $\mu^{2} := f _ {Q}(\gamma _ {0})\thinspace c^{\prime}𝑫(\gamma _ {0})c \gt 0$ (whereas for fixed jump $\alpha = 0$, Chan (1993, Theorem 1) and Kosorok (2008, Section 14.5.1) show $n(\widehat{\gamma} - \gamma _ {0})$ converges to the smallest argmax of a nuisance-dependent two-sided compound Poisson process). Set $a _ {n} := n^{1-2\alpha}$ ($\to \infty$ with $n/a _ {n} = n^{2\alpha} \to \infty$) and localize $\gamma(v) := \gamma _ {0} + v/a _ {n}$ ($v \in ℝ$). By $a _ {n}$-consistency of $\widehat{\gamma}$ and $\sqrt{n}$-consistency of the linear slope estimators, concentrating out $(X _ {1i}, X _ {2i}\mathbb{1}\lbrace Q _ {i} \ge \gamma(v)\rbrace)$ contributes $o _ {p}(1)$ uniformly on compact $v$-sets, so for $v \ge 0$ (symmetrically $v \lt 0$), $n[S _ {n}^{\ast}(\gamma _ {0}) - S _ {n}^{\ast}(\gamma(v))] = -2\beta _ {2n}^{\prime}\sum _ {i=1}^{n}X _ {2i}e _ {i}\mathbb{1}\lbrace\gamma _ {0} \le Q _ {i} \lt \gamma _ {0} + v/a _ {n}\rbrace - \sum _ {i=1}^{n}(\beta _ {2n}^{\prime}X _ {2i})^{2}\mathbb{1}\lbrace\gamma _ {0} \le Q _ {i} \lt \gamma _ {0} + v/a _ {n}\rbrace + o _ {p}(1)$. By the WLLN on the second sum, $n\cdot n^{-2\alpha}\int _ {\gamma _ {0}}^{\gamma _ {0}+v/a _ {n}}c^{\prime}𝑫(q)c\thinspace f _ {Q}(q)\thinspace dq \to \vert v\vert\mu^{2}$, while by the functional CLT on the martingale/independent-increment first sum (whose variance under $𝔼[e _ {i}^{2} \mid X _ {2i}, Q _ {i}] = \sigma^{2}$ is $4n\cdot n^{-2\alpha}\sigma^{2}\int _ {\gamma _ {0}}^{\gamma _ {0}+v/a _ {n}}c^{\prime}𝑫(q)c\thinspace f _ {Q}(q)\thinspace dq \to 4\sigma^{2}\mu^{2}\vert v\vert$), dividing by $S _ {n}^{\ast}(\widehat{\gamma}) \xrightarrow{p} \sigma^{2}$ yields weak convergence on compact sets (plus tightness via $\widehat{\gamma} - \gamma _ {0} = O _ {p}(a _ {n}^{-1}){}$) to $\frac{n(S _ {n}^{\ast}(\gamma _ {0}) - S _ {n}^{\ast}(\gamma(v)))}{S _ {n}^{\ast}(\widehat{\gamma})} \Rightarrow 2\frac{\mu}{\sigma}W(v) - \frac{\mu^{2}}{\sigma^{2}}\vert v\vert$, where $W(v) = W _ {1}(v)\mathbb{1}\lbrace v \ge 0\rbrace + W _ {2}(-v)\mathbb{1}\lbrace v \lt 0\rbrace$ for independent standard Brownian motions $W _ {1}, W _ {2}$ on $[0, \infty)$. Rescaling time by $r = (\mu^{2}/\sigma^{2})v$ and invoking Brownian self-similarity $W((\sigma^{2}/\mu^{2})r) \stackrel{d}{=} (\sigma/\mu)\widetilde{W}(r)$ cancels $\mu/\sigma$, giving $\mathrm{LR} _ {n}(\gamma _ {0}) = \sup _ {\gamma \in \Gamma}\frac{n(S _ {n}^{\ast}(\gamma _ {0}) - S _ {n}^{\ast}(\gamma))}{S _ {n}^{\ast}(\widehat{\gamma})} \xrightarrow{d} \xi := \sup _ {r \in ℝ}[2\widetilde{W}(r) - \vert r\vert] = \max(M _ {1}, M _ {2})$ with $M _ {j} := \sup _ {r \ge 0}[2W _ {j}(r) - r]$ ($j = 1, 2$) i.i.d. For any $x \gt 0$, $2W _ {1}(r) - r \ge x \iff Z _ {r} := \exp(W _ {1}(r) - r/2) \ge e^{x/2}$; since $Z _ {r}$ is a continuous martingale with $Z _ {0} = 1$, $\lim _ {r \to \infty}Z _ {r} = 0$ a.s., and $0 \le Z _ {r \wedge \tau} \le e^{x/2}$ up to $\tau := \inf\lbrace r \ge 0 : Z _ {r} = e^{x/2}\rbrace$, optional stopping and DCT give $1 = 𝔼[Z _ {0}] = \lim _ {r \to \infty}𝔼[Z _ {r \wedge \tau}] = e^{x/2}ℙ[\tau \lt \infty]$, hence $ℙ[M _ {1} \le x] = 1 - e^{-x/2}$ ($x \ge 0$) and $ℙ[\xi \le x] = (1 - e^{-x/2})^{2}$. Solving $(1 - e^{-c _ {1-\alpha}/2})^{2} = 1 - \alpha$ yields $c _ {1-\alpha} = -2\log(1 - \sqrt{1 - \alpha})$ ($c _ {0.95} \approx 7.3523$, $c _ {0.99} \approx 10.5917$); under conditional heteroskedasticity, $\mathrm{LR} _ {n}(\gamma _ {0}) \xrightarrow{d} \eta^{2}\xi$ with $\eta^{2} := \frac{c^{\prime}𝔼[X _ {2i}X _ {2i}^{\prime}e _ {i}^{2} \mid Q _ {i} = \gamma _ {0}]c}{\sigma^{2}c^{\prime}𝑫(\gamma _ {0})c}$ (Hansen (2000, Theorem 2)), so homoskedasticity is essential for unscaled $\xi$.

**Note.** Section 23.7 Threshold Models. Source passage: Ch_23/Ch_23.md, lines 350-358; manuscript p. 782-783.

**Note (references).** (1) Chan, Kung-Sik (1993): “Consistency and limiting distribution of the least squares estimator of a threshold autoregressive model,” *The Annals of Statistics*, 21, 520-533. · [DOI 10.1214/aos/1176349040](https://doi.org/10.1214/aos/1176349040) (2) Hansen, Bruce E. (2000): “Sample splitting and threshold estimation,” *Econometrica*, 68, 575-603. · [DOI 10.1111/1468-0262.00124](https://doi.org/10.1111/1468-0262.00124) (3) Kosorok, M.R. (2008). "Introduction to Empirical Processes and Semiparametric Inference." Springer Series in Statistics. Springer, New York. · [DOI 10.1007/978-0-387-74978-5](https://doi.org/10.1007/978-0-387-74978-5) · ISBN 978-0-387-74977-8

**Note (machine verification):** [Lean 4 proof, with an added condition](../../../lean/Hansen_METRICS/Ch23/ThresholdFStatisticLimit.lean#L151-L276). Added: the design conditions of Hansen (2000), and a condition that identifies the threshold when the regressors with and without the threshold effect differ. Also: [`result_23_7_asymptotic_distribution_threshold_f`](../../../lean/Hansen_METRICS/Ch23/ThresholdFStatisticLimit.lean#L29-L149)

---

### Definition (23.7 asymptotic confidence interval for threshold)

**Depends on:** Definition (23.3 nested minimization and concentrated criterion), Definition (23.7 threshold regression model)

**Statement.**
Based on test inversion a valid $1-\alpha$ asymptotic confidence interval for $\gamma$ is the set of F statistics which are less than $c _ {1-\alpha}$ and equals

$$
    C _ {1-\alpha}=\left\lbrace\gamma: \frac{n\left(S _ {n}^{\ast}(\gamma)-S _ {n}^{\ast}(\widehat{\gamma})\right)}{S _ {n}^{\ast}(\widehat{\gamma})} \leq c _ {1-\alpha}\right\rbrace=\left\lbrace\gamma: S _ {n}^{\ast}(\gamma) \leq S _ {n}^{\ast}(\widehat{\gamma})\left(1+\frac{c _ {1-\alpha}}{n}\right)\right\rbrace .
$$

This is constructed numerically by grid search.

**Note (addendum).** Mathematical completion: Algebraic equality of the two representations of $C _ {1-\alpha}$ requires $S _ {n}^{\ast}(\widehat{\gamma}) \gt 0$ (which holds w.p.a. 1 whenever $\sigma^{2} = 𝔼[e^{2}] \gt 0$, since $S _ {n}^{\ast}(\widehat{\gamma}) \xrightarrow{p} \sigma^{2} \gt 0$). Because $\gamma \mapsto \mathbb{1}\lbrace Q _ {i} \ge \gamma\rbrace$ is left-continuous and constant on each half-open order-statistic interval $(Q _ {(j-1)}, Q _ {(j)}]$, $S _ {n}^{\ast}(\gamma)$ is a non-convex step function on $\Gamma$: consequently, unlike symmetric Wald intervals, the inverted likelihood-ratio sublevel set $C _ {1-\alpha} \subset \Gamma$ is a finite union of half-open intervals $(Q _ {(j-1)}, Q _ {(j)}] \cap \Gamma$ that can be strongly asymmetric around $\widehat{\gamma}$ or disconnected in finite samples, while under the hypotheses of `Result (23.7 asymptotic distribution of threshold F statistic)` continuity of $x \mapsto (1 - e^{-x/2})^{2}$ on $[0, \infty)$ ensures exact asymptotic coverage $\lim _ {n \to \infty}ℙ[\gamma _ {0} \in C _ {1-\alpha}] = ℙ[\xi \le c _ {1-\alpha}] = 1 - \alpha$.

**Note.** Constructed by inverting the F test of $ℍ _ {0}: \gamma = \gamma _ {0}$ using the quantile $c _ {1-\alpha} = -2\log(1 - \sqrt{1-\alpha})$ from Result (23.7 asymptotic distribution of threshold F statistic). Section 23.7 Threshold Models. Source passage: Ch_23/Ch_23.md, lines 380-386; manuscript p. 783.

---

### Definition (23.8 sup-F test for nonlinear components)

**Depends on:** Definition (23.1 nonlinear regression model), Definition (23.3 nonlinear least squares estimator), Definition (23.3 nested minimization and concentrated criterion)

**Statement.**
Identification can be tricky in nonlinear regression models. Suppose that

$$
    m(X, \theta)=X^{\prime} \beta+X(\gamma)^{\prime} \delta
$$

where $X(\gamma)$ is a function of $X$ and an unknown parameter $\gamma$. Examples for $X(\gamma)$ include the Box-Cox transformation and $X \mathbb{1}\lbrace X\gt\gamma\rbrace$. The latter arises in the Regression Kink and threshold regression models.

The model is linear when $\delta=0$. This is often a useful hypothesis (sub-model) to consider. For example, in the Card-Mas-Rothstein (2008) application this is the hypothesis of no tipping point which is the key issue explored in their paper.

In this section we consider tests of the hypothesis $ℍ _ {0}: \delta=0$. Under $ℍ _ {0}$ the model is $Y=X^{\prime} \beta+e$ and both $\delta$ and $\gamma$ have dropped out. This means that under $ℍ _ {0}$ the parameter $\gamma$ is not identified. This renders standard distribution theory invalid. When the truth is $\delta=0$ the NLLS estimator of $(\beta, \delta, \gamma)$ is not asymptotically normally distributed. Classical tests excessively over-reject $ℍ _ {0}$ if applied with conventional critical values.

To test the hypothesis a standard test is to reject for large values of the F statistic

$$
    \mathrm{F}=\frac{n\left(\widetilde{S} _ {n}-S _ {n}^{\ast}(\widehat{\gamma})\right)}{S _ {n}^{\ast}(\widehat{\gamma})}
$$

where $\widetilde{S} _ {n}=n^{-1} \sum _ {i=1}^{n}\left(Y _ {i}-X _ {i}^{\prime} \widehat{\beta}\right)^{2}$ and $\widehat{\beta}$ is the least squares coefficient from the regression of $Y$ on $X$. This is the difference between the error variance estimators based on estimates calculated under the null $\left(\widetilde{S} _ {n}\right)$ and alternative $\left(S _ {n}^{\ast}(\widehat{\gamma})\right)$.

The F statistic can be written as

$$
    \mathrm{F}=\max _ {\gamma} \mathrm{F} _ {n}(\gamma)=\mathrm{F} _ {n}(\widehat{\gamma})
$$

where

$$
    \mathrm{F} _ {n}(\gamma)=\frac{n\left(\widetilde{S} _ {n}-S _ {n}^{\ast}(\gamma)\right)}{S _ {n}^{\ast}(\gamma)} .
$$

The statistic $\mathrm{F} _ {n}(\gamma)$ is the classical F statistic for a test of $ℍ _ {0}: \delta=0$ when $\gamma$ is known. We can see from this representation that F is non-standard as it is the maximum over a potentially large number of statistics $\mathrm{F} _ {n}(\gamma)$.

**Note (addendum).** Mathematical completion: Restrict $\gamma$ to a compact trimmed parameter set $\Gamma$ on which the augmented design $[𝑿, 𝑿(\gamma)] \in ℝ^{n \times (k + d)}$ has full column rank $k + d$ and $S _ {n}^{\ast}(\gamma) \gt 0$ w.p.a. 1 (for threshold models on continuous $Q$, $\Gamma = [q _ {\tau}, q _ {1-\tau}]$ with $\tau \in (0, 1/2)$ is mandatory because the untrimmed supremum over $(Q _ {(1)}, Q _ {(n)})$ diverges in probability at rate $O(\log\log n)$ by Andrews (1993); for Box–Cox $\gamma = \lambda$, if $X _ {i}$ already appears linearly in $X _ {i}^{\prime}\beta$, the collinear point $\lambda = 1$ has a removable ${0}/0$ limit spanned by $X _ {i}\log X _ {i}$). Since $\widetilde{S} _ {n} \ge S _ {n}^{\ast}(\gamma) \gt 0$ and $\mathrm{F} _ {n}(\gamma) = n(\widetilde{S} _ {n}/S _ {n}^{\ast}(\gamma) - 1)$ is strictly decreasing in $S _ {n}^{\ast}(\gamma)$, $\mathrm{F} _ {n}(\gamma) \ge 0$ and $\sup _ {\gamma \in \Gamma}\mathrm{F} _ {n}(\gamma) = \mathrm{F} _ {n}(\widehat{\gamma})$. Under $ℍ _ {0}: \delta = 0$ with i.i.d. observations, $𝔼[e _ {i} \mid X _ {i}] = 0$, conditional homoskedasticity $𝔼[e _ {i}^{2} \mid X _ {i}] = \sigma^{2} \gt 0$, finite fourth moments, and empirical-process Donsker regularity of $\lbrace X(\gamma) : \gamma \in \Gamma\rbrace$, let $\widetilde{X} _ {i}(\gamma) := X _ {i}(\gamma) - 𝔼[X _ {i}(\gamma)X _ {i}^{\prime}] (𝔼[X _ {i}X _ {i}^{\prime}])^{-1}X _ {i}$ with $𝑲(\gamma _ {1}, \gamma _ {2}) := 𝔼[\widetilde{X} _ {i}(\gamma _ {1})\widetilde{X} _ {i}(\gamma _ {2})^{\prime}]$ ($𝑲(\gamma, \gamma) \gt 0$ on $\Gamma$). Then $s _ {n}(\gamma) := n^{-1/2}\sum _ {i=1}^{n}\widetilde{X} _ {i}(\gamma)e _ {i} \Rightarrow \sigma 𝑺(\gamma)$ in $\ell^{\infty}(\Gamma)^{d}$, a zero-mean Gaussian process with covariance kernel $𝑲(\gamma _ {1}, \gamma _ {2})$, and $\mathrm{F} _ {n}(\gamma) = \sigma^{-2}s _ {n}(\gamma)^{\prime}𝑲(\gamma, \gamma)^{-1}s _ {n}(\gamma) + o _ {p}(1)$ uniformly on $\Gamma$, so the Continuous Mapping Theorem yields $\mathrm{F} = \sup _ {\gamma \in \Gamma}\mathrm{F} _ {n}(\gamma) \xrightarrow{d} \sup _ {\gamma \in \Gamma}𝑺(\gamma)^{\prime}𝑲(\gamma, \gamma)^{-1}𝑺(\gamma)$ (Davies (1977, 1987); Andrews and Ploberger (1994); Hansen (1996, Theorem 1)), which strictly stochastically dominates the pointwise $\chi _ {d}^{2}$ law whenever $\Vert 𝑲(\gamma, \gamma)^{-1/2}𝑺(\gamma)\Vert$ is not almost surely constant in $\gamma$.

**Note.** Section 23.8 Testing for Nonlinear Components. Source passage: Ch_23/Ch_23.md, lines 397-407, 411-431; manuscript p. 784-785.

**Note (references).** (1) Andrews, Donald W. K. (1993): “Tests for parameter instability and structural change with unknown change point,” *Econometrica*, 61, 821-856. · [DOI 10.2307/2951764](https://doi.org/10.2307/2951764) (2) Andrews, Donald W. K. and Werner Ploberger (1994): “Optimal tests when a nuisance parameter is present only under the alternative,” *Econometrica,* 62, 1383-1414. · [DOI 10.2307/2951753](https://doi.org/10.2307/2951753) (3) Card, David, Alexandre Mas and Jesse Rothstein (2008): “Tipping and the dynamics of segregation,” *Quarterly Journal of Economics*, 123, 177-218. · [DOI 10.1162/qjec.2008.123.1.177](https://doi.org/10.1162/qjec.2008.123.1.177) (4) Card, David, Alexandre Mas, and Jesse Rothstein (2008): “Tipping and the dynamics of segregation,” *Quarterly Journal of Economics*, 123, 177-218. · [DOI 10.1162/qjec.2008.123.1.177](https://doi.org/10.1162/qjec.2008.123.1.177) (5) Davies, Robert B. (1977): “Hypothesis testing when a nuisance parameter is present only under the alternative,” *Biometrika*, 64, 247-254. · [DOI 10.2307/2335690](https://doi.org/10.2307/2335690) (6) Davies, Robert B. (1987): “Hypothesis testing when a nuisance parameter is present only under the alternative,” *Biometrika*, 74, 33-43. · [DOI 10.1093/biomet/74.1.33](https://doi.org/10.1093/biomet/74.1.33) (7) Hansen, Bruce E. (1996): “Inference when a nuisance parameter is not identified under the null hypothesis,” *Econometrica*, 64, 413-430. · [DOI 10.2307/2171789](https://doi.org/10.2307/2171789)

---

### Procedure (23.8 multiplier bootstrap test for nonlinear components)

**Depends on:** Definition (23.3 nonlinear least squares estimator), Definition (23.8 sup-F test for nonlinear components)

**Statement.**
The asymptotic theory of the test has been worked out by Andrews and Ploberger (1994) and B. E. Hansen (1996). In particular, Hansen shows the validity of the multiplier bootstrap for calculation of p-values for independent observations. The method is as follows.

1. On the observations $\left(Y _ {i}, X _ {i}\right)$ calculate the F test statistic for $ℍ _ {0}$ against $ℍ _ {1}$ (or any other standard statistic such as a Wald or likelihood ratio).
2. For $b=1, \ldots, B$ :
    (a) Generate $n$ random variables $\xi _ {i}^{\ast}$ with mean zero and variance 1 (standard choices are normal and Rademacher).
    (b) Set $Y _ {i}^{\ast}=\widehat{e} _ {i} \xi _ {i}^{\ast}$ where $\widehat{e} _ {i}$ are the NLLS residuals.
    (c) On $\left(Y _ {i}^{\ast}, X _ {i}\right)$ calculate the F statistic $\mathrm{F} _ {b}^{\ast}$ for $ℍ _ {0}$ against $ℍ _ {1}$.

3. The multiplier bootstrap p-value is $p _ {n}^{\ast}=\frac{1}{B} \sum _ {b=1}^{B} \mathbb{1}\left\lbrace\mathrm{F} _ {b}^{\ast}\gt\mathrm{F}\right\rbrace$.
4. If $p _ {n}^{\ast}\lt\alpha$ the test is significant at level $\alpha$.
5. Critical values can be calcualted as empirical quantiles of the bootstrap statistics $\mathrm{F} _ {b}^{\ast}$.

In step 2b you can alternatively set $Y _ {i}^{\ast}=\widehat{\beta}^{\prime} Z _ {i}+\widehat{e} _ {i} \xi _ {i}^{\ast}$. Tests on $\delta$ are invariant to the bootstrap value of $\delta$. What is important is that the bootstrap data satisfy the null hypothesis.

**Note (printed slip).** The paragraph following step 5 prints $Y _ {i}^{\ast}=\widehat{\beta}^{\prime} Z _ {i}+\widehat{e} _ {i} \xi _ {i}^{\ast}$ and states that 'Tests on $\delta$ are invariant to the bootstrap value of $\delta$'; in this section's notation the linear regressor is $X _ {i}$ rather than $Z _ {i}$, and tests of $ℍ _ {0}: \delta=0$ are invariant to the bootstrap value of $\beta$ (whereas the bootstrap DGP must set $\delta=0$ to satisfy $ℍ _ {0}$).

**Note (addendum).** Mathematical completion: Require the multipliers $\lbrace\xi _ {i}^{\ast}\rbrace _ {i=1}^{n}$ to be drawn i.i.d. across $i = 1, \dots, n$ (and independently across $b = 1, \dots, B$) *independently of the sample* $𝒲 _ {n} := \lbrace(Y _ {i}, X _ {i})\rbrace _ {i=1}^{n}$, with $𝔼[\xi _ {i}^{\ast} \mid 𝒲 _ {n}] = 0$, $𝔼[(\xi _ {i}^{\ast})^{2} \mid 𝒲 _ {n}] = 1$, and $𝔼[(\xi _ {i}^{\ast})^{4} \mid 𝒲 _ {n}] \lt \infty$. Under $ℍ _ {0}: \delta = 0$, even though $\widehat{\gamma}$ converges in distribution rather than in probability, $\sup _ {\gamma \in \Gamma}(\Vert\widehat{\beta}(\gamma) - \beta _ {0}\Vert + \Vert\widehat{\delta}(\gamma)\Vert) = O _ {p}(n^{-1/2})$ implies $\widehat{e} _ {i} = e _ {i} - X _ {i}^{\prime}(\widehat{\beta}(\widehat{\gamma}) - \beta _ {0}) - X _ {i}(\widehat{\gamma})^{\prime}\widehat{\delta}(\widehat{\gamma})$ approximates $e _ {i}$ uniformly in sample second moments (while under fixed alternatives $\delta _ {0} \ne 0$, consistency of $(\widehat{\beta}, \widehat{\delta}, \widehat{\gamma})$ prevents the variance inflation suffered by restricted OLS residuals $\widetilde{e} _ {i}$, improving finite-sample power). Conditional on $𝒲 _ {n}$, the residualized bootstrap score process $s _ {n}^{\ast}(\gamma) := n^{-1/2}\sum _ {i=1}^{n}\widehat{\widetilde{X}} _ {i}(\gamma)\widehat{e} _ {i}\xi _ {i}^{\ast}$ has exact mean ${0}$ and conditional covariance $n^{-1}\sum _ {i=1}^{n}\widehat{\widetilde{X}} _ {i}(\gamma _ {1})\widehat{\widetilde{X}} _ {i}(\gamma _ {2})^{\prime}\widehat{e} _ {i}^{2} \xrightarrow{p} 𝔼[\widetilde{X} _ {i}(\gamma _ {1})\widetilde{X} _ {i}(\gamma _ {2})^{\prime}e _ {i}^{2}] =: 𝑽(\gamma _ {1}, \gamma _ {2})$, so by the conditional multiplier CLT (Hansen (1996, Theorem 2)) $\mathrm{F} _ {b}^{\ast}$ converges weakly in probability conditional on $𝒲 _ {n}$ to the exact asymptotic null distribution $\mathrm{F} _ {\infty} := \sup _ {\gamma \in \Gamma}\sigma^{-2}𝑮(\gamma)^{\prime}𝑲(\gamma, \gamma)^{-1}𝑮(\gamma)$ ($𝑮$ Gaussian with covariance $𝑽$, automatically adapting to conditional heteroskedasticity!). Provided the CDF of $\mathrm{F} _ {\infty}$ is continuous at its $1 - \alpha$ quantile (guaranteed when $𝑽(\gamma, \gamma) \gt 0$ on $\Gamma$ by Tsirelson's theorem for Gaussian-process suprema), $\lim _ {n, B \to \infty}ℙ[p _ {n}^{\ast} \lt \alpha] = \alpha$. Finally, invariance in step 2(b) under $Y _ {i}^{\ast} = X _ {i}^{\prime}b + \widehat{e} _ {i}\xi _ {i}^{\ast}$ for *any* $b \in ℝ^{k}$ holds identically in finite samples because both $𝑴 _ {X} = 𝑰 _ {n} - 𝑿(𝑿^{\prime}𝑿)^{-1}𝑿^{\prime}$ and $𝑴 _ {[𝑿, 𝑿(\gamma)]}$ annihilate $𝑿b$.

**Note.** Valid for independent observations; asymptotic justification is attributed by the text to Andrews and Ploberger (1994) and B. E. Hansen (1996). Section 23.8 Testing for Nonlinear Components. Source passage: Ch_23/Ch_23.md, lines 438-450; manuscript p. 785-786.

**Note (references).** (1) Andrews, Donald W. K. and Werner Ploberger (1994): “Optimal tests when a nuisance parameter is present only under the alternative,” *Econometrica,* 62, 1383-1414. · [DOI 10.2307/2951753](https://doi.org/10.2307/2951753) (2) Hansen, Bruce E. (1996): “Inference when a nuisance parameter is not identified under the null hypothesis,” *Econometrica*, 64, 413-430. · [DOI 10.2307/2171789](https://doi.org/10.2307/2171789)

---

### Procedure (23.8 cluster multiplier bootstrap test for nonlinear components)

**Depends on:** Definition (23.8 sup-F test for nonlinear components), Procedure (23.8 multiplier bootstrap test for nonlinear components)

**Statement.**
For clustered samples we need to make a minor modification. Write the regression by cluster as

$$
    𝒀 _ {g}=𝑿 _ {g} \beta+𝑿 _ {g}(\gamma) \delta+𝒆 _ {g} .
$$

The bootstrap method is modified by altering steps 2a and 2b above. Let $N$ denote the number of clusters. The modified algorithm uses the following steps.

1. (a) Generate $N$ random variables $\xi _ {g}^{\ast}$ with mean zero and variance 1.
    (b) Set $𝒀 _ {g}^{\ast}=\widehat{𝒆} _ {g} \xi _ {g}^{\ast}$.

**Note (addendum).** Mathematical completion: Drawing scalar multipliers $\lbrace\xi _ {g}^{\ast}\rbrace _ {g=1}^{N}$ i.i.d. across clusters $g = 1, \dots, N$ independently of the data $𝒲 _ {n}$ with $𝔼[\xi _ {g}^{\ast} \mid 𝒲 _ {n}] = 0$, $𝔼[(\xi _ {g}^{\ast})^{2} \mid 𝒲 _ {n}] = 1$, and $𝔼[(\xi _ {g}^{\ast})^{4} \mid 𝒲 _ {n}] \lt \infty$ (e.g., Rademacher $\xi _ {g}^{\ast} \in \lbrace\pm 1\rbrace$ as in the wild cluster bootstrap of Cameron, Gelbach, and Miller (2008)) and setting $𝒀 _ {g}^{\ast} = \widehat{𝒆} _ {g}\xi _ {g}^{\ast} \in ℝ^{n _ {g}}$ preserves arbitrary intra-cluster error covariance: conditional on $𝒲 _ {n}$, $𝔼[𝒀 _ {g}^{\ast}𝒀 _ {g}^{\ast\prime} \mid 𝒲 _ {n}] = \widehat{𝒆} _ {g}\widehat{𝒆} _ {g}^{\prime}$ and $𝔼[𝒀 _ {g}^{\ast}𝒀 _ {h}^{\ast\prime} \mid 𝒲 _ {n}] = 𝟎$ for $g \ne h$. Consequently, conditional on $𝒲 _ {n}$, the cluster-summed bootstrap score process $n^{-1/2}\sum _ {g=1}^{N}\widehat{\widetilde{𝑿}} _ {g}(\gamma)^{\prime}\widehat{𝒆} _ {g}\xi _ {g}^{\ast}$ ($n = \sum _ {g=1}^{N}n _ {g}$) has conditional covariance $n^{-1}\sum _ {g=1}^{N}(\widehat{\widetilde{𝑿}} _ {g}(\gamma _ {1})^{\prime}\widehat{𝒆} _ {g})(\widehat{\widetilde{𝑿}} _ {g}(\gamma _ {2})^{\prime}\widehat{𝒆} _ {g})^{\prime}$, which converges to the true cluster-covariance kernel under $ℍ _ {0}: \delta = 0$ when clusters are mutually independent, $N \to \infty$, and cluster sizes satisfy $(\max _ {1\le g\le N}n _ {g}^{2})/n \to 0$ (Hansen and Lee (2019); Djogbenou, MacKinnon, and Nielsen (2019)). When cluster fixed effects $u _ {g}$ are included (as in (23.9)), $𝑿 _ {g}$ includes the cluster indicators so within-cluster demeaning is applied identically in each bootstrap replication $\mathrm{F} _ {b}^{\ast}$.

**Note.** Section 23.8 Testing for Nonlinear Components. Source passage: Ch_23/Ch_23.md, lines 452-461; manuscript p. 786.

**Note (references).** (1) Cameron, A. Colin, Johan B. Gelbach, and Douglas L. Miller (2008): “Bootstrap-based improvements for inference with clustered errors,” *Review of Economics and Statistics*, 90, 414-437. · [DOI 10.1162/rest.90.3.414](https://doi.org/10.1162/rest.90.3.414) (2) Djogbenou, A.A., MacKinnon, J.G. and Nielsen, M.Ø. (2019). "Asymptotic theory and wild bootstrap inference with clustered errors." Journal of Econometrics, 212(2), 393-412. · [DOI 10.1016/j.jeconom.2019.04.035](https://doi.org/10.1016/j.jeconom.2019.04.035) (3) Hansen, Bruce E. and Seojeong Lee (2019): “Asymptotic Theory for Clustered Samples,” *Journal of Econometrics*, 210, 268-290. · [DOI 10.1016/j.jeconom.2019.02.001](https://doi.org/10.1016/j.jeconom.2019.02.001)

---

[Previous part](part_01.md) · End of [`ch23`](../ch23.md)
