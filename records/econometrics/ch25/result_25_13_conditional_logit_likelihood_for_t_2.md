[Econometrics: records](../README.md) / [`ch25`](README.md)

### Result (25.13 conditional logit likelihood for T=2)

**Depends on:** Definition (25.3 logit model), Definition (25.13 binary choice panel model)

**Regime.** two-period (T = 2) binary logit panel model Y\_{it}* = X\_{it}'beta + u_i + e\_{it}, Y\_{it} = 1{Y\_{it}* > 0}, with logistic errors conditionally independent across t given (X\_{i1}, X\_{i2}, u_i)

**Delivers.** elimination of the individual effect u_i by conditioning on N_i = Y\_{i1} + Y\_{i2} = 1, conditional choice probabilities 1 - Lambda(Delta X_i'beta) and Lambda(Delta X_i'beta), and conditional log-likelihood free of u_i

**Statement.**
Consequently there is no fixed effects estimator for the probit model. However, for the logit model Chamberlain $(1980,1984)$ developed a fixed effects estimator based on a conditional likelihood. He showed that a feature of the logistic distribution is that the individual effect can be eliminated via odds ratios, allowing the calculation of the likelihood conditional on the sum of the dependent variable.

We illustrate the construction of the likelihood for the case $T=2$. Let $Y _ {i 1}, Y _ {i 2}$ denote the outcomes and $N _ {i}=Y _ {i 1}+Y _ {i 2}$ denote their sum. We calculate the conditional distribution of $\left(Y _ {i 1}, Y _ {i 2}\right)$ given $N _ {i}$. This is the distribution of the choices given the total number of choices.

Similarly $ℙ\left[Y _ {i 1}=0 \mid N _ {i}=1\right]=\Lambda\left(\Delta X _ {i}^{\prime} \beta\right)$. Together the log-likelihood function is

$$
    \ell _ {n}(\beta)=\sum _ {i=1}^{n} \mathbb{1}\left\lbrace N _ {i}=1\right\rbrace\left[\left(1-Y _ {i 1}\right) Y _ {2 i} \log \Lambda\left(\Delta X _ {i}^{\prime} \beta\right)+Y _ {i 1}\left(1-Y _ {i 2}\right) \log \left(1-\Lambda\left(\Delta X _ {i t}^{\prime} \beta\right)\right)\right] .
$$

**Proof.**
When $N _ {i}=0$ or $N _ {i}=2$ the likelihood is trivial. That is,

$$
    \begin{aligned}
    & ℙ\left[Y _ {i t}=0 \mid N _ {i}=0\right]=0 \cr
    & ℙ\left[Y _ {i t}=1 \mid N _ {i}=2\right]=1 .
    \end{aligned}
$$

This does not depend on $\beta$, so does not affect estimation. Thus we focus exclusively on the case $N _ {i}=1$.

The choice probabilities are

$$
    \begin{aligned}
    & ℙ\left[Y _ {i t}=0\right]=\frac{\exp \left(-X _ {i t}^{\prime} \beta-u _ {i}\right)}{1+\exp \left(-X _ {i t}^{\prime} \beta-u _ {i}\right)} \cr
    & ℙ\left[Y _ {i t}=1\right]=\frac{1}{1+\exp \left(-X _ {i t}^{\prime} \beta-u _ {i}\right)} .
    \end{aligned}
$$

Their ratio is

$$
    \frac{ℙ\left[Y _ {i t}=0\right]}{ℙ\left[Y _ {i t}=1\right]}=\exp \left(-X _ {i t}^{\prime} \beta-u _ {i}\right) .
$$

Taking a further ratio for $t=1$ and $t=2$ we obtain

$$
    \frac{ℙ\left[Y _ {i 1}=0\right]}{ℙ\left[Y _ {i 1}=1\right]} \frac{ℙ\left[Y _ {i 2}=1\right]}{ℙ\left[Y _ {i 2}=0\right]}=\frac{\exp \left(-X _ {1 t}^{\prime} \beta-u _ {i}\right)}{\exp \left(-X _ {2 t}^{\prime} \beta-u _ {i}\right)}=\exp \left(\left(X _ {2 t}-X _ {1 t}\right)^{\prime} \beta\right) .
$$

This does not depend on the fixed effect $u _ {i}$. It is a function only of the change in the regressors $\Delta X _ {i}=$ $X _ {i 2}-X _ {i 1}$.

This is effectively a nonlinear within transformation. This odds ratio eliminates dependence on the individual effect due to the exponential structure of the logistic distribution. This is special to the logit model and allows construction of a conditional likelihood function which is free of $u _ {i}$.

Consider the choice probability for period 1 given $N _ {i}=1$. It is

$$
    \begin{aligned}
    ℙ\left[Y _ {i 1}=1 \mid N _ {i}=1\right] & =\frac{ℙ\left[Y _ {i 1}=1, Y _ {i 2}=0\right]}{ℙ\left[Y _ {i 1}=1, Y _ {i 2}=0\right]+ℙ\left[Y _ {i 1}=0, Y _ {i 2}=1\right]} \cr
    & =\frac{ℙ\left[Y _ {i 1}=1\right] ℙ\left[Y _ {i 2}=0\right]}{ℙ\left[Y _ {i 1}=1\right] ℙ\left[Y _ {i 2}=0\right]+ℙ\left[Y _ {i 1}=0\right] ℙ\left[Y _ {i 2}=1\right]} \cr
    & =\frac{1}{1+\frac{ℙ\left[Y _ {i 1}=0\right]}{ℙ\left[Y _ {i 1}=1\right]} \frac{ℙ\left[Y _ {i 2}=1\right]}{ℙ\left[Y _ {i 2}=0\right]}} \cr
    & =\frac{1}{1+\exp \left(\Delta X _ {i}^{\prime} \beta\right)} \cr
    & =1-\Lambda\left(\Delta X _ {i}^{\prime} \beta\right) .
    \end{aligned}
$$

**Note (printed slip).** In the conditional log-likelihood display, the first term prints $Y _ {2i}$ and the second term prints $\Delta X _ {it}'\beta$; read $Y _ {i2}$ and $\Delta X _ i'\beta$ (where $\Delta X _ i = X _ {i2} - X _ {i1}$).

**Note (printed slip).** In the trivial-cases display of the derivation, the first row prints $ℙ[Y _ {it} = 0 \mid N _ i = 0] = 0$; read $ℙ[Y _ {it} = 0 \mid N _ i = 0] = 1$ (or $ℙ[Y _ {it} = 1 \mid N _ i = 0] = 0$).

**Note (printed slip).** In the double-ratio display of the derivation, the regressor subscripts print $X _ {1t}'$, $X _ {2t}'$, and $(X _ {2t} - X _ {1t})'\beta$; read $X _ {i1}'$, $X _ {i2}'$, and $(X _ {i2} - X _ {i1})'\beta$.

**Note (addendum).** Mathematical completion: Every probability in the derivation implicitly conditions on the full vector $(X _ {i1}, X _ {i2}, u _ {i})$ and requires two key assumptions: (1) *Strict exogeneity and conditional serial independence*: $(e _ {i1}, e _ {i2}) \mid (X _ {i1}, X _ {i2}, u _ {i}) \stackrel{\mathrm{i.i.d.}}{\sim} \Lambda$, so $(Y _ {i1}, Y _ {i2})$ are conditionally independent given $(X _ {i1}, X _ {i2}, u _ {i})$ with $ℙ[Y _ {it} = 1 \mid X _ {i1}, X _ {i2}, u _ {i}] = \Lambda(X _ {it}^{\prime}\beta + u _ {i}) \in (0, 1)$. Strict exogeneity is essential: if $X _ {i2}$ contains the lagged outcome $Y _ {i1}$, $ℙ[Y _ {i1} = 1, Y _ {i2} = 0 \mid X _ {i1}, X _ {i2}, u _ {i}]$ fails to factor as $\Lambda(X _ {i1}^{\prime}\beta + u _ {i})(1 - \Lambda(X _ {i2}^{\prime}\beta + u _ {i}))$ and the second equality of the conditional choice probability display fails. (2) *Positivity and switcher partition*: Because $0 \lt \Lambda(v) \lt 1$ for all finite $(X _ {i1}, X _ {i2}, u _ {i})$, $ℙ[N _ {i} = 1 \mid X _ {i1}, X _ {i2}, u _ {i}] = \Lambda(X _ {i1}^{\prime}\beta + u _ {i})(1 - \Lambda(X _ {i2}^{\prime}\beta + u _ {i})) + (1 - \Lambda(X _ {i1}^{\prime}\beta + u _ {i}))\Lambda(X _ {i2}^{\prime}\beta + u _ {i}) \gt 0$, justifying division by $ℙ[N _ {i} = 1 \mid X _ {i1}, X _ {i2}, u _ {i}]$ and by $ℙ[Y _ {i1} = 1 \mid X _ {i}, u _ {i}]ℙ[Y _ {i2} = 0 \mid X _ {i}, u _ {i}] \gt 0$. Since $\lbrace N _ {i} = 1\rbrace = \lbrace(Y _ {i1}, Y _ {i2}) = (0, 1)\rbrace \sqcup \lbrace(Y _ {i1}, Y _ {i2}) = (1, 0)\rbrace$ is partitioned by $(1 - Y _ {i1})Y _ {i2} = 1$ and $Y _ {i1}(1 - Y _ {i2}) = 1$, conditioning on $N _ {i} = 1$ yields $Y _ {i2} \mid (X _ {i1}, X _ {i2}, u _ {i}, N _ {i} = 1) \sim \mathop{\mathrm{Bernoulli}}\nolimits(\Lambda(\Delta X _ {i}^{\prime}\beta))$. Structurally, this elimination works because $\log(\Lambda(v)/(1 - \Lambda(v))) = v$ makes $Y _ {it} \mid (X _ {i}, u _ {i})$ a canonical exponential family in $u _ {i}$ with sufficient statistic $N _ {i} = \sum _ {t=1}^{T}Y _ {it}$ (Chamberlain (1980)), whereas for probit or non-logistic links with fixed $T$ and bounded $X _ {i t}$ support, Chamberlain (2010, Theorem 1) proves $\beta$ is not even point-identified (nor $\sqrt{n}$-estimable).

**Note.** The $T = 2$ derivation eliminating $u _ i$ via logistic odds ratios and establishing $ℙ[Y _ {i1} = 1 \mid N _ i = 1] = 1 - \Lambda(\Delta X _ i'\beta)$ for $\Delta X _ i = X _ {i2} - X _ {i1}$ sits between the setup paragraph and the conditional log-likelihood display. Section 25.13 Binary Panel Data. Source passage: Ch_25/Ch_25.md, lines 610-612, 662-666; proof lines 614-660; manuscript p. 824-825.

**Note (references).** (1) Chamberlain, Gary (1980): “Analysis of covariance with qualitative data,” *Review of Economic Studies*, 47, 225-238. · [DOI 10.2307/2297110](https://doi.org/10.2307/2297110) (2) Chamberlain, Gary (2010): “Binary response models for panel data: Identification and information,” *Econometrica*, 78, 159-168. · [DOI 10.3982/ecta8419](https://doi.org/10.3982/ecta8419)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch25/BinaryChoice.lean#L2017-L2045)
