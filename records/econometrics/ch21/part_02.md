[Econometrics: records](../README.md) / [`ch21`](../ch21.md) / part 2 of 2

### Definition (21.6 modified Fan-Gijbels ROT bandwidth)

**Depends on:** Definition (21.2 sharp regression discontinuity design), Definition (21.4 local linear sharp RDD estimator), Definition 19.2

**Statement.**
Our first suggestion is the Rule-of-Thumb (ROT) bandwidth (19.9) of Fan and Gijbels (1996) modified to allow for a discontinuity at $x=c$. The method requires a reference model. A modest extension of Fan-Gijbels' approach is a $q^{t h}$ order polynomial plus a level shift discontinuity. This model is

$$
    m(x)=\beta _ {0}+\beta _ {1} x+\beta _ {2} x^{2}+\cdots+\beta _ {q} x^{q}+\beta _ {q+1} D
$$

where $D=\mathbb{1}\lbrace x \geq c\rbrace$. Estimate this model by least squares, obtain coefficient estimates and the variance estimate $\widehat{\sigma}^{2}$. From the coefficient estimates calculate the estimated second derivative

$$
    \widehat{m}^{\prime \prime}(x)=2 \widehat{\beta} _ {2}+6 \widehat{\beta} _ {3} x+12 \widehat{\beta} _ {4} x^{2}+\cdots+q(q-1) \widehat{\beta} _ {q} x^{q-2} .
$$

The constant $\bar{B}$ in (19.9) is estimated by

$$
    \widehat{B}=\frac{1}{n} \sum _ {i=1}^{n}\left(\frac{1}{2} \widehat{m}^{\prime \prime}\left(X _ {i}\right)\right)^{2} \mathbb{1}\left\lbrace\xi _ {1} \leq X _ {i} \leq \xi _ {2}\right\rbrace
$$

where $\left[\xi _ {1}, \xi _ {2}\right]$ is the region of evaluation (and can be set to equal to the support of $X$ when the latter is bounded). The reference bandwidth (19.9) is then

$$
    h _ {\mathrm{rot}}=0.58\left(\frac{\widehat{\sigma}^{2}\left(\xi _ {2}-\xi _ {1}\right)}{\widehat{B}}\right)^{1 / 5} n^{-1 / 5} . \qquad (21.3)
$$

Fan-Gijbels recommend $q=4$ but other choices can be used for the polynomial order. The ROT bandwidth (21.3) is appropriate for any normalized (variance one) kernel. For the unnormalized rectangular kernel $K(u)=1 / 2$ for $\vert u\vert \leq 1$ replace the constant 0.58 with 1.00. For the unnormalized Triangular kernel $K(u)=1-\vert u\vert$ for $\vert u\vert \leq 1$ replace the constant 0.58 with 1.42.

**Referenced equations:**

$$
    h _ {\mathrm{rot}}=0.58\left(\frac{\widehat{\sigma}^{2}\left(\xi _ {2}-\xi _ {1}\right)}{n \widehat{B}}\right)^{1 / 5} . \qquad (19.9)
$$

**Note (addendum).** Mathematical completion: Algebraic well-posedness of (21.3) requires polynomial order $q \ge 2$ (for $q \in \lbrace0, 1\rbrace$, $\widehat{m}^{\prime\prime}(x) \equiv 0$ forces $\widehat{B} = 0$ and $h _ {\mathrm{rot}} = +\infty$), full column rank $q + 2$ of the global OLS design matrix $[1, X _ {i}, \dots, X _ {i}^{q}, D _ {i}]$ (requiring observations on both sides of $c$ and at least $q + 1$ distinct $X _ {i}$ values), $\xi _ {2} \gt \xi _ {1}$, $\widehat{\sigma}^{2} \gt 0$, and $\widehat{B} \gt 0$. Two approximations underlie (21.3): first, the pilot polynomial $m(x) = \sum _ {j=0}^{q}\beta _ {j}x^{j} + \beta _ {q+1}D$ constrains $m^{(r)}(c+) = m^{(r)}(c-)$ for all $r \ge 1$, whereas interacting $(x - c)^{j}$ with $D$ is needed to capture curvature jumps $m^{\prime\prime}(c+) \ne m^{\prime\prime}(c-)$; second, (21.3) targets interior global AIMSE (`Theorem 19.3`, `Definition (19.9 Rule-of-Thumb bandwidth)`), where for an arbitrary second-order kernel $K _ {0}$ with $\mu _ {2}(K _ {0}) = \int u^{2}K _ {0}(u)\thinspace du = \sigma _ {0}^{2}$ and roughness $R _ {K _ {0}} = \int K _ {0}(u)^{2}\thinspace du$, the prefactor is $(R _ {K _ {0}}/(4\mu _ {2}(K _ {0})^{2}))^{1/5} = \sigma _ {0}^{-1}(R _ {K}/4)^{1/5}$ (`hansen_2022_probabilitystatistics :: Definition 17.2`): rescaling ${0.58}$ by $\sigma _ {0}^{-1} = \sqrt{3}$ for $K _ {0}(u) = \frac{1}{2}\mathbb{1}\lbrace\vert u\vert \le 1\rbrace$ gives $0.58\sqrt{3} \approx 1.0046$ (exact $(9/8)^{1/5} \approx 1.0238$), and rescaling by $\sigma _ {0}^{-1} = \sqrt{6}$ for $K _ {0}(u) = (1 - \vert u\vert)\mathbb{1}\lbrace\vert u\vert \le 1\rbrace$ gives $0.58\sqrt{6} \approx 1.4207$ (exact $6^{1/5} \approx 1.4310$), whereas minimizing boundary AMSE of $\widehat{\theta}$ directly at $x = c$ replaces $(R _ {K}, 1)$ by $(R _ {K}^{\ast}, \vert\sigma _ {K^{\ast}}^{2}\vert)$ and requires regularizing $\vert m^{\prime\prime}(c+) - m^{\prime\prime}(c-)\vert$ (Imbens and Kalyanaraman (2012, Proposition 1)).

**Note.** Section 21.6 Bandwidth Selection. Source passage: Ch_21/Ch_21.md, lines 159-183; manuscript p. 751-752.

**Note (references).** (1) Fan, Jianqing and Irene Gijbels (1996): *Local Polynomial Modelling and Its Applications*, Chapman-Hall. · [Digital reprint DOI 10.1201/9780203748725](https://doi.org/10.1201/9780203748725) · [Print ISBN 0-412-98321-4](https://openlibrary.org/isbn/0412983214) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (3) Imbens, Guido W., and Karthik Kalyanaraman (2012): “Optimal bandwidth choice for the regression discontinuity estimator,” *Review of Economic Studies*, 79, 933-959. · [DOI 10.1093/restud/rdr043](https://doi.org/10.1093/restud/rdr043)

---

### Definition (21.7 partially linear RDD model with covariates)

**Depends on:** Definition (21.2 sharp regression discontinuity design)

**Statement.**
Denote the variables as $(Y, X, Z)$ where $Z$ is a vector of covariates. Again consider the potential outcomes framework where $Y _ {0}$ and $Y _ {1}$ are the outcome with and without treatment. Assume that the CEFs take the partially linear form

$$
    \begin{aligned}
    & 𝔼\left[Y _ {0} \mid X=x, Z=z\right]=m _ {0}(x)+\beta^{\prime} z \cr
    & 𝔼\left[Y _ {1} \mid X=x, Z=z\right]=m _ {1}(x)+\beta^{\prime} z .
    \end{aligned}
$$

For simplicity we assume that the linear coefficients are the same in the two equations. This is not essential but simplifies the estimation strategy. It follows that the CEF for $Y$ equals

$$
    m(x, z)=m _ {0}(x) \mathbb{1}\lbrace x, c\rbrace+m _ {1}(x) \mathbb{1}\lbrace x \geq c\rbrace+\beta^{\prime} z .
$$

**Note (printed slip).** The opening paragraph prints $\text{'}Y _ {0}$ and $Y _ {1}$ are the outcome with and without treatment'; as in Sections 21.2 and 21.10 and the $m(x,z)$ display below, $Y _ {0}$ is the outcome without treatment and $Y _ {1}$ is the outcome with treatment.

**Note (printed slip).** The display for $m(x,z)$ prints $\mathbb{1}\lbrace x, c\rbrace$; read $\mathbb{1}\lbrace x \lt c\rbrace$.

**Note (addendum).** Mathematical completion: Well-posedness requires $𝔼\vert Y _ {0}\vert \lt \infty$, $𝔼\vert Y _ {1}\vert \lt \infty$, and $𝔼\Vert Z\Vert \lt \infty$. Separate identification of $\beta \in ℝ^{k}$ from the nonparametric functions $(m _ {0}, m _ {1})$ requires that $Z$ contain neither a constant nor any deterministic function of $X$ (such as $D = \mathbb{1}\lbrace X \ge c\rbrace$) and that the conditional covariance residual matrix $\boldsymbol{\Phi} := 𝔼[(Z - 𝔼[Z \mid X])(Z - 𝔼[Z \mid X])^{\prime}]$ be symmetric positive definite (Robinson (1988, Eq. 3.5); Li and Racine (2007, Section 7.1.1)). Furthermore, given these partially linear CEFs with $m _ {0}, m _ {1}$ continuous at $c$, $\theta(x) = 𝔼[𝔼[Y _ {1} - Y _ {0} \mid X, Z] \mid X = x] = m _ {1}(x) - m _ {0}(x)$ whatever $Z$ is, so the covariate-adjusted jump $m(c+, z) - m(c-, z) = m _ {1}(c) - m _ {0}(c)$ equals the unconditional cut-off ATE $\bar{\theta} = 𝔼[Y _ {1} - Y _ {0} \mid X = c]$ of `Definition (21.3 cut-off conditional ATE and potential outcome CEFs)`; these CEFs are plausible when $Z$ is a predetermined (pre-treatment) covariate unaffected by treatment $D$ with $g(x) := 𝔼[Z \mid X = x]$ continuous at $x = c$: if instead $Z = (1 - D)Z _ {0} + D Z _ {1}$ is a post-treatment variable shifted by $D$ at $c$ ($𝔼[Z _ {1} - Z _ {0} \mid X = c] \ne 0$), these CEFs with $m _ {0}, m _ {1}$ continuous at $c$ typically fail, and conditioning on $Z$ removes the mediated effect $\beta^{\prime}𝔼[Z _ {1} - Z _ {0} \mid X = c]$ and biases the causal estimand (Calonico, Cattaneo, Farrell, and Titiunik (2019, Section 2); Frölich (2007, Footnote 4)).

**Note.** Section 21.7 RDD with Covariates. Source passage: Ch_21/Ch_21.md, lines 203-216; manuscript p. 753.

**Note (references).** (1) Calonico, Sebastian, Matias D. Cattaneo, Max H. Farrell, and Rocío Titiunik (2019): “Regression discontinuity designs using covariates,” *Review of Economics and Statistics*, 101, 442-451. · [DOI 10.1162/rest_a_00760](https://doi.org/10.1162/rest_a_00760) (2) Frölich, M. (2007), "Nonparametric IV estimation of local average treatment effects with covariates", Journal of Econometrics 139(1), 35-75. · [DOI 10.1016/j.jeconom.2006.06.004](https://doi.org/10.1016/j.jeconom.2006.06.004) (3) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics) (4) Robinson, Peter R. (1988) “Root-n-consistent semiparametric regression,” *Econometrica*, 56, 931-954. · [DOI 10.2307/1912705](https://doi.org/10.2307/1912705)

---

### Result (21.7 identification in partially linear RDD with covariates)

**Depends on:** Definition (21.3 cut-off conditional ATE and potential outcome CEFs), Definition (21.7 partially linear RDD model with covariates), Theorem 21.1

**Regime.** sharp RDD assignment D = 1{X >= c}; partially linear potential outcome CEFs with m_0(x) and m_1(x) continuous at x = c (inherited: Theorem 21.1, Definition (21.7 partially linear RDD model with covariates))

**Delivers.** identification of the cut-off conditional ATE as m(c+, z) - m(c-, z)

**Statement.**
A minor extension of Theorem 21.1 shows that the conditional ATE is $\bar{\theta}=m(c+, z)-m(c-, z)$.

**Proof.** Not proved in source. Stated as a minor extension of Theorem 21.1.

**Note (addendum).** Mathematical completion (omitted proof of covariate-adjusted sharp RD identification): Assume $D = \mathbb{1}\lbrace X \ge c\rbrace$, $Y _ {0}, Y _ {1} \in L^{1}(ℙ)$, $\Vert Z\Vert \in L^{1}(ℙ)$, continuity of $m _ {0}$ and $m _ {1}$ at $x = c$, and two-sided conditional support positivity of $X$ given $Z = z$ around $c$ for $P _ {Z}$-a.e. $z$ (e.g., conditional density $f _ {X \mid Z}(x \mid z) \gt 0$ on $(c - \delta _ {0}, c) \cup (c, c + \delta _ {0}){}$). Because $\mathbb{1}\lbrace X \lt c\rbrace$ and $\mathbb{1}\lbrace X \ge c\rbrace$ are $\sigma(X, Z)$-measurable, `Theorem 2.3` applied to $Y = Y _ {0}\mathbb{1}\lbrace X \lt c\rbrace + Y _ {1}\mathbb{1}\lbrace X \ge c\rbrace$ yields $𝔼[Y \mid X, Z] = \mathbb{1}\lbrace X \lt c\rbrace 𝔼[Y _ {0} \mid X, Z] + \mathbb{1}\lbrace X \ge c\rbrace 𝔼[Y _ {1} \mid X, Z] = m _ {0}(X)\mathbb{1}\lbrace X \lt c\rbrace + m _ {1}(X)\mathbb{1}\lbrace X \ge c\rbrace + \beta^{\prime}Z$ $ℙ$-a.s. Fixing $z$ in this support set and taking one-sided limits as $x \downarrow c$ and $x \uparrow c$ gives $m(c+, z) = \lim _ {x \downarrow c}(m _ {1}(x) + \beta^{\prime}z) = m _ {1}(c) + \beta^{\prime}z$ and $m(c-, z) = \lim _ {x \uparrow c}(m _ {0}(x) + \beta^{\prime}z) = m _ {0}(c) + \beta^{\prime}z$, so $m(c+, z) - m(c-, z) = m _ {1}(c) - m _ {0}(c) = 𝔼[Y _ {1} - Y _ {0} \mid X = c, Z = z]$ (independent of $z$). Integrating over $Z \mid X = c$ by the Law of Iterated Expectations (`Theorem 2.2`) gives $\bar{\theta} = 𝔼[𝔼[Y _ {1} - Y _ {0} \mid X = c, Z] \mid X = c] = m _ {1}(c) - m _ {0}(c) = m(c+, z) - m(c-, z)$. More generally, even if covariate slopes differ across arms ($𝔼[Y _ {d} \mid X = x, Z = z] = m _ {d}(x) + \beta _ {d}^{\prime}z$) or the partially linear specification is misspecified, local linear additive covariate adjustment remains consistent for $\bar{\theta}$ whenever $𝔼[Z \mid X = x]$ is continuous at $x = c$ (Calonico, Cattaneo, Farrell, and Titiunik (2019, Theorem 1)).

**Note.** Section 21.7 RDD with Covariates. Source passage: Ch_21/Ch_21.md, lines 218-218; manuscript p. 753.

**Note (references).** (1) Calonico, Sebastian, Matias D. Cattaneo, Max H. Farrell, and Rocío Titiunik (2019): “Regression discontinuity designs using covariates,” *Review of Economics and Statistics*, 101, 442-451. · [DOI 10.1162/rest_a_00760](https://doi.org/10.1162/rest_a_00760)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch21/Identification.lean#L153-L184). Also: [`result_21_7_identification_partially_linear_rdd`](../../../lean/Hansen_METRICS/Ch21/Identification.lean#L112-L151)

---

### Procedure (21.7 Robinson estimator for RDD with covariates)

**Depends on:** Definition (21.4 local linear sharp RDD estimator), Definition (21.7 partially linear RDD model with covariates)

**Statement.**
Different authors have suggested different methods for estimation of the RDD with covariates model. The preferred method is the estimator of Robinson (1988). See Section 19.24. (It is preferred because Robinson demonstrated that it is semiparametrically efficient while the other suggestions have no efficiency justification.) The estimation method is as follows.

1. Use the RDD local linear estimator to regress $Y _ {i}$ on $X _ {i}$ to obtain the first-step fitted values $\widehat{m} _ {i}=$ $\widehat{m}\left(X _ {i}\right)$.
2. Using LL regression, regress $Z _ {i 1}$ on $X _ {i}, Z _ {i 2}$ on $X _ {i}, \ldots$, and $Z _ {i k}$ on $X _ {i}$, obtaining the fitted values for the covariates, say $\widehat{g} _ {1 i}, \ldots, \widehat{g} _ {k i}$.
3. Regress $Y _ {i}-\widehat{m} _ {i}$ on $Z _ {1 i}-\widehat{g} _ {1 i}, \ldots, Z _ {k i}-\widehat{g} _ {k i}$ to obtain the coefficient estimate $\widehat{\beta}$ and standard errors.
4. Construct the residual $\widehat{e} _ {i}=Y _ {i}-Z _ {i}^{\prime} \widehat{\beta}$.
5. Use the RDD local linear estimator to regress $\widehat{e} _ {i}$ on $X _ {i}$ to obtain the nonparametric estimator $\widehat{m}(x)$, conditional ATE $\widehat{\theta}$, and associated standard errors.

**Note (printed slip).** Step 2 indexes the covariates as $Z _ {i 1}, Z _ {i 2}, \ldots, Z _ {i k}$ whereas Step 3 writes $Z _ {1 i}, \ldots, Z _ {k i}$ (matching $\widehat{g} _ {1 i}, \ldots, \widehat{g} _ {k i}$); both refer to observation $i$'s $k$ covariates.

**Note (addendum).** Mathematical completion: Notice the deliberate asymmetry between Step 1 and Step 2: Step 1 uses the two-sided *RDD* local linear estimator (allowing a jump at $c$) because $𝔼[Y \mid X = x] = m _ {0}(x)\mathbb{1}\lbrace x \lt c\rbrace + m _ {1}(x)\mathbb{1}\lbrace x \ge c\rbrace + \beta^{\prime}g(x)$ jumps by $\bar{\theta}$ at $x = c$, whereas Step 2 uses *smooth* local linear regression across $c$ under the local-balance assumption that $g(x) := 𝔼[Z \mid X = x]$ is $C^{2}$ across $c$ (if $g(x)$ jumped at $c$, smooth LL in Step 2 would incur $O(1)$ bias near $c$). Under i.i.d. sampling with scalar $X$ ($d = 1 \lt 4$), $𝔼[e \mid X, Z] = 0$, $𝔼[e^{4} + \Vert Z\Vert^{4}] \lt \infty$, $\boldsymbol{\Phi} = 𝔼[(Z - g(X))(Z - g(X))^{\prime}] \gt 0$, $f$ bounded and strictly positive on compact support (or density trimming as in Robinson (1988, Theorem)), and first-step bandwidth $h _ {1}$ satisfying $nh _ {1}^{2} \to \infty$ and $nh _ {1}^{8} \to 0$ (which accommodates $h _ {1} \propto n^{-1/5}$ because one-sided LL in Step 1 avoids $O(h _ {1})$ boundary bias around $c$), Step 3 achieves $\sqrt{n}(\widehat{\beta} - \beta) \xrightarrow{d} \mathrm{N}(0, \boldsymbol{\Phi}^{-1}\boldsymbol{\Psi}\boldsymbol{\Phi}^{-1})$ with $\boldsymbol{\Psi} = 𝔼[e^{2}(Z - g(X))(Z - g(X))^{\prime}]$ (`Procedure (19.24 Robinson three-step estimator)`; Li and Racine (2007, Theorem 7.1); semiparametrically efficient when $𝔼[e^{2} \mid X, Z] = \sigma _ {e}^{2}$ is homoskedastic). In Step 5, linearity of the RDD estimator at $x = c$ with second-step bandwidth $h$ ($h \to 0$, $nh \to \infty$) gives $\widehat{\theta} = \widehat{\theta} _ {\mathrm{oracle}} - (\widehat{g} _ {\mathrm{RDD}}(c+) - \widehat{g} _ {\mathrm{RDD}}(c-))^{\prime}(\widehat{\beta} - \beta)$, where $\widehat{\theta} _ {\mathrm{oracle}}$ uses true $Y _ {i} - Z _ {i}^{\prime}\beta$; since $\widehat{\beta} - \beta = O _ {p}(n^{-1/2}) = o _ {p}((nh)^{-1/2})$, $\sqrt{nh}(\widehat{\theta} - \widehat{\theta} _ {\mathrm{oracle}}) \xrightarrow{p} 0$, and because $\mathop{\mathrm{var}}\nolimits(Y \mid X = x) = \sigma _ {e}^{2}(x) + \beta^{\prime}\mathop{\mathrm{var}}\nolimits(Z \mid X = x)\beta$ (`Theorem 2.2`), Step 5 strictly reduces the `Result (21.5 asymptotic bias and variance of sharp RDD estimator)` asymptotic variance whenever $\beta^{\prime}\mathop{\mathrm{var}}\nolimits(Z \mid X = c\pm)\beta \gt 0$.

**Note.** The text notes following Step 5 (citing Robinson (1988) and Section 19.24) that this estimator is semiparametrically efficient and that conventional asymptotic theory and inference apply. Section 21.7 RDD with Covariates. Source passage: Ch_21/Ch_21.md, lines 220-226; manuscript p. 753-754.

**Note (references).** (1) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics) (2) Robinson, Peter R. (1988) “Root-n-consistent semiparametric regression,” *Econometrica*, 56, 931-954. · [DOI 10.2307/1912705](https://doi.org/10.2307/1912705)

---

### Definition (21.8 simple rectangular-kernel RDD estimator)

**Depends on:** Definition (21.2 sharp regression discontinuity design), Definition (21.4 local linear sharp RDD estimator), Definition (21.6 modified Fan-Gijbels ROT bandwidth)

**Statement.**
A simple RDD estimator can be implement by a standard regression using conventional software. It is equivalent to a LL estimator with an unnormalized Rectangular bandwidth. Estimate the regression

$$
    Y=\beta _ {0}+\beta _ {1} X+\beta _ {3}(X-c) D+\theta D+e \qquad (21.4)
$$

for the subsample of observations such that $\vert X-c\vert \leq h$. The coefficient estimate $\widehat{\theta}$ is the estimated conditional ATE and inference can proceed conventionally using regression standard errors. The most important choice is the bandwidth. The ROT choice is (21.3) with 1.00 replacing the constant 0.58.

**Referenced equations:**

$$
    h _ {\mathrm{rot}}=0.58\left(\frac{\widehat{\sigma}^{2}\left(\xi _ {2}-\xi _ {1}\right)}{\widehat{B}}\right)^{1 / 5} n^{-1 / 5} . \qquad (21.3)
$$

**Note (addendum).** Mathematical completion: On the subsample $𝒮 _ {h} := \lbrace i : \vert X _ {i} - c\vert \le h\rbrace$, writing $W _ {i} = (1, X _ {i}, (X _ {i} - c)D _ {i}, D _ {i})^{\prime}$ relates (21.4) to the separate one-sided parameterizations $(1 - D _ {i})[\alpha _ {0} + \gamma _ {0}(X _ {i} - c)] + D _ {i}[\alpha _ {1} + \gamma _ {1}(X _ {i} - c)]$ via the nonsingular linear bijection $\alpha _ {0} = \beta _ {0} + \beta _ {1}c$, $\gamma _ {0} = \beta _ {1}$, $\gamma _ {1} = \beta _ {1} + \beta _ {3}$, and $\theta = \alpha _ {1} - \alpha _ {0}$, so the OLS design matrix on $𝒮 _ {h}$ has full column rank ${4}$ if and only if $[c - h, c)$ contains at least two distinct $X _ {i}$ values and $[c, c + h]$ contains at least two distinct $X _ {i}$ values (matching `Definition (21.4 local linear sharp RDD estimator)` with $K _ {0}(u) = \frac{1}{2}\mathbb{1}\lbrace\vert u\vert \le 1\rbrace$). For inference, "regression standard errors" must be Eicker–Huber–White heteroskedasticity-robust (HC0–HC3) rather than classical homoskedastic OLS standard errors: when $\sigma^{2}(c+) \ne \sigma^{2}(c-)$ (for example under heterogeneous treatment effects) and $f(c+) \ne f(c-)$ or local sample counts are unequal, homoskedastic OLS standard errors pool residual variance across $c$ and are asymptotically inconsistent, whereas robust OLS covariance estimators block-diagonalize across $D _ {i} \in \lbrace0, 1\rbrace$ (with HC3 using `Theorem 3.7` leave-one-out cut-off-fit residuals $\widehat{e} _ {i}/(1 - h _ {ii})$, asymptotically equivalent at rate $(n h)^{-1}$ to `Definition (21.5 asymptotic variance estimator and standard error for sharp RDD)`). Valid confidence-interval coverage still requires undersmoothing ($nh^{5} \to 0$) or bias correction when $m^{\prime\prime}(c+) \ne m^{\prime\prime}(c-)$.

**Note.** Section 21.8 A Simple RDD Estimator. Source passage: Ch_21/Ch_21.md, lines 241-247; manuscript p. 754-755.

---

### Definition (21.9 McCrary density discontinuity test)

**Depends on:** Definition (21.2 sharp regression discontinuity design), Definition (21.4 local linear sharp RDD estimator)

**Statement.**
McCrary (2008) implements a formal test for continuity of the density at the cut-off. I only give a brief summary here; see his paper for details. The first step is a fine histogram estimator, similar to Figure 21.2(b) but with more narrow bin widths. The second step is to apply the RDD local linear estimator treating the histogram heights as the outcome variable and the bin midpoints at the running variable. This is a local linear density estimator and is not subject to the boundary bias problems of the conventional kernel density estimator. The RDD conditional ATE is the difference in the density at the cut-off. McCrary derives the asymptotic distribution of the estimator of the density difference and proposes an appropriate t-statistic for testing the hypothesis of a continuous density. If the statistic is large this is evidence against the assumption of no manipulation, suggesting that the RDD design is not appropriate.

**Note (addendum).** Mathematical completion: Formally, let $X _ {1}, \dots, X _ {n}$ be i.i.d. with density $f$ that is $C^{2}$ on $(c - \delta _ {0}, c)$ and $(c, c + \delta _ {0})$ with finite limits $f(c-), f(c+) \gt 0$. Step 1 forms a cut-off-aligned bin grid of width $b = b _ {n} \gt 0$, $I _ {j} = [c + (j - 1)b, c + j b)$ ($j \ge 1$) and $I _ {-k} = [c - k b, c - (k - 1)b)$ ($k \ge 1$) with midpoints $X _ {\ell}^{\ast}$ and normalized histogram heights $Y _ {\ell}^{\ast} = (nb)^{-1}\sum _ {i=1}^{n}\mathbb{1}\lbrace X _ {i} \in I _ {\ell}\rbrace$ (`hansen_2022_probabilitystatistics :: Definition (17.2 histogram density estimator)`), and Step 2 applies one-sided local linear regression (`Definition (21.4 local linear sharp RDD estimator)`) of $Y _ {\ell}^{\ast}$ on $X _ {\ell}^{\ast}$ with compactly supported symmetric kernel $K$ and bandwidth $h = h _ {n} \gt 0$ to obtain $\widehat{f}(c+)$ and $\widehat{f}(c-)$. For first-step binning discretization and quadrature errors $O(b^{2} + (b/h)^{2})$ to be $o((n h)^{-1/2})$, the bin width must be undersmoothed relative to $h$: as $n \to \infty$, $h \to 0$, $nh \to \infty$, $n h^{5} = O(1)$, $b/h \to 0$, and $nb^{4}/h^{3} \to 0$ (e.g. $b \asymp n^{-1/2}$ when $h \asymp n^{-1/5}$), under which $\sqrt{nh}\bigl(\widehat{f}(c+) - \widehat{f}(c-) - (f(c+) - f(c-)) - \frac{h^{2}\sigma _ {K^{\ast}}^{2}}{2}(f^{\prime\prime}(c+) - f^{\prime\prime}(c-))\bigr) \xrightarrow{d} \mathrm{N}\bigl(0, R _ {K}^{\ast}(f(c+) + f(c-))\bigr)$ (McCrary (2008, Section 3.2) applies the Delta Method `Theorem 6.8` to test the log-jump $\ln f(c+) - \ln f(c-)$ with asymptotic variance $\frac{R _ {K}^{\ast}}{nh}(f(c+)^{-1} + f(c-)^{-1})$; Cattaneo, Jansson, and Ma (2020) avoid pre-binning via local quadratic smoothing of the empirical CDF). Note finally that $f(c+) = f(c-)$ is an indirect diagnostic: symmetric two-sided manipulation can preserve $f(c+) = f(c-)$ while violating `Theorem 21.1`, whereas exogenous rounding/heaping can create a spike in $f$ without endogenous sorting (McCrary (2008, Section 2.2)).

**Note.** Section 21.9 Density Discontinuity Test. Source passage: Ch_21/Ch_21.md, lines 267-267; manuscript p. 755.

**Note (references).** (1) Cattaneo, Matias D., Michael Jansson, and Xinwei Ma (2020): “Simple local polynomial density estimators,” *Journal of the American Statistical Association*, 115, 1449-1455. · [DOI 10.1080/01621459.2019.1635480](https://doi.org/10.1080/01621459.2019.1635480) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (3) McCrary, Justin (2008): “Manipulation of the running variable in the regression discontinuity design: A density test,” *Journal of Econometrics*, 142, 698-714. · [DOI 10.1016/j.jeconom.2007.05.005](https://doi.org/10.1016/j.jeconom.2007.05.005)

---

### Definition (21.10 fuzzy regression discontinuity)

**Depends on:** Definition (21.2 sharp regression discontinuity design), Definition (21.3 cut-off conditional ATE and potential outcome CEFs)

**Statement.**
The sharp regression discontinuity requires that the cut-off perfectly separates treatment from non-treatment. An alternative context is where this separation is imperfect but the conditional probability of treatment is discontinuous at the cut-off. This is called fuzzy regression discontinuity (FRD).

Again consider the potential outcomes framework, where $Y _ {0}$ and $Y _ {1}$ are the outcomes without treatment and with treatment, $\theta=Y _ {1}-Y _ {0}$ is the treatment effect, $X$ is the running variable, the conditional average treatment effect at the cutoff is $\bar{\theta}=𝔼[\theta \mid X=c]$, and $D=1$ indicates treatment. Define the conditional probability of treatment

$$
    p(x)=ℙ[D=1 \mid X=x] .
$$

and the left and right limits at the cut-off $p(c+)$ and $p(c-)$. The FRD applies when $p(c+) \neq p(c-)$.

**Note (addendum).** Mathematical completion: Because $D \in \lbrace0, 1\rbrace$ satisfies $0 \le D \le 1$, $D \in L^{\infty}(ℙ) \subset L^{1}(ℙ)$ holds automatically, so $p(X) = ℙ[D = 1 \mid X] = 𝔼[D \mid X] \in [0, 1]$ exists $ℙ$-a.s.; well-posedness of $p(c+) = \lim _ {x \downarrow c} p(x)$ and $p(c-) = \lim _ {x \uparrow c} p(x)$ requires positive $P _ {X}$-mass on every one-sided neighborhood $(c - \delta, c)$ and $(c, c + \delta)$ together with existence of both one-sided limits and the non-vanishing first-stage jump $p(c+) \ne p(c-)$. Conceptually, while this section denotes the target parameter as the full cut-off conditional ATE $\bar{\theta} = 𝔼[Y _ {1} - Y _ {0} \mid X = c]$, under heterogeneous treatment effects with endogenous compliance selection near $c$, $\bar{\theta}$ is not point-identified; instead, under local monotonicity of potential treatment $D(x)$ across $c$, the fuzzy RD Wald ratio $(m(c+) - m(c-))/(p(c+) - p(c-))$ identifies the cut-off complier Local Average Treatment Effect (LATE) $\theta _ {\mathrm{F}} = 𝔼[Y _ {1} - Y _ {0} \mid \text{complier at } X = c]$ (Hahn, Todd, and Van der Klaauw (2001, Theorem 2)), coinciding with $\bar{\theta}$ when $D$ and $\theta$ are conditionally uncorrelated near $c$ (`Theorem 21.2`).

**Note.** Section 21.10 Fuzzy Regression Discontinuity. Source passage: Ch_21/Ch_21.md, lines 271-279; manuscript p. 756.

**Note (references).** (1) Hahn, Jinyong, Petra Todd, and Wilbert van der Klaauw (2001): “Identification and estimation of treatment effects with a regression-discontinuity design,” *Econometrica*, 69, 201-209. · [DOI 10.1111/1468-0262.00183](https://doi.org/10.1111/1468-0262.00183)

---

### Theorem 21.2

**Depends on:** Definition (21.2 sharp regression discontinuity design), Definition (21.3 cut-off conditional ATE and potential outcome CEFs), Definition (21.10 fuzzy regression discontinuity)

**Regime.** fuzzy RDD with p(x) discontinuous at x = c; m_0(x) and m_1(x) continuous at x = c; D independent of theta for X near c; no sampling scheme stated (population identification)

**Delivers.** identification of the cut-off conditional ATE as the ratio (m(c+) - m(c-)) / (p(c+) - p(c-))

**Statement.**
Theorem 21.2 Suppose that $m _ {0}(x)$ and $m _ {1}(x)$ are continuous at $x=c, p(x)$ is discontinuous at $x=c$, and $D$ is independent of $\theta$ for $X$ near $c$. Then

$$
    \bar{\theta}=\frac{m(c+)-m(c-)}{p(c+)-p(c-)} . \qquad (21.6)
$$

**Proof.**
To prove the Theorem, first observe that the observed outcome is

$$
    \begin{aligned}
    Y & =Y _ {0} \mathbb{1}\lbrace D=0\rbrace+Y _ {1} \mathbb{1}\lbrace D=1\rbrace \cr
    & =Y _ {0}+\theta \mathbb{1}\lbrace D=1\rbrace .
    \end{aligned}
$$

Taking expectations conditional on $X=x$ for $x$ near $c$ we obtain

$$
    \begin{aligned}
    m(x) & =m _ {0}(x)+𝔼[\theta \mathbb{1}\lbrace D=1\rbrace \mid X=x] \cr
    & =m _ {0}(x)+\theta(x) p(x)
    \end{aligned}
$$

where the second equality uses the assumption that $\theta$ and $D$ are independent for $X$ near $c$. The left and right limits at $c$ are

$$
    \begin{aligned}
    & m(c+)=m _ {0}(c)+\bar{\theta} p(c+) \cr
    & m(c-)=m _ {0}(c)+\bar{\theta} p(c-) .
    \end{aligned}
$$

Taking the difference and re-arranging we establish the theorem.

**Note (addendum).** Mathematical completion (exact hypotheses for ATE and complete derivation of Fuzzy RD Complier LATE): (1) *Rigorizing the printed ATE proof*: Assume $Y _ {0}, Y _ {1} \in L^{1}(ℙ)$, two-sided positive support/density of $X$ on $(c - \delta _ {0}, c) \cup (c, c + \delta _ {0})$, and versions $m _ {0}, m _ {1}$ continuous at $c$. First, mere discontinuity of $p(x)$ at $c$ does not ensure $p(c\pm)$ exist or $p(c+) \ne p(c-)$ (counterexample: the removable spike $p(x) = \frac{1}{2} + \frac{1}{2}\mathbb{1}\lbrace x = c\rbrace$ is discontinuous at $c$ yet $p(c+) - p(c-) = 0$, making (21.6) undefined; oscillatory $p(x) = \frac{1}{2}(1 + \sin((x - c)^{-1}))$ lacks $p(c\pm){}$); one must assume $p(c+) = \lim _ {x \downarrow c} p(x)$ and $p(c-) = \lim _ {x \uparrow c} p(x)$ both exist with $p(c+) \ne p(c-)$. Second, marginal independence of $D$ and $\theta$ on $\lbrace\vert X - c\vert \lt \delta _ {0}\rbrace$ does not imply $𝔼[\theta\mathbb{1}\lbrace D = 1\rbrace \mid X = x] = \theta(x)p(x)$; the exact hypothesis used in the proof is local *conditional* uncorrelatedness $\mathop{\mathrm{cov}}\nolimits(\theta, D \mid X = x) = 0$ (sufficiently, $D \perp \theta \mid X = x$) for $P _ {X}$-a.e. $x \in (c - \delta _ {0}, c) \cup (c, c + \delta _ {0})$, under which $m(x) = m _ {0}(x) + \theta(x)p(x)$ holds $P _ {X}$-a.e. near $c$, continuity gives $m(c\pm) = m _ {0}(c) + \bar{\theta}p(c\pm)$, and dividing by $p(c+) - p(c-) \ne 0$ yields (21.6). (2) *Complete derivation of Complier LATE* $\theta _ {\mathrm{F}}$ *without conditional independence of* $D$ *and* $\theta$: Let $\lbrace D(x) \in \lbrace0, 1\rbrace : \vert x - c\vert \lt \delta _ {0}\rbrace$ be potential treatments with $D = D(X)$ and $Y = Y _ {0} + (Y _ {1} - Y _ {0})D(X)$. Assume: (i) *one-sided limits and local monotonicity (no defiers at* $c$): $D^{+} := \lim _ {\varepsilon \downarrow 0} D(c + \varepsilon) \in \lbrace0, 1\rbrace$ and $D^{-} := \lim _ {\varepsilon \downarrow 0} D(c - \varepsilon) \in \lbrace0, 1\rbrace$ exist a.s. with $D(c + \varepsilon) \ge D(c - \varepsilon)$ for all small ${\varepsilon \gt 0}$ a.s. (symmetrically $\le$), partitioning units at $c$ up to null sets into never-takers $𝒩 = \lbrace D^{-} = D^{+} = 0\rbrace$, always-takers $𝒜 = \lbrace D^{-} = D^{+} = 1\rbrace$, and cut-off compliers $𝒞 = \lbrace D^{-} = 0, D^{+} = 1\rbrace$ ($D^{+} - D^{-} = \mathbb{1} _ {𝒞}$ a.s., with defiers $\lbrace D^{-} = 1, D^{+} = 0\rbrace$ having conditional probability ${0}$ at $X = c$); (ii) *continuity of conditional expectations*: $\sup _ {\vert x-c\vert\lt\delta _ {0}}𝔼[\vert Y _ {0}\vert^{1+\eta} + \vert Y _ {1}\vert^{1+\eta} \mid X = x] \lt \infty$ for some ${\eta \gt 0}$ (first-moment bounds alone do not suffice), $\lim _ {\varepsilon \downarrow 0}\sup _ {\vert x-c\vert\le\varepsilon}ℙ[\vert D(c+\varepsilon)-D^{+}\vert + \vert D(c-\varepsilon)-D^{-}\vert \gt 0 \mid X = x] = 0$, and $x \mapsto ℙ[(D^{-}, D^{+}) = t \mid X = x]$ and $x \mapsto 𝔼[Y _ {d}\mathbb{1}\lbrace(D^{-}, D^{+}) = t\rbrace \mid X = x]$ are continuous at $x = c$ for $d \in \lbrace0, 1\rbrace$ and $t \in \lbrace(0, 0), (1, 1), (0, 1)\rbrace$; and (iii) *nonzero first-stage jump* $p(c+) \ne p(c-)$. For the *denominator*, conditional Dominated Convergence gives $\lim _ {\varepsilon \downarrow 0} p(c + \varepsilon) = \lim _ {\varepsilon \downarrow 0}𝔼[D(c + \varepsilon) \mid X = c + \varepsilon] = 𝔼[D^{+} \mid X = c] = ℙ[𝒜 \mid X = c] + ℙ[𝒞 \mid X = c]$ and $\lim _ {\varepsilon \downarrow 0} p(c - \varepsilon) = 𝔼[D^{-} \mid X = c] = ℙ[𝒜 \mid X = c]$, so $p(c+) - p(c-) = 𝔼[D^{+} - D^{-} \mid X = c] = ℙ[𝒞 \mid X = c] \gt 0$. For the *numerator*, conditional Hölder gives $\vert 𝔼[Y _ {d}(D(c+\varepsilon) - D^{+}) \mid X = x]\vert \le 𝔼[\vert Y _ {d}\vert^{1+\eta} \mid X = x]^{1/(1+\eta)}\thinspace ℙ[D(c+\varepsilon) \ne D^{+} \mid X = x]^{\eta/(1+\eta)} \to 0$ at $x = c + \varepsilon$ for $d \in \lbrace0, 1\rbrace$ (likewise with $c - \varepsilon$ and $D^{-}$), so with the continuity in (ii), $m(c + \varepsilon) = 𝔼[Y _ {0}(1 - D(c + \varepsilon)) + Y _ {1}D(c + \varepsilon) \mid X = c + \varepsilon] \to 𝔼[Y _ {0}(1 - D^{+}) + Y _ {1}D^{+} \mid X = c] = 𝔼[Y _ {0}\mathbb{1} _ {𝒩} + Y _ {1}\mathbb{1} _ {𝒜} + Y _ {1}\mathbb{1} _ {𝒞} \mid X = c]$ and $m(c - \varepsilon) \to 𝔼[Y _ {0}(1 - D^{-}) + Y _ {1}D^{-} \mid X = c] = 𝔼[Y _ {0}\mathbb{1} _ {𝒩} + Y _ {1}\mathbb{1} _ {𝒜} + Y _ {0}\mathbb{1} _ {𝒞} \mid X = c]$; subtracting cancels both never-taker and always-taker terms, yielding $m(c+) - m(c-) = 𝔼[(Y _ {1} - Y _ {0})(D^{+} - D^{-}) \mid X = c] = 𝔼[(Y _ {1} - Y _ {0})\mathbb{1} _ {𝒞} \mid X = c] = 𝔼[Y _ {1} - Y _ {0} \mid 𝒞, X = c]ℙ[𝒞 \mid X = c]$. Dividing numerator by denominator establishes $\theta _ {\mathrm{F}} = \frac{m(c+) - m(c-)}{p(c+) - p(c-)} = 𝔼[Y _ {1} - Y _ {0} \mid D^{+} \gt D^{-}, X = c]$ (Hahn, Todd, and Van der Klaauw (2001, Theorem 2); compare Frölich (2007, Theorem 1)).

**Note.** The proof is given in running text at the end of Section 21.10 following commentary on the theorem. Attributed to Hahn, Todd, and Van der Klaauw (2001). Section 21.10 Fuzzy Regression Discontinuity. Source passage: Ch_21/Ch_21.md, lines 288-292; proof lines 300-327; manuscript p. 756.

**Note (references).** (1) Frölich, M. (2007), "Nonparametric IV estimation of local average treatment effects with covariates", Journal of Econometrics 139(1), 35-75. · [DOI 10.1016/j.jeconom.2006.06.004](https://doi.org/10.1016/j.jeconom.2006.06.004) (2) Hahn, Jinyong, Petra Todd, and Wilbert van der Klaauw (2001): “Identification and estimation of treatment effects with a regression-discontinuity design,” *Econometrica*, 69, 201-209. · [DOI 10.1111/1468-0262.00183](https://doi.org/10.1111/1468-0262.00183)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch21/Identification.lean#L233-L296). Also: [`theorem_21_2`](../../../lean/Hansen_METRICS/Ch21/Identification.lean#L186-L231)

---

### Definition (21.11 fuzzy RDD estimator)

**Depends on:** Definition (21.4 local linear sharp RDD estimator), Definition (21.10 fuzzy regression discontinuity)

**Statement.**
As displayed in (21.2) the LL estimator of the discontinuity $m(c+)-m(c-)$ is obtained by local linear regression of $Y$ on $X$ on the two sides of the cut-off, leading to

$$
    \widehat{m}(c+)-\widehat{m}(c-)=\left[\widehat{\beta} _ {1}(c)\right] _ {1}-\left[\widehat{\beta} _ {0}(c)\right] _ {1} .
$$

Similarly, a LL estimator $\widehat{p}(c+)-\widehat{p}(c-)$ of the discontinuity $p(c+)-p(c-)$ can obtained by local linear regression of $Y$ on $D$ on the two sides of the cut-off. Dividing we obtain the estimator of the conditional ATE

$$
    \widehat{\theta}=\frac{\widehat{m}(c+)-\widehat{m}(c-)}{\widehat{p}(c+)-\widehat{p}(c-)} . \qquad (21.7)
$$

This generalizes the sharp RDD estimator, for in that case $p(c+)-p(c-)=1$.

**Referenced equations:**

$$
    \widehat{\theta}=\left[\widehat{\beta} _ {1}(c)\right] _ {1}-\left[\widehat{\beta} _ {0}(c)\right] _ {1}=\widehat{m}(c+)-\widehat{m}(c-) . \qquad (21.2)
$$

**Note (printed slip).** The description of $\widehat{p}(c+)-\widehat{p}(c-)$ prints 'local linear regression of $Y$ on $D$ on the two sides of the cut-off'; read 'local linear regression of $D$ on $X$ on the two sides of the cut-off', since $p(x)=ℙ[D=1 \mid X=x]$.

**Note (addendum).** Mathematical completion: Finite-sample well-posedness of (21.7) requires nonsingular one-sided LL Gram matrices on both sides of $c$ and a nonzero estimated first-stage jump $\widehat{\tau} _ {D} := \widehat{p}(c+) - \widehat{p}(c-) \ne 0$ (which holds w.p.a. 1 when $\tau _ {D} := p(c+) - p(c-) \ne 0$, $h \to 0$, and $nh \to \infty$, whereas local-to-zero jumps $\tau _ {D} = O((nh)^{-1/2})$ induce weak-IV bimodal/Cauchy ratio behavior as in Section 12.36). When the same kernel $K$ and bandwidth $h$ are used for $\widehat{m}$ and $\widehat{p}$, (21.7) is algebraically identical to kernel-weighted local 2SLS of $Y _ {i}$ on $D _ {i}$ instrumented by $T _ {i} := \mathbb{1}\lbrace X _ {i} \ge c\rbrace$ with controls $(1, X _ {i} - c, (X _ {i} - c)T _ {i})$ and weights $K((X _ {i} - c)/h)$ (Imbens and Lemieux (2008, Section 4.2)). Writing $\widehat{\tau} _ {Y} := \widehat{m}(c+) - \widehat{m}(c-)$, $\theta _ {\mathrm{F}} := (m(c+) - m(c-))/\tau _ {D}$, and structural error $U _ {i} := Y _ {i} - \theta _ {\mathrm{F}}D _ {i}$, the identity $\widehat{\theta} - \theta _ {\mathrm{F}} = (\widehat{\tau} _ {Y} - \theta _ {\mathrm{F}}\widehat{\tau} _ {D})/\widehat{\tau} _ {D}$ together with the bivariate boundary CLT, `Theorem 6.7`, and Delta Method (`Theorem 6.8`) under `Result (21.5 asymptotic bias and variance of sharp RDD estimator)` regularity on $(Y _ {i}, D _ {i}, X _ {i})$ yields $\sqrt{nh}(\widehat{\theta} - \theta _ {\mathrm{F}} - B _ {\mathrm{F},n}) \xrightarrow{d} \mathrm{N}\bigl(0, \frac{R _ {K}^{\ast}}{\tau _ {D}^{2}}(\frac{\sigma _ {U}^{2}(c+)}{f(c+)} + \frac{\sigma _ {U}^{2}(c-)}{f(c-)})\bigr)$, where $B _ {\mathrm{F},n} = \frac{h^{2}\sigma _ {K^{\ast}}^{2}}{2\tau _ {D}}[(m^{\prime\prime}(c+) - m^{\prime\prime}(c-)) - \theta _ {\mathrm{F}}(p^{\prime\prime}(c+) - p^{\prime\prime}(c-))]$ and $\sigma _ {U}^{2}(x) = \mathop{\mathrm{var}}\nolimits(Y - \theta _ {\mathrm{F}}D \mid X = x) = \sigma _ {Y}^{2}(x) - 2\theta _ {\mathrm{F}}\mathop{\mathrm{cov}}\nolimits(Y, D \mid X = x) + \theta _ {\mathrm{F}}^{2}p(x)(1 - p(x))$ (Hahn, Todd, and Van der Klaauw (2001, Theorem 3)). Note that Section 21.11's simplified standard error $s(\widehat{\tau} _ {Y})/\vert\widehat{\tau} _ {D}\vert$ treats $\widehat{\tau} _ {D}$ as nonrandom and omits $-2\theta _ {\mathrm{F}}\mathop{\mathrm{cov}}\nolimits(Y, D \mid X = c\pm) + \theta _ {\mathrm{F}}^{2}p(c\pm)(1 - p(c\pm))$, so it is asymptotically valid only under the null $\theta _ {\mathrm{F}} = 0$; general inference replaces $\widetilde{e} _ {i}$ in `Definition (21.5 asymptotic variance estimator and standard error for sharp RDD)` by $\widetilde{e} _ {Y,i} - \widehat{\theta}\widetilde{e} _ {D,i}$ before dividing by $\vert\widehat{\tau} _ {D}\vert$.

**Note.** Section 21.11 Estimation of FRD. Source passage: Ch_21/Ch_21.md, lines 331-343; manuscript p. 757.

**Note (references).** (1) Hahn, Jinyong, Petra Todd, and Wilbert van der Klaauw (2001): “Identification and estimation of treatment effects with a regression-discontinuity design,” *Econometrica*, 69, 201-209. · [DOI 10.1111/1468-0262.00183](https://doi.org/10.1111/1468-0262.00183) (2) Imbens, Guido W., and Thomas Lemieux (2008): “Regression discontinuity designs: A guide to practice,” *Journal of Econometrics*, 142, 615-635. · [DOI 10.1016/j.jeconom.2007.05.001](https://doi.org/10.1016/j.jeconom.2007.05.001)

---

[Previous part](part_01.md) · End of [`ch21`](../ch21.md)
