[Econometrics: records](../README.md) / [`ch28`](../ch28.md) / part 3 of 7

### Definition (28.10 Shibata FPE and GCV criteria)

**Depends on:** Definition (28.6 Mallows criterion)

**Statement.**
For the linear regression model many selection criteria have been introduced. However, many of these alternative criteria are quite similar to one another. In this section we review some of these connections. The following discussion is for the standard regression model $Y=X^{\prime} \beta+e$ with $n$ observations, $K$ estimated coefficients, and least squares variance estimator $\widehat{\sigma} _ {K}^{2}$.

Shibata (1980) proposed the criteria

$$
    \text { Shibata }=\widehat{\sigma} _ {K}^{2}\left(1+\frac{2 K}{n}\right)
$$

as an estimator of the MSFE. Recalling the Mallows criterion for regression (28.15) we see that $\text{Shibata} = C _ {p} / n$ if we replace the preliminary estimator $\widetilde{\sigma}^{2}$ with $\widehat{\sigma} _ {K}^{2}$. Thus the two are quite similar in practice.

Akaike (1969) proposed the Final Prediction Error Criteria

$$
    \mathrm{FPE}=\widehat{\sigma} _ {K}^{2}\left(\frac{1+K / n}{1-K / n}\right) .
$$

Craven and Wahba (1979) proposed Generalized Cross Validation

$$
    \mathrm{GCV}=\frac{n \widehat{\sigma} _ {K}^{2}}{(n-K)^{2}} .
$$

**Referenced equations:**

$$
    C _ {p}=n \widehat{\sigma}^{2}+2 K \widetilde{\sigma}^{2} . \qquad (28.15)
$$

**Note (addendum).** Mathematical completion: Well-posedness requires $1 \le K \lt n$ strictly (so $1 - K/n \gt 0$ in $\mathrm{FPE}$ and $(n - K)^{2} \gt 0$ in $\mathrm{GCV}$) and $\widehat{\sigma} _ {K}^{2} \gt 0$ when taking logarithms. Setting $x = K/n \in (0, 1)$, the exact algebraic remainders behind the text's first-order approximations are strictly positive: $\frac{1 + x}{1 - x} - (1 + 2x) = \frac{2x^{2}}{1 - x} \gt 0$ so $\mathrm{FPE} - \text{Shibata} = \widehat{\sigma} _ {K}^{2}\frac{2(K/n)^{2}}{1 - K/n} \gt 0$, and $(1 - x)^{-2} - (1 + 2x) = \frac{x^{2}(3 - 2x)}{(1 - x)^{2}} \gt 0$ so $n\thinspace\mathrm{GCV} - \text{Shibata} = \widehat{\sigma} _ {K}^{2}\frac{(K/n)^{2}(3 - 2K/n)}{(1 - K/n)^{2}} \gt 0$ (both criteria penalize large $K/n$ more heavily than Shibata (1980)). Likewise, $\log(1 + 2x) = 2x - 2x^{2} + O(x^{3})$ gives $n\log(\text{Shibata}) - (n\log\widehat{\sigma} _ {K}^{2} + 2K) = -2K^{2}/n + O(K^{3}/n^{2})$, which vanishes in levels iff $K^{2}/n \to 0$ (while the penalty ratio $\frac{n\log(1 + 2K/n)}{2K} \to 1$ holds whenever $K/n \to 0$). For general linear smoothers $\widehat{𝒎} = 𝑨𝒀$, Craven and Wahba (1979) define $\mathrm{GCV} = n^{-1}\widehat{𝒆}^{\prime}\widehat{𝒆}/(1 - n^{-1}\mathop{\mathrm{tr}}\nolimits(𝑨))^{2}$ (see Li and Racine (2007, Section 14.4)).

**Note.** Defines Shibata's (1980) criterion, Akaike's (1969) Final Prediction Error (FPE), and Craven and Wahba's (1979) Generalized Cross-Validation (GCV) for linear regression. Section 28.10 Many Selection Criteria are Similar. Source passage: Ch_28/Ch_28.md, lines 458-466, 476-480, 484-488; manuscript p. 881.

**Note (references).** (1) Akaike, Hirotugu (1969). “Fitting autoregressive models for prediction,” *Annals of the Institute of Statistical Mathematics*, 21, 243-247. · [DOI 10.1007/bf02532251](https://doi.org/10.1007/bf02532251) (2) Craven, Peter and Grace Wahba (1979): “Smoothing noisy data with spline functions: Estimating the correct degree of smoothing by the method of generalized cross-validation”, *Numerische Mathematik*, 31, 377-403. · [DOI 10.1007/bf01404567](https://doi.org/10.1007/bf01404567) (3) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics) (4) Shibata, Ritei (1980): “Asymptotically efficient selection of the order of the model for estimating parameters of a linear process,” *The Annals of Statistics*, 8, 147-164. · [DOI 10.1214/aos/1176344897](https://doi.org/10.1214/aos/1176344897)

---

### Result (28.10 homoskedastic approximation of cross-validation)

**Depends on:** Definition (28.2 linear regression BIC AIC and CV), Result (28.8 least squares cross-validation formula), Definition (28.10 Shibata FPE and GCV criteria)

**Regime.** Linear least squares regression with small leverage $h _ {i i}$, WLLN for sample moments, and conditional homoskedasticity $𝔼[e^2\mid X]=\sigma^2$.

**Delivers.** First-order asymptotic approximation relating leave-one-out cross-validation to $n\widehat{\sigma} _ K^2+2K\sigma^2$ and Shibata's criterion under conditional homoskedasticity.

**Statement.**
Interestingly there also is a connection between CV and the above criteria. Again using the expansion $(1-x)^{-2} \simeq 1+2 x$ we find that

$$
    \begin{aligned}
    \mathrm{CV} & =\sum _ {i=1}^{n}\left(1-h _ {i i}\right)^{-2} \widehat{e} _ {i}^{2} \cr
    & \simeq \sum _ {i=1}^{n} \widehat{e} _ {i}^{2}+\sum _ {i=1}^{n} 2 h _ {i i} \widehat{e} _ {i}^{2} \cr
    & =n \widehat{\sigma} _ {K}^{2}+2 \sum _ {i=1}^{n} X _ {i}^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} X _ {i} \widehat{e} _ {i}^{2} \cr
    & =n \widehat{\sigma} _ {K}^{2}+2 \mathop{\mathrm{tr}}\nolimits\left(\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \mkern0mu \widehat{e} _ {i}^{2}\right)\right) \cr
    & \simeq n \widehat{\sigma} _ {K}^{2}+2 \mathop{\mathrm{tr}}\nolimits\left(\left(𝔼\left[X X^{\prime}\right]\right)^{-1}\left(𝔼\left[X X^{\prime} e^{2}\right]\right)\right) \cr
    & =n \widehat{\sigma} _ {K}^{2}+2 K \sigma^{2} \cr
    & \simeq \text { Shibata. }
    \end{aligned}
$$

**Referenced equations:**

$$
    \mathrm{CV}=\sum _ {i=1}^{n} \widetilde{e} _ {i}^{2} \qquad (28.5)
$$

**Proof.**
The third-to-last line holds asymptotically by the WLLN. The following equality holds under conditional homoskedasiticity. The final approximation replaces $\sigma^{2}$ by the estimator $\widehat{\sigma} _ {K}^{2}$. This calculation shows that under the assumption of conditional homoskedasticity the CV criterion is similar to the other criteria. It differs under heteroskedasticity, however, which is one of its primary advantages.

**Note (printed slip).** The display begins from the unscaled sum $\mathrm{CV}=\sum _ {i=1}^n(1-h _ {ii})^{-2}\widehat{e} _ i^2$ of (28.5) to obtain $n\widehat{\sigma} _ K^2+2K\sigma^2$, then writes $\simeq\text{Shibata}$; since $\text{Shibata}=\widehat{\sigma} _ K^2(1+2K/n)$, read $\simeq n\cdot\text{Shibata}$ (or divide $\mathrm{CV}$ by $n$ throughout).

**Note (addendum).** Mathematical completion: Making the heuristic chain rigorous (reading $n\cdot\text{Shibata}$ on the final line per the printed-slip note) requires: (1) *Leverage expansion*: Assume $\mathop{\mathrm{rank}}\nolimits(𝑿) = K \lt n$ and $\bar{h} _ {K} := \max _ {1 \le i \le n}h _ {ii} \lt 1$. Since $0 \le (1 - h)^{-2} - (1 + 2h) = \frac{h^{2}(3 - 2h)}{(1 - h)^{2}} \le \frac{3\bar{h} _ {K}}{(1 - \bar{h} _ {K})^{2}}h$ for $h \in [0, \bar{h} _ {K}]$, we have $0 \le \sum _ {i=1}^{n}(1 - h _ {ii})^{-2}\widehat{e} _ {i}^{2} - (n\widehat{\sigma} _ {K}^{2} + 2\sum _ {i=1}^{n}h _ {ii}\widehat{e} _ {i}^{2}) \le \frac{3\bar{h} _ {K}}{(1 - \bar{h} _ {K})^{2}}\sum _ {i=1}^{n}h _ {ii}\widehat{e} _ {i}^{2}$, which is $o _ {p}(1)$ for fixed $K$ whenever $\bar{h} _ {K} \xrightarrow{p} 0$ and $\sum _ {i=1}^{n}h _ {ii}\widehat{e} _ {i}^{2} = O _ {p}(1)$. (2) *Asymptotic penalty under general heteroskedasticity vs homoskedasticity*: Assuming i.i.d. $(Y _ {i}, X _ {i})$ with $Y _ {i} = X _ {i}^{\prime}\beta + e _ {i}$ ($𝔼[X _ {i}e _ {i}] = 0$), $𝑸 _ {XX} := 𝔼[X _ {i}X _ {i}^{\prime}] \gt 0$, and $𝔼\Vert X _ {i}\Vert^{4} \lt \infty, 𝔼[e _ {i}^{4}] \lt \infty$, `Theorem 7.1` gives $(n^{-1}𝑿^{\prime}𝑿)^{-1} \xrightarrow{p} 𝑸 _ {XX}^{-1}$, `Theorem 7.17` (with $r = 2$) gives $\bar{h} _ {K} \xrightarrow{p} 0$, and `Theorem 7.6` gives $n^{-1}\sum _ {i=1}^{n}X _ {i}X _ {i}^{\prime}\widehat{e} _ {i}^{2} \xrightarrow{p} \boldsymbol{\Omega} := 𝔼[X _ {i}X _ {i}^{\prime}e _ {i}^{2}]$, so $2\sum _ {i=1}^{n}h _ {ii}\widehat{e} _ {i}^{2} \xrightarrow{p} 2\mathop{\mathrm{tr}}\nolimits(𝑸 _ {XX}^{-1}\boldsymbol{\Omega})$—showing that leave-one-out CV automatically estimates the heteroskedasticity-robust Takeuchi/Andrews penalty $2\mathop{\mathrm{tr}}\nolimits(𝑸 _ {XX}^{-1}\boldsymbol{\Omega})$ without specifying $𝔼[e _ {i}^{2} \mid X _ {i}]$ (Andrews (1991c, Theorem 1)). Only when conditional homoskedasticity $𝔼[e _ {i}^{2} \mid X _ {i}] = \sigma^{2}$ holds does $\boldsymbol{\Omega} = \sigma^{2}𝑸 _ {XX}$ collapse $2\mathop{\mathrm{tr}}\nolimits(𝑸 _ {XX}^{-1}\boldsymbol{\Omega})$ to $2K\sigma^{2} = 2K\widehat{\sigma} _ {K}^{2} + o _ {p}(1)$.

**Note.** The paragraph following the display justifies the last three steps via the WLLN, conditional homoskedasticity, and plug-in variance estimation. Section 28.10 Many Selection Criteria are Similar. Source passage: Ch_28/Ch_28.md, lines 498-510; proof lines 512-512; manuscript p. 882.

**Note (references).** (1) Andrews, Donald W. K. (1991c): “Asymptotic optimality of generalized $C _ L$, cross-validation, and generalized cross-validation in regression with heteroskedastic errors,” *Journal of Econometrics*, 47, 359-377. · [DOI 10.1016/0304-4076(91)90107-o](https://doi.org/10.1016/0304-4076%2891%2990107-o)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch28/CrossValidationAsymptotics.lean#L271-L395). Also: [`result_28_10_homoskedastic_approximation_cross_validation_projection`](../../../lean/Hansen_METRICS/Ch28/CrossValidationAsymptotics.lean#L398-L439), [`result_28_10_homoskedastic_approximation_cross_validation`](../../../lean/Hansen_METRICS/Ch28/CrossValidationAsymptotics.lean#L126-L267)

---

### Result (28.11 AIC and BIC selection via likelihood ratio statistic)

**Depends on:** Definition (28.2 likelihood BIC and AIC)

**Regime.** Deterministic algebraic comparison of two nested parametric models $ℳ _ 1 \subset ℳ _ 2$ with $K _ 1 \lt K _ 2$ parameters and $r=K _ 2-K _ 1$.

**Delivers.** Threshold rules showing AIC selects the smaller model when $\mathrm{LR}\lt2r$ ($F\lt2$, or $\vert t\vert\lt\sqrt{2}\approx 1.41$ when $r=1$) and BIC selects the smaller model when $\mathrm{LR}\lt r\log(n)$ ($F\lt\log(n){}$).

**Statement.**
Since the AIC and BIC are penalized log-likelihoods, AIC and BIC selection are related to likelihood ratio testing. Suppose we have two nested models $ℳ _ {1}$ and $ℳ _ {2}$ with log-likelihoods $\ell _ {1 n}\left(\widehat{\theta} _ {1}\right)$ and $\ell _ {2 n}\left(\widehat{\theta} _ {2}\right)$ and $K _ {1}\lt K _ {2}$ estimated parameters. AIC selects $ℳ _ {1}$ if $\mathop{\mathrm{AIC}}\nolimits\left(K _ {1}\right)\lt\mathop{\mathrm{AIC}}\nolimits\left(K _ {2}\right)$ which occurs when

$$
    \mathop{\mathrm{LR}}\nolimits=2\left(\ell _ {2 n}\left(\widehat{\theta} _ {2}\right)-\ell _ {1 n}\left(\widehat{\theta} _ {1}\right)\right)\lt2 r
$$

where $r=K _ {2}-K _ {1}$. Thus AIC selection is similar to selection by likelihood ratio testing with a different critical value. Rather than using a critical value from the chi-square distribution the "critical value" is ${2} r$. This is not to say that AIC selection is testing (it is not). But rather that there is a similar structure in the decision.

There are two useful practical implications. One is that when test statistics are reported in their $F$ form (which divide by the difference in coefficients $r$ ) then the AIC "critical value" is 2. The AIC selects the restricted (smaller) model if $F\lt2$. It selects the unrestricted (larger) model if $F\gt2$.

Another useful implication is in the case of considering a single coefficient (when $r=1$ ). AIC selects the coefficient (the larger model) if $\mathrm{LR}\gt2$. In contrast a 5\% significance test "selects" the larger model (rejects the smaller) if $\mathrm{LR}\gt3.84$. Thus AIC is more generous in terms of selecting larger models. An equivalent way of seeing this is that AIC selects the coefficient if the t-ratio exceeds 1.41 while the 5\% significance test selects if the t-ratio exceeds 1.96.

Similar comments apply to BIC selection though the effective critical values are different. For comparing models with coefficients $K _ {1}\lt K _ {2}$ the BIC selects $ℳ _ {1}$ if $\mathrm{LR}\lt\log (n) r$. The "critical value" for an $F$ statistic is $\log (n)$. Hence BIC selection becomes stricter as sample sizes increase.

**Referenced equations:**

$$
    \mathrm{BIC}=-2 \ell _ {n}(\widehat{\theta})+K \log (n) . \qquad (28.6)
$$

$$
    \mathrm{AIC}=-2 \ell _ {n}(\widehat{\theta})+2 K . \qquad (28.7)
$$

**Proof.**

$$
    \left.-2 \ell _ {1 n}\left(\widehat{\theta} _ {1}\right)+2 K _ {1}\lt-2 \ell _ {2 n}\left(\widehat{\theta} _ {2}\right)\right)+2 K _ {2}
$$

**Note (addendum).** Mathematical completion: For nested models $ℳ _ {1} \subset ℳ _ {2}$ ($\Theta _ {1} \subset \Theta _ {2}$, $r = K _ {2} - K _ {1} \ge 1$, $n \ge 1$) with finite maximized log-likelihoods, $\Theta _ {1} \subset \Theta _ {2}$ implies $\ell _ {2n}(\widehat{\theta} _ {2}) \ge \ell _ {1n}(\widehat{\theta} _ {1})$ so $\mathrm{LR} \ge 0$, and the threshold rules $\mathrm{AIC}(K _ {1}) \lt \mathrm{AIC}(K _ {2}) \iff \mathrm{LR} \lt 2r$ and $\mathrm{BIC}(K _ {1}) \lt \mathrm{BIC}(K _ {2}) \iff \mathrm{LR} \lt r\log(n)$ hold identically (with BIC stricter than AIC iff $\log(n) \gt 2 \iff n \ge 8$). Note, however, that the $F$-statistic and $t$-ratio translations ($F \lt 2$, $\vert t\vert \lt \sqrt{2} \approx 1.4142$ for AIC; $F \lt \log(n)$ for BIC) are *asymptotic* rather than exact in unknown-variance normal linear regression (28.3)–(28.4): with $k _ {2}$ regressors in $ℳ _ {2}$ ($n \gt k _ {2}$), $\mathrm{LR} = n\log(\widehat{\sigma} _ {1}^{2}/\widehat{\sigma} _ {2}^{2}) = n\log(1 + \frac{rF}{n - k _ {2}})$, so $\mathrm{LR} \lt 2r \iff F \lt \frac{n - k _ {2}}{r}(e^{2r/n} - 1) = 2(1 - \frac{k _ {2} - r}{n}) + O(n^{-2})$, converging to $F \lt 2$ (and $\vert t\vert = \sqrt{F} \lt \sqrt{2}$, whose two-sided standard normal $p$-value is $2(1 - \Phi(\sqrt{2})) \approx 0.1573$, compared with $2(1 - \Phi(1.96)) \approx 0.05$) as $n \to \infty$.

**Note.** The intermediate inequality $-2\ell _ {1n}(\widehat{\theta} _ 1)+2K _ 1\lt-2\ell _ {2n}(\widehat{\theta} _ 2)+2K _ 2$ rearranges directly to $\mathrm{LR}\lt2(K _ 2-K _ 1)$. Section 28.11 Relation with Likelihood Ratio Testing. Source passage: Ch_28/Ch_28.md, lines 516-516, 524-534; proof lines 518-520; manuscript p. 882.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch28/Criteria.lean#L33-L44)

---

### Definition (28.12 true models and model selection rule)

**Depends on:** none

**Statement.**
When a model is a parametric density or distribution $f(y, \theta)$ with $\theta \in \Theta$ (as in likelihood estimation) then the model is true if there is some $\theta _ {0} \in \Theta$ such that $f\left(y, \theta _ {0}\right)$ equals the true density or distribution. Notice that it is important in this context both that the function class $f(y, \theta)$ and parameter space $\Theta$ are appropriately defined.

In a semiparametric conditional moment condition model which states $𝔼[g(Y, X, \theta) \mid X]=0$ with $\theta \in \Theta$ then the model is true if there is some $\theta _ {0} \in \Theta$ such that $𝔼\left[g\left(Y, X, \theta _ {0}\right) \mid X\right]=0$. This includes the regression model $Y=m(X, \theta)+e$ with $𝔼[e \mid X]=0$ where the model is true if there is some $\theta _ {0} \in \Theta$ such that $m\left(X, \theta _ {0}\right)=𝔼[Y \mid X]$. It also includes the homoskedastic regression model which adds the requirement that $𝔼\left[e^{2} \mid X\right]=\sigma^{2}$ is a constant.

In a semiparametric unconditional moment condition model $𝔼[g(Y, X, \theta)]=0$ then the model is true if there is some $\theta _ {0} \in \Theta$ such that $𝔼\left[g\left(Y, X, \theta _ {0}\right)\right]=0$. A subtle issue here is that when the model is just identified and $\Theta$ is unrestricted then this condition typically holds and so the model is typically true. This includes least squares regression interpreted as a projection and just-identified instrumental variables regression.

In a nonparametric model such as $Y \sim f \in ℱ$ where $ℱ$ is some function class (such as second-order differentiable densities) then the model is true if the true density is a member of the function class $ℱ$.

In general, given a set of models $\overline{ℳ}=\left\lbrace ℳ _ {1}, \ldots, ℳ _ {M}\right\rbrace$ a subset $\overline{ℳ}^{\ast}$ are true models (as described above) while the remainder are not true models.

A model selection rule $\widehat{ℳ}$ selects one model from the set $\overline{ℳ}$. We say a method is consistent if it asymptotically selects a true model.

**Note (addendum).** Mathematical completion: Measure-theoretically, for parametric models dominated by $\mu$, $ℳ _ {m}$ is true iff $\exists \theta _ {0} \in \Theta _ {m}$ such that $f _ {m}(\cdot, \theta _ {0}) = g _ {0}(\cdot)$ $\mu$-almost everywhere ($P _ {m,\theta _ {0}} = P _ {0}$); for conditional moment models, iff $\exists \theta _ {0} \in \Theta _ {m}$ such that $𝔼[g(Y, X, \theta _ {0}) \mid X] = 0$ $P _ {X}$-almost surely. A model selection rule $\widehat{ℳ} = \widehat{ℳ} _ {n}(Y _ {1}, \dots, Y _ {n}) : 𝒴^{n} \to \overline{ℳ}$ is a Borel-measurable selector into the finite discrete set $\overline{ℳ}$ (equipped with a deterministic tie-breaking convention when criteria tie); note that $\overline{ℳ}^{\ast}$ may be empty when every candidate model in $\overline{ℳ}$ is misspecified.

**Note.** Defines when parametric likelihood, conditional/unconditional moment, and nonparametric models are true, and introduces the candidate model set $\overline{ℳ}$, true model subset $\overline{ℳ}^\ast$, and model selection rule $\widehat{ℳ}$. Section 28.12 Consistent Selection. Source passage: Ch_28/Ch_28.md, lines 542-548, 554-556; manuscript p. 883.

---

### Definition 28.1

**Depends on:** Definition (28.12 true models and model selection rule)

**Statement.**
**Definition 28.1** A model selection rule is **model selection consistent** if $ℙ\left[\widehat{ℳ} \in \overline{ℳ}^{\ast}\right] \rightarrow 1$ as $n \rightarrow \infty$.

**Note (addendum).** Mathematical completion: Model selection consistency $ℙ[\widehat{ℳ} _ {n} \in \overline{ℳ}^{\ast}] \to 1$ implicitly requires $\overline{ℳ}^{\ast} \ne \varnothing$ (at least one true model belongs to the finite candidate set $\overline{ℳ}$; if $\overline{ℳ}^{\ast} = \varnothing$, then $ℙ[\widehat{ℳ} _ {n} \in \overline{ℳ}^{\ast}] = 0$ for all $n$, which is the universal-misspecification regime analyzed instead via prediction risk in `Theorem 28.9`).

**Note.** Section 28.12 Consistent Selection. Source passage: Ch_28/Ch_28.md, lines 558-558; manuscript p. 883.

---

### Definition (28.12 information criterion class)

**Depends on:** Definition (28.2 likelihood BIC and AIC)

**Statement.**
A broad class of model selection methods satisfy this definition of consistency. To see this consider the class of information criteria

$$
    \mathrm{IC}=-2 \ell _ {n}(\widehat{\theta})+c(n, K) .
$$

This includes AIC $(c=2 K)$, BIC $(c=K \log (n))$, and testing-based selection $(c$ equals a fixed quantile of the $\chi _ {K}^{2}$ distribution).

**Referenced equations:**

$$
    \mathrm{BIC}=-2 \ell _ {n}(\widehat{\theta})+K \log (n) . \qquad (28.6)
$$

$$
    \mathrm{AIC}=-2 \ell _ {n}(\widehat{\theta})+2 K . \qquad (28.7)
$$

**Note (addendum).** Mathematical completion: Here $c : ℕ \times ℕ \to ℝ$ is a deterministic penalty sequence depending on sample size $n$ and parameter dimension $K$. Note a structural subtlety regarding "testing-based selection ($c$ equals a fixed quantile of the $\chi _ {K}^{2}$ distribution)": pairwise likelihood-ratio testing at fixed level $\alpha \in (0, 1)$ between nested models $ℳ _ {1} \subset ℳ _ {2}$ uses threshold $q _ {1-\alpha}(\chi _ {K _ {2} - K _ {1}}^{2})$, which coincides with minimizing an additive criterion $-2\ell _ {n}(\widehat{\theta} _ {K}) + c(n, K)$ across three or more dimensions only if $c(n, K)$ is affine in $K$ (since $q _ {1-\alpha}(\chi _ {r _ {1} + r _ {2}}^{2}) \ne q _ {1-\alpha}(\chi _ {r _ {1}}^{2}) + q _ {1-\alpha}(\chi _ {r _ {2}}^{2})$ in general); nevertheless, setting $c(n, K) = q _ {1-\alpha}(\chi _ {K}^{2})$ directly defines a valid member of this IC class satisfying $c(n, K) = O(1)$ as $n \to \infty$.

**Note.** Defines the general penalized log-likelihood class $\mathrm{IC}=-2\ell _ n(\widehat{\theta})+c(n,K)$ encompassing AIC, BIC, and fixed-level likelihood-ratio testing. Section 28.12 Consistent Selection. Source passage: Ch_28/Ch_28.md, lines 562-568; manuscript p. 883-884.

---

### Theorem 28.6

**Depends on:** Definition (28.12 true models and model selection rule), Definition 28.1, Definition (28.12 information criterion class)

**Regime.** Finite candidate set $\overline{ℳ}$ containing at least one true model ($\overline{ℳ}^\ast\neq\varnothing$), standard MLE regularity conditions under which $\mathrm{LR}$ between a false model and a true model diverges at rate $n$, and penalty $c(n,K)=o(n)$ as $n\to\infty$.

**Delivers.** Model selection consistency $ℙ[\widehat{ℳ}\in\overline{ℳ}^\ast]\to 1$.

**Statement.**
**Theorem 28.6** Under standard regularity conditions for maximum likelihood estimation, selection based on IC is model selection consistent if $c(n, K)=o(n)$ as $n \rightarrow \infty$.

**Proof.**
Take any two models $ℳ _ {1}$ and $ℳ _ {2}$ where $ℳ _ {1} \notin \overline{ℳ}^{\ast}$ and $ℳ _ {2} \in \overline{ℳ}^{\ast}$. Let their information criteria be written as

$$
    \begin{aligned}
    & \mathrm{IC} _ {1}=-2 \ell _ {1}\left(\widehat{\theta} _ {1}\right)+c\left(n, K _ {1}\right) \cr
    & \mathrm{IC} _ {2}=-2 \ell _ {2}\left(\widehat{\theta} _ {2}\right)+c\left(n, K _ {2}\right) .
    \end{aligned}
$$

Model $ℳ _ {1}$ is selected over $ℳ _ {2}$ if

$$
    \mathrm{LR}\lt c\left(n, K _ {2}\right)-c\left(n, K _ {1}\right)
$$

where $\mathrm{LR}=2\left(\ell _ {2}\left(\widehat{\theta} _ {2}\right)-\ell\left(\widehat{\theta} _ {1}\right)\right)$ is the likelihood ratio statistic for testing $ℳ _ {1}$ against $ℳ _ {2}$. Since we have assumed that $ℳ _ {1}$ is not a true model while $ℳ _ {2}$ is true, then LR diverges to $+\infty$ at rate $n$. This means that
for any $\alpha\gt0, n^{-1+\alpha} \mathop{\mathrm{LR}}\nolimits \xrightarrow[p]{ }+\infty$. Furthermore, the assumptions imply $n^{-1+\alpha}\left(c\left(n, K _ {1}\right)-c\left(n, K _ {2}\right)\right) \longrightarrow 0$. Fix ${\epsilon\gt0}$. There is an $n$ sufficiently large such that $n^{-1+\alpha}\left(c\left(n, K _ {1}\right)-c\left(n, K _ {2}\right)\right)\lt\epsilon$. Thus

$$
    \begin{aligned}
    ℙ\left[\widehat{ℳ}=ℳ _ {1}\right] & \leq ℙ\left[n^{-1+\alpha} \mathop{\mathrm{LR}}\nolimits\lt n^{-1+\alpha}\left(c\left(n, K _ {2}\right)-c\left(n, K _ {1}\right)\right)\right] \cr
    & \leq ℙ[\mathrm{LR}\lt\epsilon] \rightarrow 0 .
    \end{aligned}
$$

Since this holds for any $ℳ _ {1} \notin \overline{ℳ}^{\ast}$ we deduce that the selected model is in $\overline{ℳ}^{\ast}$ with probability approaching one. This means that the selection criterion is model selection consistent as claimed.

**Note (printed slip).** In the proof, $\mathrm{LR}=2(\ell _ 2(\widehat{\theta} _ 2)-\ell(\widehat{\theta} _ 1))$ omits the subscript ${1}$ on $\ell _ 1(\widehat{\theta} _ 1)$; the penalty step writes $n^{-1+\alpha}(c(n,K _ 1)-c(n,K _ 2))\to 0$ with $K _ 1,K _ 2$ reversed relative to $c(n,K _ 2)-c(n,K _ 1)$ (and for a general $c(n,K)=o(n)$ one must take $\alpha=0$, i.e. $n^{-1}(c(n,K _ 2)-c(n,K _ 1))\to 0$, since $n^{-1+\alpha}c(n,K)$ need not vanish for ${\alpha\gt0}$); and the second line of the probability bound prints $\leq ℙ[\mathrm{LR}\lt\epsilon]$ instead of $\leq ℙ[n^{-1}\mathrm{LR}\lt\epsilon]$ (or $\leq ℙ[n^{-1+\alpha}\mathrm{LR}\lt\epsilon]$, since $\lbrace n^{-1+\alpha}\mathrm{LR}\lt\epsilon\rbrace$ is not contained in $\lbrace\mathrm{LR}\lt\epsilon\rbrace$ for $\alpha\in[0,1)$ and $n\gt1$).

**Note (addendum).** Mathematical completion (exact hypotheses, counterexample on open $\Theta$, and repaired proof): Assume i.i.d. observations from true law $P _ {0}$ with density $g _ {0}$ ($𝔼 _ {0}\vert\log g _ {0}(Y _ {1})\vert \lt \infty$), a *fixed finite* candidate set $\overline{ℳ} = \lbrace ℳ _ {1}, \dots, ℳ _ {M}\rbrace$ with $\overline{ℳ}^{\ast} \ne \varnothing$, uniform LLNs $\sup _ {\theta _ {m} \in \Theta _ {m}}\vert n^{-1}\ell _ {m,n}(\theta _ {m}) - 𝔼 _ {0}[\log f _ {m}(Y _ {1}, \theta _ {m})]\vert \xrightarrow{p} 0$ (`Theorem 22.2`), and a *strict KLIC separation* $\delta _ {1} := 𝔼 _ {0}[\log g _ {0}(Y _ {1})] - \sup _ {\theta _ {1} \in \Theta _ {1}}𝔼 _ {0}[\log f _ {1}(Y _ {1}, \theta _ {1})] \gt 0$ for every false model $ℳ _ {1} \notin \overline{ℳ}^{\ast}$ (automatic when $\Theta _ {1}$ is compact and $\theta _ {1} \mapsto 𝔼 _ {0}[\log f _ {1}(Y _ {1}, \theta _ {1})]$ is continuous, by `hansen_2022_probabilitystatistics :: Theorem 10.2`, but *false* on non-closed parameter spaces: if $Y _ {i} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(0, 1)$, $ℳ _ {1} = \lbrace\mathrm{N}(\theta _ {1}, 1) : \theta _ {1} \in (0, \infty)\rbrace$ has $0 \notin \Theta _ {1}$ so $ℳ _ {1} \notin \overline{ℳ}^{\ast}$, yet $\delta _ {1} = 0$, and against $ℳ _ {2} = \lbrace\mathrm{N}(\theta _ {2}, \sigma^{2}) : \theta _ {2} \in ℝ, \sigma^{2} \gt 0\rbrace$ ($K _ {2} = 2 \gt K _ {1} = 1$) the likelihood ratio built from the sup-likelihood over $ℳ _ {1}$ (the MLE on the open $\Theta _ {1}$ does not exist when $\overline{Y} \le 0$) satisfies $\mathrm{LR} \xrightarrow{d} Z _ {2}^{2} + (Z _ {1}^{-})^{2}$ with independent $Z _ {1}, Z _ {2} \sim \mathrm{N}(0, 1)$ and $Z _ {1}^{-} = \max(-Z _ {1}, 0)$, so AIC gives $\liminf _ {n}ℙ[\widehat{ℳ} = ℳ _ {1}] \ge \frac{1}{2}ℙ[\chi _ {1}^{2} \lt 2] \gt 0$, and BIC (any penalty with $c(n, 2) - c(n, 1) \to \infty$) selects $ℳ _ {1}$ with probability tending to 1, although $ℳ _ {1}$ does not contain the truth). To repair the printed proof's ${\alpha \gt 0}$ slip (note $c(n, K) = n/\log n = o(n)$ has $n^{-1+\alpha}c(n, K) \to +\infty$ for all ${\alpha \gt 0}$!), set $\alpha = 0$: fix $ℳ _ {2} \in \overline{ℳ}^{\ast}$ ($\theta _ {2,0} \in \Theta _ {2}$ with $f _ {2}(\cdot, \theta _ {2,0}) = g _ {0}$ a.e.) and any $ℳ _ {1} \notin \overline{ℳ}^{\ast}$. Then $n^{-1}\ell _ {2,n}(\widehat{\theta} _ {2}) \ge n^{-1}\ell _ {2,n}(\theta _ {2,0}) \xrightarrow{p} 𝔼 _ {0}[\log g _ {0}(Y _ {1})]$ while $n^{-1}\ell _ {1,n}(\widehat{\theta} _ {1}) \xrightarrow{p} 𝔼 _ {0}[\log g _ {0}(Y _ {1})] - \delta _ {1}$, so $n^{-1}\mathrm{LR} := 2n^{-1}(\ell _ {2,n}(\widehat{\theta} _ {2}) - \ell _ {1,n}(\widehat{\theta} _ {1})) \ge 2\delta _ {1} + o _ {p}(1)$. Since $c(n, K) = o(n)$ implies $n^{-1}(c(n, K _ {2}) - c(n, K _ {1})) \lt \delta _ {1}$ for all large $n$, $ℙ[\widehat{ℳ} = ℳ _ {1}] \le ℙ[\mathrm{IC} _ {1} \le \mathrm{IC} _ {2}] = ℙ[n^{-1}\mathrm{LR} \le n^{-1}(c(n, K _ {2}) - c(n, K _ {1}))] \le ℙ[n^{-1}\mathrm{LR} \lt \delta _ {1}] \to 0$. Summing over the finite set $\overline{ℳ} \setminus \overline{ℳ}^{\ast}$ yields $ℙ[\widehat{ℳ} \notin \overline{ℳ}^{\ast}] \le \sum _ {ℳ _ {1} \notin \overline{ℳ}^{\ast}}ℙ[\widehat{ℳ} = ℳ _ {1}] \to 0$.

**Note.** Section 28.12 Consistent Selection. Source passage: Ch_28/Ch_28.md, lines 570-570; proof lines 1703-1728; manuscript p. 884.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Partial Lean 4 proof](../../../lean/Hansen_METRICS/Ch28/ModelSelection.lean#L85-L212). Proved: the result, given the limits of the normalized maximized likelihoods of the models. Not proved: that standard regularity conditions give these limits.

---

### Definition 28.2

**Depends on:** Definition (28.12 true models and model selection rule)

**Statement.**
**Definition 28.2** A model selection rule **asymptotically over-selects** if there are models $ℳ _ {1} \subset ℳ _ {2}$ such that $\liminf _ {n \rightarrow \infty} ℙ\left[\widehat{ℳ}=ℳ _ {2} \mid ℳ _ {1}\right]\gt0$.

**Note (addendum).** Mathematical completion: In frequentist terms, $ℳ _ {1} \subset ℳ _ {2}$ denotes strict nesting ($ℳ _ {1} \subsetneq ℳ _ {2}$ with $K _ {1} \lt K _ {2}$), and $ℙ[\widehat{ℳ} = ℳ _ {2} \mid ℳ _ {1}]$ denotes $P _ {\theta _ {1,0}}[\widehat{ℳ} = ℳ _ {2}]$ evaluated under a fixed true data-generating parameter $\theta _ {1,0}$ belonging to the smaller model $ℳ _ {1}$ (not conditional probability given an event).

**Note.** Section 28.12 Consistent Selection. Source passage: Ch_28/Ch_28.md, lines 578-578; manuscript p. 884.

---

### Theorem 28.7

**Depends on:** Definition (28.12 true models and model selection rule), Definition 28.2, Definition (28.12 information criterion class), Theorem 28.6

**Regime.** Nested true models $ℳ _ 1 \subset ℳ _ 2$ in $\overline{ℳ}^\ast$ with $K _ 1 \lt K _ 2$, standard MLE regularity conditions so $\mathrm{LR}\xrightarrow{d}\chi _ {K _ 2-K _ 1}^2$ under $ℳ _ 1$, and bounded penalty $c(n,K)=O(1)$ as $n\to\infty$.

**Delivers.** Asymptotic over-selection $\liminf _ {n\to\infty}ℙ[\widehat{ℳ}=ℳ _ 2\mid ℳ _ 1]\gt0$ when comparing $ℳ _ 1$ and $ℳ _ 2$.

**Statement.**
**Theorem 28.7** Under standard regularity conditions for maximum likelihood estimation, selection based on IC asymptotically over-selects if $c(n, K)=O(1)$ as $n \rightarrow \infty$.

**Proof.**
Take the setting as described in the proof of Theorem 28.6 but now assume $ℳ _ {1} \subset$ $ℳ _ {2}$ and $ℳ _ {1}, ℳ _ {2} \in \overline{ℳ}^{\ast}$. The likelihood ratio statistic satisfies $\mathrm{LR} \xrightarrow[d]{ } \chi _ {r}^{2}$ where $r=K _ {2}-K _ {1}$. Let

$$
    B=\limsup _ {n \rightarrow \infty}\left(c\left(n, K _ {1}\right)-c\left(n, K _ {2}\right)\right)\lt\infty .
$$

Letting $F _ {r}(u)$ denote the $\chi _ {r}^{2}$ distribution function

$$
    \begin{aligned}
    ℙ\left[\widehat{ℳ}=ℳ _ {2}\right] & =ℙ\left[\mathop{\mathrm{LR}}\nolimits\gt\left(c\left(n, K _ {2}\right)-c\left(n, K _ {1}\right)\right)\right] \cr
    & \geq ℙ[\mathop{\mathrm{LR}}\nolimits\gt B] \cr
    & \rightarrow ℙ\left[\chi _ {r}^{2}\gt B\right]=1-F _ {r}(B)\gt0
    \end{aligned}
$$

because $\chi _ {r}^{2}$ has support over the positive real line and $B\lt\infty$. This shows that the selection criterion asymptotically over-selects with positive probability.

**Note (printed slip).** The proof defines $B=\limsup _ {n\to\infty}(c(n,K _ 1)-c(n,K _ 2))$ and then writes $ℙ[\mathrm{LR}\gt(c(n,K _ 2)-c(n,K _ 1))]\geq ℙ[\mathrm{LR}\gt B]$; the indices $K _ 1$ and $K _ 2$ in $B$ are reversed relative to $c(n,K _ 2)-c(n,K _ 1)$ (read $B=\sup _ n(c(n,K _ 2)-c(n,K _ 1))$, which is finite since $c(n,K)=O(1){}$).

**Note (addendum).** Mathematical completion (repairing the index-reversal and multi-model gaps): Assume $\overline{ℳ}$ is finite, $c(n, K) = O(1)$ as $n \to \infty$ for each $K$, and $\overline{ℳ}$ contains at least one strictly nested pair of models. First, for a two-model candidate set $\overline{ℳ} = \lbrace ℳ _ {1}, ℳ _ {2}\rbrace$ with $ℳ _ {1} \subsetneq ℳ _ {2}$ ($r = K _ {2} - K _ {1} \ge 1$) and true parameter $\theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta _ {1})$ under standard Wilks MLE regularity (`hansen_2022_probabilitystatistics :: Theorem 13.6`; van der Vaart (1998, Theorem 16.7)), $\mathrm{LR} _ {2,1} := 2(\ell _ {2,n}(\widehat{\theta} _ {2}) - \ell _ {1,n}(\widehat{\theta} _ {1})) \xrightarrow{d} \chi _ {r}^{2}$. Setting $B := \limsup _ {n\to\infty}(c(n, K _ {2}) - c(n, K _ {1})) \lt \infty$ (correcting the reversed indices in the printed proof), for any ${\eta \gt 0}$ we have $c(n, K _ {2}) - c(n, K _ {1}) \le B + \eta$ eventually, so Portmanteau / continuity of $F _ {r}$ gives $\liminf _ {n\to\infty} P _ {\theta _ {0}}[\widehat{ℳ} = ℳ _ {2}] \ge \lim _ {n\to\infty} P _ {\theta _ {0}}[\mathrm{LR} _ {2,1} \gt B + \eta] = 1 - F _ {r}(B + \eta)$, and letting ${\eta \downarrow 0}$ yields $\liminf _ {n\to\infty} P _ {\theta _ {0}}[\widehat{ℳ} = ℳ _ {2}] \ge 1 - F _ {r}(B) \gt 0$ (equal to $ℙ[\chi _ {r}^{2} \gt 2r] \gt 0$ for AIC). Second, when $\vert\overline{ℳ}\vert \gt 2$ (where $\lbrace\widehat{ℳ} = ℳ _ {2}\rbrace$ is strictly smaller than $\lbrace\mathrm{IC} _ {2} \lt \mathrm{IC} _ {1}\rbrace$), suppose $\overline{ℳ}^{\ast}$ under $\theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta _ {1})$ has a maximal encompassing model $ℳ _ {m}$ strictly nesting every other $ℳ _ {j} \in \overline{ℳ}^{\ast} \setminus \lbrace ℳ _ {m}\rbrace$ ($K _ {m} \gt K _ {j}$). Since $c(n, K) = O(1) \implies c(n, K) = o(n)$, `Theorem 28.6` gives $P _ {\theta _ {0}}[\widehat{ℳ} \notin \overline{ℳ}^{\ast}] \to 0$. In the orthonormalized Fisher-information basis at $\theta _ {0}$, jointly across $j \in \overline{ℳ}^{\ast} \setminus \lbrace ℳ _ {m}\rbrace$, $\mathrm{LR} _ {m,j} \xrightarrow{d} \Vert(𝑰 _ {K _ {m}} - \boldsymbol{\Pi} _ {j})Z\Vert^{2}$ where $Z \sim \mathrm{N}(0, 𝑰 _ {K _ {m}})$ and each $\mathop{\mathrm{col}}\nolimits(\boldsymbol{\Pi} _ {j})$ is a proper subspace ($\dim = K _ {j} \lt K _ {m}$). Choosing a unit vector $u \notin \bigcup _ {j \ne m}\mathop{\mathrm{col}}\nolimits(\boldsymbol{\Pi} _ {j})$ and $C^{\ast} \gt \sup _ {n \ge 1}\max _ {j \ne m}(c(n, K _ {m}) - c(n, K _ {j})) \lt \infty$, the open cone neighborhood of $\sqrt{2C^{\ast}/\min _ {j}\Vert(𝑰 _ {K _ {m}} - \boldsymbol{\Pi} _ {j})u\Vert^{2}}\thinspace u$ has strictly positive Gaussian measure on which $\Vert(𝑰 _ {K _ {m}} - \boldsymbol{\Pi} _ {j})Z\Vert^{2} \gt C^{\ast}$ simultaneously for all $j \ne m$, proving $\liminf _ {n\to\infty} P _ {\theta _ {0}}[\widehat{ℳ} = ℳ _ {m}] \gt 0$ even if $c(n, K)$ oscillates boundedly with $n$ (cf. Shibata (1976)).

**Note.** Section 28.12 Consistent Selection. Source passage: Ch_28/Ch_28.md, lines 582-582; proof lines 1730-1746; manuscript p. 884.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Shibata, Ritei (1976): “Selection of the order of an autoregressive model by Akaike’s information criterion,” *Biometrika*, 63, 117-126. · [DOI 10.1093/biomet/63.1.117](https://doi.org/10.1093/biomet/63.1.117) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Partial Lean 4 proof](../../../lean/Hansen_METRICS/Ch28/ModelSelection.lean#L436-L461). Proved: the result, given the limits of the normalized maximized likelihoods and a limit or bound for the likelihood ratio between nested true models. Not proved: that standard regularity conditions give these inputs. Also: [`theorem_28_7_eventually`](../../../lean/Hansen_METRICS/Ch28/ModelSelection.lean#L404-L434), [`theorem_28_7`](../../../lean/Hansen_METRICS/Ch28/ModelSelection.lean#L370-L402)

---

### Definition (28.12 parsimonious models)

**Depends on:** Definition (28.12 true models and model selection rule)

**Statement.**
Following this line of reasoning, it is useful to draw a distinction between true and parsimonious models. We define the set of **parsimonious models** $\overline{ℳ}^{0} \subset \overline{ℳ}^{\ast}$ as the set of true models with the fewest number of parameters. When the models in $\overline{ℳ}^{\ast}$ are nested then $\overline{ℳ}^{0}$ will be a singleton. In the regression example with $\beta _ {2}=0$ then $ℳ _ {1}$ is the unique parsimonious model among $\left\lbrace ℳ _ {1}, ℳ _ {2}\right\rbrace$. We introduce a stronger consistency definition for procedures which asymptotically select parsimonious models.

**Note (addendum).** Mathematical completion: Formally, $\overline{ℳ}^{0} := \lbrace ℳ _ {m} \in \overline{ℳ}^{\ast} : K _ {m} = \min _ {ℳ _ {j} \in \overline{ℳ}^{\ast}}K _ {j}\rbrace$, which is nonempty if and only if $\overline{ℳ}^{\ast} \ne \varnothing$. When $\overline{ℳ}^{\ast}$ contains non-nested intersecting models, $\overline{ℳ}^{0}$ can contain multiple models sharing the minimal dimension (for example, $Y = \alpha + X _ {1}\beta _ {1} + e$ and $Y = \alpha + X _ {2}\beta _ {2} + e$ both have $K = 2$ Slope+Intercept parameters and both lie in $\overline{ℳ}^{0}$ when $\beta _ {1} = \beta _ {2} = 0$).

**Note.** Defines the subset $\overline{ℳ}^0 \subset \overline{ℳ}^\ast$ of true models having minimal parameter dimension. Section 28.12 Consistent Selection. Source passage: Ch_28/Ch_28.md, lines 588-588; manuscript p. 884.

---

### Definition 28.3

**Depends on:** Definition (28.12 parsimonious models)

**Statement.**
**Definition 28.3** A model selection rule is **consistent for parsimonious models** if $ℙ\left[\widehat{ℳ} \in \overline{ℳ}^{0}\right] \rightarrow 1$ as $n \rightarrow \infty$.

**Note (addendum).** Mathematical completion: Consistency for parsimonious models ($ℙ[\widehat{ℳ} _ {n} \in \overline{ℳ}^{0}] \to 1$, requiring $\overline{ℳ}^{\ast} \ne \varnothing$) is a *pointwise* fixed-distribution limit at each data-generating law $P _ {0}$. By a fundamental impossibility theorem of Yang (2005, Theorem 1), no model selection (or model averaging) procedure can simultaneously be consistent for parsimonious models in the sense of `Definition 28.3` and attain minimax rate-optimal regression risk uniformly over local/nonparametric parameter spaces (`Theorem 28.9` and `Theorem 28.10`).

**Note.** Section 28.12 Consistent Selection. Source passage: Ch_28/Ch_28.md, lines 590-590; manuscript p. 885.

**Note (references).** (1) Yang, Yuhong (2005): “Can the strengths of AIC and BIC be shared? A conflict between model identification and regression estimation,” *Biometrika*, 92, 937-950. · [DOI 10.1093/biomet/92.4.937](https://doi.org/10.1093/biomet/92.4.937)

---

### Theorem 28.8

**Depends on:** Definition (28.12 parsimonious models), Definition 28.3, Definition (28.12 information criterion class), Theorem 28.6

**Regime.** Finite candidate set $\overline{ℳ}$ under standard MLE regularity conditions with $\mathrm{LR}=O _ p(1)$ between any two true models, $c(n,K)=o(n)$, and $c(n,K _ 2)-c(n,K _ 1)\to\infty$ for all $K _ 2\gt K _ 1$ as $n\to\infty$.

**Delivers.** Consistency for parsimonious models $ℙ[\widehat{ℳ}\in\overline{ℳ}^0]\to 1$.

**Statement.**
**Theorem 28.8** Under standard regularity conditions for maximum likelihood estimation, selection based on IC is consistent for parsimonious models if for all $K _ {2}\gt K _ {1}$

$$
    c\left(n, K _ {2}\right)-c\left(n, K _ {1}\right) \rightarrow \infty \qquad (28.16)
$$

as $n \rightarrow \infty$, yet $c(n, K)=o(n)$ as $n \rightarrow \infty$.

**Proof.**
Since $c(n, K)=o(n)$ the procedure is model selection consistent. Take two models $ℳ _ {1}, ℳ _ {2} \in \overline{ℳ}^{\ast}$ with $K _ {1}\lt K _ {2}$. Since both models are true then $\mathrm{LR}=O _ {p}(1)$. Fix ${\epsilon\gt0}$. There is a $B\lt\infty$ such that $\mathrm{LR} \leq B$ with probability exceeding $1-\epsilon$. By (28.16) there is an $n$ sufficiently large such that $c\left(n, K _ {2}\right)-c\left(n, K _ {1}\right)\gt B$. Thus

$$
    ℙ\left[\widehat{ℳ}=ℳ _ {2}\right] \leq ℙ\left[\mathop{\mathrm{LR}}\nolimits\gt\left(c\left(n, K _ {2}\right)-c\left(n, K _ {1}\right)\right)\right] \leq ℙ[\mathop{\mathrm{LR}}\nolimits\gt B] \leq \epsilon .
$$

Since $\epsilon$ is arbitrary $ℙ\left[\widehat{ℳ}=ℳ _ {2}\right] \longrightarrow 0$ as claimed.

**Note (addendum).** Mathematical completion: Assume the hypotheses of `Theorem 28.6` ($\overline{ℳ}$ finite, $\overline{ℳ}^{\ast} \ne \varnothing$, strict KLIC separation for all false models $ℳ \notin \overline{ℳ}^{\ast}$) and interior MLE quadratic expansions for every true model $ℳ _ {m} \in \overline{ℳ}^{\ast}$ ($\theta _ {m,0} \in \mathop{\mathrm{int}}\nolimits(\Theta _ {m})$ with $2(\ell _ {m,n}(\widehat{\theta} _ {m}) - \ell _ {m,n}(\theta _ {m,0})) = O _ {p}(1)$, e.g. $\xrightarrow{d} \chi _ {K _ {m}}^{2}$ by Wilks's theorem `hansen_2022_probabilitystatistics :: Theorem 13.6`). Notice that in the proof, $\mathrm{LR} := 2(\ell _ {2,n}(\widehat{\theta} _ {2}) - \ell _ {1,n}(\widehat{\theta} _ {1})) \le O _ {p}(1)$ does *not* require $ℳ _ {1} \subset ℳ _ {2}$ to be nested: pick *any* parsimonious true model $ℳ _ {1} \in \overline{ℳ}^{0}$ ($K _ {1} = K _ {\min}$) and any non-parsimonious true model $ℳ _ {2} \in \overline{ℳ}^{\ast} \setminus \overline{ℳ}^{0}$ ($K _ {2} \gt K _ {1}$). Since both $ℳ _ {1}$ and $ℳ _ {2}$ represent the true density $g _ {0}$, $\ell _ {1,n}(\theta _ {1,0}) = \sum _ {i=1}^{n}\log g _ {0}(Y _ {i}) = \ell _ {2,n}(\theta _ {2,0})$ a.s.; maximizing $\ell _ {1,n}$ gives $\ell _ {1,n}(\widehat{\theta} _ {1}) \ge \ell _ {1,n}(\theta _ {1,0}) = \ell _ {2,n}(\theta _ {2,0})$, whence $2(\ell _ {2,n}(\widehat{\theta} _ {2}) - \ell _ {1,n}(\widehat{\theta} _ {1})) \le 2(\ell _ {2,n}(\widehat{\theta} _ {2}) - \ell _ {2,n}(\theta _ {2,0})) = O _ {p}(1)$! Because $c(n, K _ {2}) - c(n, K _ {1}) \to +\infty$, $ℙ[\widehat{ℳ} = ℳ _ {2}] \le ℙ[\mathrm{IC} _ {2} \le \mathrm{IC} _ {1}] = ℙ[2(\ell _ {2,n}(\widehat{\theta} _ {2}) - \ell _ {1,n}(\widehat{\theta} _ {1})) \ge c(n, K _ {2}) - c(n, K _ {1})] \to 0$. Combining this across the finitely many $ℳ _ {2} \in \overline{ℳ}^{\ast} \setminus \overline{ℳ}^{0}$ with $ℙ[\widehat{ℳ} \notin \overline{ℳ}^{\ast}] \to 0$ from `Theorem 28.6` gives $ℙ[\widehat{ℳ} \in \overline{ℳ}^{0}] \to 1$ (Schwarz (1978); Nishii (1984); Hannan and Quinn (1979) show $c(n, K) = 2K\log\log n$ is the slow-growth threshold for strong a.s. consistency).

**Note.** Section 28.12 Consistent Selection. Source passage: Ch_28/Ch_28.md, lines 594-600; proof lines 1748-1754; manuscript p. 885.

**Note (references).** (1) Hannan, Edward J. and Barry G. Quinn (1979): “The determination of the order of an autoregression,” *Journal of the Royal Statistical Society: Series B*, 41, 190-195. · [DOI 10.1111/j.2517-6161.1979.tb01072.x](https://doi.org/10.1111/j.2517-6161.1979.tb01072.x) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (3) Nishii, Ryuei (1984): “Asymptotic properties of criteria for selection of variables in multiple regression,” *The Annals of Statistics*, 12, 758-765. · [DOI 10.1214/aos/1176346522](https://doi.org/10.1214/aos/1176346522) (4) Schwarz, Gideon (1978): “Estimating the dimension of a model,” *The Annals of Statistics*, 6, 461-464. · [DOI 10.1214/aos/1176344136](https://doi.org/10.1214/aos/1176344136)

**Note (machine verification):** [Partial Lean 4 proof](../../../lean/Hansen_METRICS/Ch28/ModelSelection.lean#L298-L340). Proved: the result, given the limits of the normalized maximized likelihoods and a limit or bound for the likelihood ratio between nested true models. Not proved: that standard regularity conditions give these inputs. Also: [`theorem_28_8`](../../../lean/Hansen_METRICS/Ch28/ModelSelection.lean#L214-L296)

---

[Previous part](part_02.md) · [Next part](part_04.md)
