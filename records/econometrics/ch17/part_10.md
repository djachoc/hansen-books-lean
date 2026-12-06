[Econometrics: records](../README.md) / [`ch17`](../ch17.md) / part 10 of 12

### Definition (17.34 delete-cluster jackknife variance estimators for fixed effects)

**Depends on:** Definition (17.9 fixed effects estimator)

**Statement.**
As an alternative to asymptotic inference the delete-cluster jackknife can be used for covariance matrix calculation. In the context of fixed effects estimation the delete-cluster estimators take the form

$$
    \widehat{\beta} _ {(-i)}=\left(\sum _ {j \neq i} \dot{𝑿} _ {j}^{\prime} \dot{𝑿} _ {j}\right)^{-1}\left(\sum _ {j \neq i} \dot{𝑿} _ {j}^{\prime} \dot{𝒀} _ {j}\right)=\widehat{\beta} _ {\mathrm{fe}}-\left(\sum _ {i=1}^{N} \mkern0mu \dot{𝑿} _ {i}^{\prime} \dot{𝑿} _ {i}\right)^{-1} \dot{𝑿} _ {i}^{\prime} \widetilde{𝒆} _ {i} .
$$

where

$$
    \begin{aligned}
    & \widetilde{𝒆} _ {i}=\left(𝑰 _ {i}-\dot{𝑿} _ {i}\left(\dot{𝑿} _ {i}^{\prime} \dot{𝑿} _ {i}\right)^{-1} \dot{𝑿} _ {i}^{\prime}\right)^{-1} \widehat{𝒆} _ {i} \cr
    & \widehat{𝒆} _ {i}=\dot{𝒀} _ {i}-\dot{𝑿} _ {i} \widehat{\beta} _ {\mathrm{fe}} .
    \end{aligned}
$$

The delete-cluster jackknife estimator of the variance of $\widehat{\beta} _ {\mathrm{fe}}$ is

$$
    \begin{aligned}
    \widehat{𝑽} _ {\widehat{\beta}}^{\text {jack }} & =\frac{N-1}{N} \sum _ {i=1}^{N}\left(\widehat{\beta} _ {(-i)}-\bar{\beta}\right)\left(\widehat{\beta} _ {(-i)}-\bar{\beta}\right)^{\prime} \cr
    \bar{\beta} & =\frac{1}{N} \sum _ {i=1}^{N} \widehat{\beta} _ {(-i)} .
    \end{aligned}
$$

The delete-cluster jackknife estimator $\widehat{𝑽} _ {\widehat{\beta}}^{\text {jack }}$ is similar to the cluster-robust covariance matrix estimator.

For parameters which are functions $\widehat{\theta} _ {\mathrm{fe}}=r\left(\widehat{\beta} _ {\mathrm{fe}}\right)$ of the fixed effects estimator the delete-cluster jackknife estimator of the variance of $\widehat{\theta} _ {\mathrm{fe}}$ is

$$
    \begin{aligned}
    \widehat{𝑽} _ {\widehat{\theta}}^{\text {jack }} & =\frac{N-1}{N} \sum _ {i=1}^{N}\left(\widehat{\theta} _ {(-i)}-\bar{\theta}\right)\left(\widehat{\theta} _ {(-i)}-\bar{\theta}\right)^{\prime} \cr
    \widehat{\theta} _ {(-i)} & =r\left(\widehat{\beta} _ {(-i)}\right) \cr
    \bar{\theta} & =\frac{1}{N} \sum _ {i=1}^{N} \widehat{\theta} _ {(-i)} .
    \end{aligned}
$$

The estimator $\widehat{𝑽} _ {\widehat{\theta}}^{\text {jack }}$ is similar to the delta-method cluster-robust covariance matrix estimator for $\widehat{\theta}$.

**Note (addendum).** Mathematical completion: **Critical printed-formula corrections in $\widehat{\beta} _ {(-i)}$ and $\widetilde{𝒆} _ {i}$**: (1) In the first display, read dummy index $j = 1, \dots, N$ in $(\sum _ {j=1}^{N}\dot{𝑿} _ {j}^{\prime}\dot{𝑿} _ {j})^{-1}\dot{𝑿} _ {i}^{\prime}\widetilde{𝒆} _ {i}$ so $i$ does not collide with the deleted cluster $i$. (2) Much more importantly, the displayed formula $\widetilde{𝒆} _ {i} = (𝑰 _ {i} - \dot{𝑿} _ {i}(\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i})^{-1}\dot{𝑿} _ {i}^{\prime})^{-1}\widehat{𝒆} _ {i}$ prints the *individual* Gram matrix $(\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i})^{-1}$ instead of the **full-sample** Gram matrix $(\dot{𝑿}^{\prime}\dot{𝑿})^{-1} = (\sum _ {j=1}^{N}\dot{𝑿} _ {j}^{\prime}\dot{𝑿} _ {j})^{-1}$! As printed, $\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i}$ is singular whenever $T _ {i} - 1 \lt k$, and even when $\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i} \gt 𝟎$, $𝑰 _ {i} - \dot{𝑿} _ {i}(\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i})^{-1}\dot{𝑿} _ {i}^{\prime}$ is an idempotent projection of rank $T _ {i} - k \lt T _ {i}$ ($k \ge 1$) and is **never invertible**! Let us prove the exact Sherman–Morrison–Woodbury leave-one-cluster-out identity (`Result (4.21 leave-one-cluster-out identities)`; Hansen (2025); MacKinnon, Nielsen and Webb (2023)): notice first that deleting individual $i$ leaves $𝑴 _ {j}$ ($j \ne i$) completely unchanged because individual fixed effects are cluster-nested! Setting $𝑸 := \sum _ {j=1}^{N}\dot{𝑿} _ {j}^{\prime}\dot{𝑿} _ {j} \gt 𝟎$ and assuming $𝑸 _ {(-i)} := 𝑸 - \dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i} \gt 𝟎$, the Woodbury matrix identity gives $𝑸 _ {(-i)}^{-1} = 𝑸^{-1} + 𝑸^{-1}\dot{𝑿} _ {i}^{\prime}(𝑰 _ {i} - 𝑯 _ {ii})^{-1}\dot{𝑿} _ {i}𝑸^{-1}$ where $𝑯 _ {ii} := \dot{𝑿} _ {i}𝑸^{-1}\dot{𝑿} _ {i}^{\prime} \in ℝ^{T _ {i} \times T _ {i}}$ is the cluster leverage matrix (note $𝑸 _ {(-i)} \gt 𝟎 \iff 𝑰 _ {i} - 𝑯 _ {ii} \gt 𝟎$ by Schur complements!). Multiplying $𝑸 _ {(-i)}^{-1}$ by $\sum _ {j \ne i}\dot{𝑿} _ {j}^{\prime}\dot{𝒀} _ {j} = 𝑸\widehat{\beta} _ {\mathrm{fe}} - \dot{𝑿} _ {i}^{\prime}\dot{𝒀} _ {i}$ yields $\widehat{\beta} _ {(-i)} = \widehat{\beta} _ {\mathrm{fe}} + 𝑸^{-1}\dot{𝑿} _ {i}^{\prime}(𝑰 _ {i} - 𝑯 _ {ii})^{-1}\dot{𝑿} _ {i}\widehat{\beta} _ {\mathrm{fe}} - 𝑸^{-1}\dot{𝑿} _ {i}^{\prime}[𝑰 _ {i} + (𝑰 _ {i} - 𝑯 _ {ii})^{-1}𝑯 _ {ii}]\dot{𝒀} _ {i} = \widehat{\beta} _ {\mathrm{fe}} - 𝑸^{-1}\dot{𝑿} _ {i}^{\prime}(𝑰 _ {i} - 𝑯 _ {ii})^{-1}(\dot{𝒀} _ {i} - \dot{𝑿} _ {i}\widehat{\beta} _ {\mathrm{fe}}) = \widehat{\beta} _ {\mathrm{fe}} - (\dot{𝑿}^{\prime}\dot{𝑿})^{-1}\dot{𝑿} _ {i}^{\prime}\widetilde{𝒆} _ {i}$ with **$\widetilde{𝒆} _ {i} = (𝑰 _ {i} - \dot{𝑿} _ {i}(\dot{𝑿}^{\prime}\dot{𝑿})^{-1}\dot{𝑿} _ {i}^{\prime})^{-1}\widehat{𝒆} _ {i}$** (using $[𝑰 _ {i} + (𝑰 _ {i} - 𝑯 _ {i i})^{-1}𝑯 _ {i i}] = (𝑰 _ {i} - 𝑯 _ {i i})^{-1}$)! Replacing $\bar{\beta}$ by $\widehat{\beta} _ {\mathrm{fe}}$ gives the uncentered jackknife $\mathrm{CR3} = \frac{N - 1}{N}(\dot{𝑿}^{\prime}\dot{𝑿})^{-1}(\sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\widetilde{𝒆} _ {i}\widetilde{𝒆} _ {i}^{\prime}\dot{𝑿} _ {i})(\dot{𝑿}^{\prime}\dot{𝑿})^{-1} \ge \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{jack}}$, which satisfies $𝔼[\mathrm{CR3} \mid 𝑿] \ge 𝑽 _ {\mathrm{fe}}$ under cross-cluster independence (Bell and McCaffrey (2002)) and $N\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{jack}} \xrightarrow{p} 𝑽 _ {\beta}$ as $N \to \infty$ under `Assumption 17.2` or `Assumption 17.3` (and $N\widehat{𝑽} _ {\widehat{\theta}}^{\mathrm{jack}} \xrightarrow{p} \nabla r(\beta)^{\prime}𝑽 _ {\beta}\nabla r(\beta)$ whenever $r$ is $C^{1}$ in a neighborhood of $\beta$).

**Note.** Section 17.34 Jackknife Covariance Matrix Estimation. Source passage: Ch_17/Ch_17.md, lines 1744-1780; manuscript p. 638-639.

**Note (references).** (1) Bell, Robert M. and Daniel F. McCaffrey (2002): “Bias reduction in standard errors for linear regression with multi-stage samples,” *Survey Methodology*, 28, 169-181. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2025): “Standard errors for difference-in-difference regression,” *Journal of Applied Econometrics*, 40, 291-309. · [DOI 10.1002/jae.3110](https://doi.org/10.1002/jae.3110) (3) MacKinnon, James G., Morten Ørregaard Nielsen, and Matthew D. Webb (2023): “Fast and reliable jackknife and bootstrap methods for cluster-robust inference,” *Journal of Applied Econometrics*, 38, 671-694. · [DOI 10.1002/jae.2969](https://doi.org/10.1002/jae.2969)

---

### Procedure (17.35 panel nonparametric bootstrap)

**Depends on:** Definition (17.9 fixed effects estimator), Definition (17.34 delete-cluster jackknife variance estimators for fixed effects)

**Statement.**
Bootstrap methods can also be applied to panel data by a straightforward application of the pairs cluster bootstrap which samples entire individuals rather than single observations. In the context of panel data we call this the panel nonparametric bootstrap.

The **panel nonparametric bootstrap** samples $N$ individual histories $\left(𝒀 _ {i}, 𝑿 _ {i}\right)$ to create the bootstrap sample. Fixed effects (or any other estimation method) is applied to the bootstrap sample to obtain the coefficient estimates. By repeating $B$ times, bootstrap standard errors for coefficients estimates, or functions of the coefficient estimates, can be calculated. Percentile-type and percentile-t confidence intervals can be calculated. The $\mathrm{BC} _ {a}$ interval requires an estimator of the acceleration coefficient $a$ which is a scaled jackknife estimate of the third moment of the estimator. In panel data the delete-cluster jackknife should be used for estimation of $a$.

**Note (addendum).** Mathematical completion: Formally, conditional on the observed sample $\lbrace(𝒀 _ {i}, 𝑿 _ {i}, 𝒔 _ {i})\rbrace _ {i=1}^{N}$, draw $i _ {1}^{\ast}, \dots, i _ {N}^{\ast} \stackrel{\mathrm{i.i.d.}}{\sim} \mathop{\mathrm{Uniform}}\nolimits(\lbrace1, \dots, N\rbrace)$ and assign **distinct new individual IDs** $g = 1, \dots, N$ to each resampled history $(𝒀 _ {g}^{\ast}, 𝑿 _ {g}^{\ast}, 𝒔 _ {g}^{\ast}) := (𝒀 _ {i _ {g}^{\ast}}, 𝑿 _ {i _ {g}^{\ast}}, 𝒔 _ {i _ {g}^{\ast}})$ (crucial implementation detail: if individual ${7}$ is drawn twice in a bootstrap sample and both copies retain `id = 7`, `xtreg, fe` merges them into a single $2T _ {7}$-period cluster rather than keeping $\dot{𝒀} _ {g}^{\ast} = \dot{𝒀} _ {i _ {g}^{\ast}}$!; Stata's `bootstrap, cluster(id) idcluster(newid)` creates `newid` precisely for this reason!). Under `Assumption 17.2` or `Assumption 17.3`, $\sup _ {x \in ℝ^{k}}\vert ℙ^{\ast}(\sqrt{N}(\widehat{\beta} _ {\mathrm{fe}}^{\ast} - \widehat{\beta} _ {\mathrm{fe}}) \le x) - ℙ(\sqrt{N}(\widehat{\beta} _ {\mathrm{fe}} - \beta) \le x)\vert \xrightarrow{p} 0$ as $N \to \infty$ with $T$ fixed (Djogbenou, MacKinnon and Nielsen (2019, Theorem 1)), provided $\sum _ {g=1}^{N}\dot{𝑿} _ {g}^{\ast\prime}\dot{𝑿} _ {g}^{\ast} \gt 𝟎$ (which holds with $ℙ^{\ast}$-probability ${\to 1}$, though for binary/sparse within-varying regressors one may prefer the wild cluster bootstrap Cameron, Gelbach and Miller (2008) to avoid singular bootstrap designs; note also that in two-way fixed effects with *fixed* $T$, pairs-clustering by $i$ keeps the $T$ time periods intact inside each resampled cluster so time dummies remain estimable). For a scalar smooth functional $\widehat{\theta} = r(\widehat{\beta} _ {\mathrm{fe}})$, the $\mathrm{BC} _ {a}$ acceleration parameter using delete-cluster jackknife values $\widehat{\theta} _ {(-i)}$ (`Definition (17.34 delete-cluster jackknife variance estimators for fixed effects)`) is $\widehat{a} = \frac{\sum _ {i=1}^{N}(\bar{\theta} - \widehat{\theta} _ {(-i)})^{3}}{6(\sum _ {i=1}^{N}(\bar{\theta} - \widehat{\theta} _ {(-i)})^{2})^{3/2}}$ (Section 10.22; Efron (1987)).

**Note.** Section 17.35 Panel Bootstrap. Source passage: Ch_17/Ch_17.md, lines 1788-1790; manuscript p. 639.

**Note (references).** (1) Cameron, A. Colin, Johan B. Gelbach, and Douglas L. Miller (2008): “Bootstrap-based improvements for inference with clustered errors,” *Review of Economics and Statistics*, 90, 414-437. · [DOI 10.1162/rest.90.3.414](https://doi.org/10.1162/rest.90.3.414) (2) Djogbenou, A.A., MacKinnon, J.G. and Nielsen, M.Ø. (2019). "Asymptotic theory and wild bootstrap inference with clustered errors." Journal of Econometrics, 212(2), 393-412. · [DOI 10.1016/j.jeconom.2019.04.035](https://doi.org/10.1016/j.jeconom.2019.04.035) (3) Efron, Bradley (1987): “Better bootstrap confidence intervals (with discussion)”, *Journal of the American Statistical Association*, 82, 171-200. · [Main article DOI 10.1080/01621459.1987.10478410](https://doi.org/10.1080/01621459.1987.10478410)

---

### Definition (17.36 dynamic panel autoregression model)

**Depends on:** Definition (17.5 one-way error component model), Definition 17.1

**Statement.**
The workhorse dynamic model in a panel framework is the $p^{\text {th }}$-order autoregression with regressors and a one-way error component structure. This is

$$
    Y _ {i t}=\alpha _ {1} Y _ {i, t-1}+\cdots+\alpha _ {p} Y _ {i, t-p}+X _ {i t}^{\prime} \beta+u _ {i}+\varepsilon _ {i t} . \qquad (17.81)
$$

where $\alpha _ {j}$ are the autoregressive coefficients, $X _ {i t}$ is a $k$ vector of regressors, $u _ {i}$ is an individual effect, and $\varepsilon _ {i t}$ is an idiosyncratic error. It is conventional to assume that the errors $u _ {i}$ and $\varepsilon _ {i t}$ are mutually independent and the $\varepsilon _ {i t}$ are serially uncorrelated and mean zero. For the present we will assume that the regressors $X _ {i t}$ are strictly exogenous (17.17). In Section 17.41 we discuss predetermined regressors.

For many illustrations we will focus on the AR(1) model

$$
    Y _ {i t}=\alpha Y _ {i, t-1}+u _ {i}+\varepsilon _ {i t} \qquad (17.82)
$$

The dynamics should be interpreted individual-by-individual. The coefficient $\alpha$ in (17.82) equals the first-order autocorrelation. When $\alpha=0$ the series is serially uncorrelated (conditional on $u _ {i}$ ). ${\alpha\gt0}$ means $Y _ {i t}$ is positively serially correlated. ${\alpha\lt0}$ means $Y _ {i t}$ is negatively serially correlated. An autoregressive unit root holds when $\alpha=1$, which means that $Y _ {i t}$ follows a random walk with possible drift. Since $u _ {i}$ is constant for a given individual it should be treated as an individual-specific intercept. The idiosyncratic error $\varepsilon _ {i t}$ plays the role of the error in a standard time series autoregression.

**Referenced equations:**

$$
    𝔼\left[X _ {i s} \varepsilon _ {i t}\right]=0 \qquad (17.17)
$$

**Note (addendum).** Mathematical completion: Three foundational clarifications apply to (17.81)–(17.82): (1) *Covariance-stationarity root condition*: For general autoregressive order $p \ge 1$ in (17.81) (with $X _ {it} \equiv 𝟎$), stability and causal invertibility require all roots $z \in ℂ$ of the reverse characteristic polynomial $\alpha(z) := 1 - \alpha _ {1}z - \dots - \alpha _ {p}z^{p} = 0$ to lie strictly outside the closed unit disk ($\vert z\vert \gt 1$; `Theorem 14.23`), reducing to ${\vert\alpha\vert \lt 1}$ for $p = 1$ in (17.82) (when $\alpha = 1$ in (17.82), $Y _ {it} = Y _ {i0} + u _ {i}t + \sum _ {s=1}^{t}\varepsilon _ {is}$ is a random walk with **individual-specific drift $u _ {i}$**, so $u _ {i} = 0$ is needed if driftless). (2) *Conditional vs unconditional first-order autocorrelation in (17.82)*: When ${\vert\alpha\vert \lt 1}$ and $Y _ {i t}$ is initialized from its conditional stationary law ((17.83)), $\alpha = \mathop{\mathrm{corr}}\nolimits(Y _ {it}, Y _ {i,t-1} \mid u _ {i})$ is the *within-individual* (conditional on $u _ {i}$) first-order autocorrelation, whereas the *unconditional* cross-sectional correlation is $\mathop{\mathrm{corr}}\nolimits(Y _ {it}, Y _ {i,t-1}) = \frac{\sigma _ {u}^{2}/(1 - \alpha)^{2} + \alpha\sigma _ {\varepsilon}^{2}/(1 - \alpha^{2})}{\sigma _ {u}^{2}/(1 - \alpha)^{2} + \sigma _ {\varepsilon}^{2}/(1 - \alpha^{2})} = w + (1 - w)\alpha \ge \alpha$ where $w := \frac{\sigma _ {u}^{2}/(1 - \alpha)^{2}}{\sigma _ {u}^{2}/(1 - \alpha)^{2} + \sigma _ {\varepsilon}^{2}/(1 - \alpha^{2})} \in [0, 1)$—which is strictly positive when $\alpha = 0$ and $\sigma _ {u}^{2} \gt 0$ ($w \gt 0$, spurious state dependence vs unobserved heterogeneity; Heckman (1981)) and explains why pooled OLS of $Y _ {i t}$ on $Y _ {i,t-1}$ converges to $\alpha + (1 - \alpha)w \gt \alpha$ (upward biased whenever $\sigma _ {u}^{2} \gt 0$, bracketing true $\alpha$ between downward-biased $\widehat{\alpha} _ {\mathrm{fe}}$ and upward-biased $\widehat{\alpha} _ {\mathrm{pool}}$; Bond (2002))! (3) *Failure of strict exogeneity*: Because $Y _ {i,t-1} = \alpha Y _ {i,t-2} + u _ {i} + \varepsilon _ {i,t-1}$ has $𝔼[Y _ {i,t-1}\varepsilon _ {i,t-1}] = \sigma _ {\varepsilon}^{2} \ne 0$, the lagged dependent variable $Y _ {i,t-1}$ is predetermined (`Definition 17.2`) but *never* strictly exogenous (`Definition 17.1`).

**Note.** Section 17.36 Dynamic Panel Models. Source passage: Ch_17/Ch_17.md, lines 1798-1812; manuscript p. 639-640.

**Note (references).** (1) Bond, Stephen R. (2002): “Dynamic panel data models: A guide to micro data methods and practice,” *Portuguese Economic Journal*, 1, 141-162. · [DOI 10.1007/s10258-002-0009-9](https://doi.org/10.1007/s10258-002-0009-9) (2) Heckman, James J. (1981): “Heterogeneity and state dependence,” in Sherwin Rosen (editor) *Studies in Labor Markets*, University of Chicago Press. · [Containing volume DOI 10.7208/chicago/9780226726304.001.0001](https://doi.org/10.7208/chicago/9780226726304.001.0001) · [Containing volume ISBN 0-226-72628-2](https://openlibrary.org/isbn/0226726282)

---

### Result (17.36 stationary representation and conditional moments of panel AR(1))

**Depends on:** Definition (17.36 dynamic panel autoregression model)

**Regime.** stationary panel AR(1) model (17.82) with &#124;alpha&#124; < 1, mutually independent u_i and serially uncorrelated mean-zero homoskedastic varepsilon\_{it}

**Delivers.** MA(infinity) representation (17.83) and conditional mean, variance, and autocorrelations given u_i

**Statement.**
If ${\vert\alpha\vert\lt1}$ the model (17.82) is stationary. By standard autoregressive backwards recursion we calculate that

$$
    Y _ {i t}=\sum _ {j=0}^{\infty} \alpha^{j}\left(u _ {i}+\varepsilon _ {i t}\right)=(1-\alpha)^{-1} u _ {i}+\sum _ {j=0}^{\infty} \alpha^{j} \varepsilon _ {i, t-j} . \qquad (17.83)
$$

Thus conditional on $u _ {i}$ the mean and variance of $Y _ {i t}$ are $(1-\alpha)^{-1} u _ {i}$ and $\left(1-\alpha^{2}\right)^{-1} \sigma _ {\varepsilon}^{2}$, respectively. The $k^{\text {th }}$ autocorrelation (conditional on $u _ {i}$ ) is $\alpha^{k}$. Notice that the effect of cross-section variation in $u _ {i}$ is to shift the mean but not the variance or serial correlation. This implies that if we view time series plots of $Y _ {i t}$ against time for a set of individuals $i$, the series $Y _ {i t}$ will appear to have different means but have similar variances and serial correlation.

**Referenced equations:**

$$
    Y _ {i t}=\alpha Y _ {i, t-1}+u _ {i}+\varepsilon _ {i t} \qquad (17.82)
$$

**Proof.** Not proved in source.

**Note (printed slip).** In the middle expression of (17.83), $\sum _ {j=0}^{\infty} \alpha^{j}(u _ {i} + \varepsilon _ {i t})$ prints $\varepsilon _ {i t}$; read $\varepsilon _ {i, t-j}$ (matching the right-hand side).

**Note (addendum).** Mathematical completion (omitted $L^{2}$-convergence proof of (17.83) and conditional moments): Assume ${\vert\alpha\vert \lt 1}$, and conditional on $u _ {i}$ let $\lbrace\varepsilon _ {it}\rbrace _ {t \in ℤ}$ satisfy $𝔼[\varepsilon _ {it} \mid u _ {i}] = 0$, $𝔼[\varepsilon _ {it}^{2} \mid u _ {i}] = \sigma _ {\varepsilon}^{2} \in (0, \infty)$, and $𝔼[\varepsilon _ {is}\varepsilon _ {it} \mid u _ {i}] = 0$ for all $s \ne t$ (reading $\varepsilon _ {i,t-j}$ in the middle sum of (17.83)). Step 1 (*Well-definedness in* $L^{2}$ *and a.s.*): Define the partial sums $S _ {i,t,M} := \sum _ {j=0}^{M}\alpha^{j}\varepsilon _ {i,t-j}$. For $M \gt L \ge 0$, conditional orthogonality gives $𝔼[(S _ {i,t,M} - S _ {i,t,L})^{2} \mid u _ {i}] = \sigma _ {\varepsilon}^{2}\sum _ {j=L+1}^{M}\alpha^{2j} \le \sigma _ {\varepsilon}^{2}\frac{\alpha^{2(L+1)}}{1 - \alpha^{2}} \to 0$ as $L, M \to \infty$ since $\alpha^{2} \lt 1$; furthermore, $\sum _ {j=0}^{\infty}𝔼[\vert\alpha^{j}\varepsilon _ {i,t-j}\vert \mid u _ {i}] \le \sigma _ {\varepsilon}\sum _ {j=0}^{\infty}\vert\alpha\vert^{j} = \frac{\sigma _ {\varepsilon}}{1 - \vert\alpha\vert} \lt \infty$, so by Tonelli's theorem for series (with $\sum _ {j}\vert\alpha\vert^{j} \lt \infty$ from `Theorem 14.20`; Brockwell and Davis (1991, Proposition 3.1.1)), $\xi _ {it} := \sum _ {j=0}^{\infty}\alpha^{j}\varepsilon _ {i,t-j}$ converges both almost surely and in $L^{2}$ (conditionally on $u _ {i}$, and unconditionally whenever $𝔼[u _ {i}^{2}] \lt \infty$). Setting $Y _ {it} := (1 - \alpha)^{-1}u _ {i} + \xi _ {it}$ yields $\alpha Y _ {i,t-1} + u _ {i} + \varepsilon _ {it} = (\frac{\alpha}{1 - \alpha} + 1)u _ {i} + \varepsilon _ {it} + \sum _ {j=0}^{\infty}\alpha^{j+1}\varepsilon _ {i,t-1-j} = (1 - \alpha)^{-1}u _ {i} + \sum _ {\ell=0}^{\infty}\alpha^{\ell}\varepsilon _ {i,t-\ell} = Y _ {it}$; conversely, any $\text{conditional-}L^{2}$-bounded solution of (17.82) satisfies $Y _ {it} - [(1 - \alpha^{m})/(1 - \alpha)]u _ {i} - \sum _ {j=0}^{m-1}\alpha^{j}\varepsilon _ {i,t-j} = \alpha^{m}Y _ {i,t-m} \xrightarrow{L^{2}} 0$ as $m \to \infty$, proving uniqueness (`Theorem 14.21`). Step 2 (*Conditional mean, variance, and autocorrelations*): Taking conditional expectation given $u _ {i}$ inside the $L^{1}$-convergent series gives $𝔼[Y _ {it} \mid u _ {i}] = (1 - \alpha)^{-1}u _ {i} + \sum _ {j=0}^{\infty}\alpha^{j}𝔼[\varepsilon _ {i,t-j} \mid u _ {i}] = (1 - \alpha)^{-1}u _ {i}$. Thus $Y _ {it} - 𝔼[Y _ {it} \mid u _ {i}] = \xi _ {it}$, and for any integer lag $k \ge 0$, $L^{2}$-continuity of the inner product gives $\mathop{\mathrm{cov}}\nolimits(Y _ {it}, Y _ {i,t-k} \mid u _ {i}) = 𝔼[\xi _ {it}\xi _ {i,t-k} \mid u _ {i}] = \sum _ {j=0}^{\infty}\sum _ {\ell=0}^{\infty}\alpha^{j+\ell}𝔼[\varepsilon _ {i,t-j}\varepsilon _ {i,t-k-\ell} \mid u _ {i}] = \sigma _ {\varepsilon}^{2}\sum _ {\ell=0}^{\infty}\alpha^{(k+\ell)+\ell} = \alpha^{k}\sigma _ {\varepsilon}^{2}\sum _ {\ell=0}^{\infty}(\alpha^{2})^{\ell} = \frac{\alpha^{k}\sigma _ {\varepsilon}^{2}}{1 - \alpha^{2}}$ (`Result (14.22 AR(1) moments and autocorrelations)`). Setting $k = 0$ gives $\mathop{\mathrm{var}}\nolimits(Y _ {it} \mid u _ {i}) = (1 - \alpha^{2})^{-1}\sigma _ {\varepsilon}^{2} \gt 0$, and dividing the $\text{lag-}k$ autocovariance by $\mathop{\mathrm{var}}\nolimits(Y _ {it} \mid u _ {i})$ yields $\mathop{\mathrm{corr}}\nolimits(Y _ {it}, Y _ {i,t-k} \mid u _ {i}) = \alpha^{k}$ for $k \ge 0$ ($\alpha^{\vert k\vert}$ for $k \in ℤ$).

**Note.** Section 17.36 Dynamic Panel Models. Source passage: Ch_17/Ch_17.md, lines 1814-1820; manuscript p. 640.

**Note (references).** (1) Brockwell, Peter J. and Richard A. Davis (1991): *Time Series: Theory and Methods*, Second Edition, Springer-Verlag. · [DOI 10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch17/StationaryAR.lean#L112-L183)

---

### Result (17.37 Nickell inconsistency of fixed effects in dynamic panel AR(1))

**Depends on:** Definition (17.9 fixed effects estimator), Definition (17.10 first-differencing transformation and differenced estimator), Definition (17.36 dynamic panel autoregression model), Result (17.36 stationary representation and conditional moments of panel AR(1))

**Regime.** balanced stationary panel AR(1) model (17.82) with &#124;alpha&#124; < 1, serially uncorrelated homoskedastic varepsilon\_{it}, and fixed T as N -> infinity

**Delivers.** exact inconsistency (Nickell bias) formulas (17.85) for T = 3 and (17.86) of order O(1/T) for T > 3

**Statement.**

$$
    \mathop{\mathrm{plim}}\nolimits _ {N \rightarrow \infty}\left(\widehat{\alpha} _ {\mathrm{fe}}-\alpha\right)=\frac{𝔼\left[\Delta Y _ {i 2} \Delta \varepsilon _ {i 3}\right]}{𝔼\left[\left(\Delta Y _ {i 2}\right)^{2}\right]}=-\frac{1+\alpha}{2} . \qquad (17.85)
$$

It is typical to call (17.85) the "bias" of $\widehat{\alpha} _ {\mathrm{fe}}$, though it is technically a probability limit.

Now take the case $T\gt3$. From Nickell's (1981) expressions and some algebra, we can calculate that the probability limit of the fixed effects estimator for ${\vert\alpha\vert\lt1}$ is

$$
    \mathop{\mathrm{plim}}\nolimits _ {N \rightarrow \infty}\left(\widehat{\alpha} _ {\mathrm{fe}}-\alpha\right)=\frac{1+\alpha}{\frac{2 \alpha}{1-\alpha}-\frac{T-1}{1-\alpha^{T-1}}} . \qquad (17.86)
$$

It follows that the bias is of order $O(1 / T)$.

**Referenced equations:**

$$
    Y _ {i t}=\alpha Y _ {i, t-1}+u _ {i}+\varepsilon _ {i t} \qquad (17.82)
$$

**Proof.**
Applying the within operator to (17.82) we obtain

$$
    \dot{Y} _ {i t}=\alpha \dot{Y} _ {i t-1}+\dot{\varepsilon} _ {i t}
$$

for $t \geq 2$. As expected the individual effect is eliminated. The difficulty is that $𝔼\left[\dot{Y} _ {i t-1} \dot{\varepsilon} _ {i t}\right] \neq 0$ because both $\dot{Y} _ {i t-1}$ and $\dot{\varepsilon} _ {i t}$ are functions of the entire time series.

To see this clearly in a simple example, suppose we have a balanced panel with $T=3$. There are two observed pairs ( $Y _ {i t}, Y _ {i t-1}$ ) per individual so the within estimator equals the differenced estimator. Applying the differencing operator to (17.82) for $t=3$ we find

$$
    \Delta Y _ {i 3}=\alpha \Delta Y _ {i 2}+\Delta \varepsilon _ {i 3} . \qquad (17.84)
$$

Because of the lagged dependent variable and differencing there is effectively one observation per individual. Notice that the individual effect has been eliminated.

The fixed effects estimator of $\alpha$ is equal to the least squares estimator applied to (17.84), which is

$$
    \widehat{\alpha} _ {\mathrm{fe}}=\left(\sum _ {i=1}^{N} \Delta Y _ {i 2}^{2}\right)^{-1}\left(\sum _ {i=1}^{N} \Delta Y _ {i 2} \Delta Y _ {i 3}\right)=\alpha+\left(\sum _ {i=1}^{N} \Delta Y _ {i 2}^{2}\right)^{-1}\left(\sum _ {i=1}^{N} \Delta Y _ {i 2} \Delta \varepsilon _ {i 3}\right) .
$$

The differenced regressor and error are negatively correlated. Indeed

$$
    \begin{aligned}
    𝔼\left[\Delta Y _ {i 2} \Delta \varepsilon _ {i 3}\right] & =𝔼\left[\left(Y _ {i 2}-Y _ {i 1}\right)\left(\varepsilon _ {i 3}-\varepsilon _ {i 2}\right)\right] \cr
    & =𝔼\left[Y _ {i 2} \varepsilon _ {i 3}\right]-𝔼\left[Y _ {i 1} \varepsilon _ {i 3}\right]-𝔼\left[Y _ {i 2} \varepsilon _ {i 2}\right]+𝔼\left[Y _ {i 1} \varepsilon _ {i 2}\right] \cr
    & =0-0-\sigma _ {\varepsilon}^{2}+0 \cr
    & =-\sigma _ {\varepsilon}^{2} .
    \end{aligned}
$$

Using the variance formula for AR(1) models (assuming ${\vert\alpha\vert\lt1}$ ) we calculate that $𝔼\left[\left(\Delta Y _ {i 2}\right)^{2}\right]=2 \sigma _ {\varepsilon}^{2} /(1+$ $\alpha$ ). It follows that the probability limit of the fixed effects estimator $\widehat{\alpha} _ {\mathrm{fe}}$ of $\alpha$ in (17.84) is

**Note (printed slip).** Equation (17.86) prints $1 - \alpha^{T-1}$ in the denominator of $\frac{T-1}{1 - \alpha^{T-1}}$, which does not reduce to (17.85) at $T = 3$ and introduces a spurious pole on $(0, 1)$ for $T \geq 4$; in Nickell's (1981, eq. (18)) formula for $m$ regression periods per individual ($m = T - 1$ when $t = 1, \ldots, T$ is observed in levels), that term is $\frac{m - 1}{1 - \frac{1 - \alpha^{m}}{m(1 - \alpha)}}$.

**Note (addendum).** Mathematical completion (complete derivation of (17.85), exact $\text{general-}T$ Nickell (1981, Equation (18)) formula correcting (17.86), and $\text{large-}(N, T)$ Hahn and Kuersteiner (2002) asymptotics): Assume i.i.d. individuals $i = 1, \dots, N$ follow the covariance-stationary panel AR(1) (17.82)–(17.83) with ${\vert\alpha\vert \lt 1}$, $\sigma _ {\varepsilon}^{2} = 𝔼[\varepsilon _ {it}^{2}] \in (0, \infty)$, $𝔼[\varepsilon _ {it} \mid u _ {i}, \varepsilon _ {i,t-1}, \varepsilon _ {i,t-2}, \dots] = 0$, and observed levels $(Y _ {i1}, \dots, Y _ {iT})$ for fixed $T \ge 3$, so there are **$m := T - 1 \ge 2$ regression equations** $Y _ {it} = \alpha Y _ {i,t-1} + u _ {i} + \varepsilon _ {it}$ for $t = 2, \dots, T$ (note that Nickell (1981) indexes the initial condition at $t = 0$ and the regression periods at $t = 1, \dots, T _ {\mathrm{reg}}$, so Nickell's $T _ {\mathrm{reg}}$ equals $m = T - 1$!). (1) *Verification of* $T = 3$ ($m = 2$*, (17.85))*: Using `Result (17.36 stationary representation and conditional moments of panel AR(1))`, $\Delta Y _ {i2} = \xi _ {i2} - \xi _ {i1}$ (free of $u _ {i}$) has $𝔼[(\Delta Y _ {i2})^{2}] = \mathop{\mathrm{var}}\nolimits(\xi _ {i2}) + \mathop{\mathrm{var}}\nolimits(\xi _ {i1}) - 2\mathop{\mathrm{cov}}\nolimits(\xi _ {i2}, \xi _ {i1}) = \frac{2\sigma _ {\varepsilon}^{2}}{1 - \alpha^{2}}(1 - \alpha) = \frac{2\sigma _ {\varepsilon}^{2}}{1 + \alpha} \gt 0$, while $𝔼[Y _ {i2}\varepsilon _ {i2}] = 𝔼[(\frac{u _ {i}}{1-\alpha} + \varepsilon _ {i2} + \alpha\xi _ {i1})\varepsilon _ {i2}] = \sigma _ {\varepsilon}^{2}$ gives $𝔼[\Delta Y _ {i2}\Delta\varepsilon _ {i3}] = -\sigma _ {\varepsilon}^{2}$; by `Theorem 6.1` and `Theorem 6.6`, $\widehat{\alpha} _ {\mathrm{fe}} - \alpha \xrightarrow{p} \frac{-\sigma _ {\varepsilon}^{2}}{2\sigma _ {\varepsilon}^{2}/(1+\alpha)} = -\frac{1 + \alpha}{2}$, i.e. $\mathop{\mathrm{plim}}\nolimits _ {N \to \infty}\widehat{\alpha} _ {\mathrm{fe}} = \frac{\alpha - 1}{2}$ (at $\alpha = 0.5$, $\mathop{\mathrm{plim}}\nolimits _ {N \to \infty}\widehat{\alpha} _ {\mathrm{fe}} = -0.25$, of the **wrong sign**!). (2) *Complete derivation for general* $T \ge 3$ ($m = T - 1 \ge 2$*) and two corrections to (17.86)*: Within-demeaning over the $m = T - 1$ regression periods $t \in \lbrace2, \dots, T\rbrace$ sets $\dot{Y} _ {i,t-1} = Y _ {i,t-1} - m^{-1}\sum _ {s=2}^{T} Y _ {i,s-1}$ and $\dot{\varepsilon} _ {it} = \varepsilon _ {it} - m^{-1}\sum _ {s=2}^{T}\varepsilon _ {is}$ (annihilating $u _ {i}$ identically with **no** moment assumption on $u _ {i}$!). Define $A _ {m}(\alpha) := 1 - \frac{1 - \alpha^{m}}{m(1 - \alpha)} \in (0, 1)$ and verify the finite geometric identity $\frac{1}{m}\sum _ {k=1}^{m-1}(m - k)\alpha^{k-1} = \frac{m - 1}{m(1 - \alpha)} - \frac{\alpha(1 - \alpha^{m-1})}{m(1 - \alpha)^{2}} = \frac{m(1 - \alpha) - (1 - \alpha^{m})}{m(1 - \alpha)^{2}} = \frac{A _ {m}(\alpha)}{1 - \alpha}$. For the numerator, since $𝔼[Y _ {i,s-1}\varepsilon _ {it}] = \sigma _ {\varepsilon}^{2}\alpha^{s-1-t}$ when $s \ge t + 1$ and ${0}$ when $s \le t$, we have $𝔼[\sum _ {t=2}^{T}\dot{Y} _ {i,t-1}\dot{\varepsilon} _ {it}]$ ${} = \sum _ {t=2}^{T}𝔼[Y _ {i,t-1}\varepsilon _ {it}] - \frac{1}{m}\sum _ {s=2}^{T}\sum _ {t=2}^{T}𝔼[Y _ {i,s-1}\varepsilon _ {it}]$ ${} = 0 - \frac{\sigma _ {\varepsilon}^{2}}{m}\sum _ {2 \le t \lt s \le T}\alpha^{s-t-1}$ ${} = -\frac{\sigma _ {\varepsilon}^{2}}{m}\sum _ {k=1}^{m-1}(m - k)\alpha^{k-1}$ ${} = -\frac{\sigma _ {\varepsilon}^{2}}{1 - \alpha}A _ {m}(\alpha)$. For the denominator, since $\dot{Y} _ {i,t-1} = \dot{\xi} _ {i,t-1}$ and $𝔼[\xi _ {i,s-1}\xi _ {i,t-1}] = \frac{\sigma _ {\varepsilon}^{2}}{1 - \alpha^{2}}\alpha^{\vert s-t\vert}$, we obtain $𝔼[\sum _ {t=2}^{T}\dot{Y} _ {i,t-1}^{2}]$ ${} = \sum _ {t=2}^{T}𝔼[\xi _ {i,t-1}^{2}] - \frac{1}{m}\sum _ {s=2}^{T}\sum _ {t=2}^{T}𝔼[\xi _ {i,s-1}\xi _ {i,t-1}]$ ${} = \frac{\sigma _ {\varepsilon}^{2}}{1 - \alpha^{2}}\bigl[m - \frac{1}{m}\bigl(m + 2\sum _ {k=1}^{m-1}(m - k)\alpha^{k}\bigr)\bigr]$ ${} = \frac{\sigma _ {\varepsilon}^{2}}{1 - \alpha^{2}}\bigl[(m - 1) - \frac{2\alpha}{1 - \alpha}A _ {m}(\alpha)\bigr]$ ${} \gt 0$. Dividing numerator by denominator via `Theorem 6.1` and $1 - \alpha^{2} = (1 - \alpha)(1 + \alpha)$ yields the **exact Nickell (1981, Equation (18)) probability limit** $\mathop{\mathrm{plim}}\nolimits _ {N \to \infty}(\widehat{\alpha} _ {\mathrm{fe}} - \alpha) = -\frac{(1 + \alpha)A _ {m}(\alpha)}{(m - 1) - \frac{2\alpha}{1 - \alpha}A _ {m}(\alpha)} = \frac{1 + \alpha}{\frac{2\alpha}{1 - \alpha} - \frac{m - 1}{A _ {m}(\alpha)}}$ where $m = T - 1$ (correcting *both* $T - 1 \to m - 1 = T - 2$ in the numerator of the second denominator term in (17.86) and $1 - \alpha^{T-1} \to A _ {T-1}(\alpha) = 1 - \frac{1 - \alpha^{T-1}}{(T - 1)(1 - \alpha)}$: at $T = 3, m = 2$, $A _ {2}(\alpha) = \frac{1 - \alpha}{2}$ gives $\frac{1 + \alpha}{\frac{2\alpha}{1-\alpha} - \frac{2}{1-\alpha}} = -\frac{1 + \alpha}{2}$, matching (17.85)!). As $T \to \infty$, $A _ {T-1}(\alpha) = 1 + O(T^{-1})$, giving $-\frac{1 + \alpha}{T - 2} + O(T^{-2}) = -\frac{1 + \alpha}{T} + O(T^{-2})$. (3) *Joint large-*$(N, T)$ *bias (Hahn and Kuersteiner (2002, Theorem 1 and Theorem 2))*: Even when $T \to \infty$ jointly with $N \to \infty$ such that $N/T \to \rho \in (0, \infty)$, $\sqrt{NT}(\widehat{\alpha} _ {\mathrm{fe}} - \alpha) = \sqrt{NT}\cdot(-\frac{1 + \alpha}{T} + O(T^{-2})) + O _ {p}(1) \xrightarrow{d} \mathrm{N}(-\sqrt{\rho}(1 + \alpha), 1 - \alpha^{2})$ has a **non-vanishing asymptotic bias $-\sqrt{\rho}(1 + \alpha)$** unless $N/T \to 0$ (removed to first order by analytical bias correction $\frac{T}{T-1}\widehat{\alpha} _ {\mathrm{fe}} + \frac{1}{T-1}$ (book $T$; Hahn and Kuersteiner (2002, Definition (Eq. 6)) with $T - 1$ regression periods) or half-panel jackknife $2\widehat{\alpha} _ {\mathrm{fe}} - \frac{1}{2}(\widehat{\alpha} _ {1} + \widehat{\alpha} _ {2})$ in Dhaene and Jochmans (2015) / Mei, Sheng and Shi (2026, Definition (Eq. 16))!). The book's illustrative biases after (17.86) ($-0.056$ and $-0.15$ at $T = 30$ for $\alpha = 0.5, 0.9$; $-0.05$ at $T = 60$, $\alpha = 0.9$) follow the misprinted (17.86); the corrected formula gives about $-0.053$, $-0.080$ and $-0.037$.

**Note.** For $T = 3$, equation (17.85) is derived in the preceding paragraphs via first-differencing and stationary AR(1) variance algebra; for general $T \gt 3$, equation (17.86) is reported from Nickell (1981) without full derivation. Section 17.37 The Bias of Fixed Effects Estimation. Source passage: Ch_17/Ch_17.md, lines 1863-1867, 1871-1877; proof lines 1828-1861; manuscript p. 640-641.

**Note (references).** (1) Dhaene, Geert and Koen Jochmans (2015): “Split-panel jackknife estimation of fixed-effect models,” *The Review of Economic Studies*, 82, 991-1030. · [DOI 10.1093/restud/rdv007](https://doi.org/10.1093/restud/rdv007) (2) Hahn, Jinyong and Guido Kuersteiner (2002): “Asymptotically unbiased inference for a dynamic panel model with fixed effects when both n and T are large,” *Econometrica*, 70, 1639-1657. · [DOI 10.1111/1468-0262.00344](https://doi.org/10.1111/1468-0262.00344) (3) Mei, Z., Sheng, L. and Shi, Z. (2026). "Nickell bias in panel local projection: Financial crises are worse than you think." Journal of International Economics 160, 104210. · [DOI 10.1016/j.jinteco.2025.104210](https://doi.org/10.1016/j.jinteco.2025.104210) (4) Nickell, Stephen (1981): “Biases in dynamic models with fixed effects,” *Econometrica*, 49, 1417-1426. · [DOI 10.2307/1911408](https://doi.org/10.2307/1911408)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch17/Nickell.lean#L414-L475). Also: [`result_17_37_nickell_inconsistency_fixed_effects`](../../../lean/Hansen_METRICS/Ch17/Nickell.lean#L230-L360)

---

[Previous part](part_09.md) · [Next part](part_11.md)
