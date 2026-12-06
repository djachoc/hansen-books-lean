[Econometrics: records](../README.md) / [`ch13`](../ch13.md) / part 4 of 6

### Result (13.18 unconstrained multivariate GMM equals least squares)

**Depends on:** Definition (13.18 multivariate regression GMM formulation)

**Regime.** Deterministic just-identified multivariate regression GMM system with invertible stacked regressor cross-product matrix. No moment condition.

**Delivers.** Algebraic equality of the unconstrained multivariate GMM estimator and multivariate least squares, independent of the weight matrix.

**Statement.**
The solution is

$$
    \widehat{\beta} _ {\mathrm{gmm}}=\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} \bar{X} _ {i}\right)^{-1}\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} Y _ {i}\right)=\left(\overline{𝑿}^{\prime} \overline{𝑿}\right)^{-1}\left(\overline{𝑿}^{\prime} 𝒀\right)=\widehat{\beta} _ {\mathrm{ols}},
$$

the multivariate least squares estimator.

Thus the unconstrained GMM estimator of the multivariate regression model is least squares. The estimator does not depend on the weight matrix since the model is just-identified.

**Proof.**
The GMM estimator $\widehat{\beta} _ {\mathrm{gmm}}$ minimizes $J(\beta)$. Since this is a just-identified model the estimator solves the sample equations

$$
    \overline{𝑿}^{\prime}\left(𝒀-\overline{𝑿} \widehat{\beta} _ {\mathrm{gmm}}\right)=0 .
$$

**Note (addendum).** Mathematical completion: Because $\overline{𝑿}^{\prime}\overline{𝑿} = \sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\bar{X} _ {i} = \mathop{\mathrm{diag}}\nolimits(𝑿 _ {1}^{\prime}𝑿 _ {1}, \dots, 𝑿 _ {m}^{\prime}𝑿 _ {m}) \in ℝ^{\bar{k} \times \bar{k}}$ is block diagonal, invertibility holds if and only if each equation's design matrix $𝑿 _ {j} \in ℝ^{n \times k _ {j}}$ satisfies $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {j}) = k _ {j}$ ($n \ge \max _ {1 \le j \le m}k _ {j}$). Assuming $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {j}) = k _ {j}$ for all $j$ and symmetric $𝑾 \gt 0$, $\widehat{\beta} _ {\mathrm{ols}} = (\overline{𝑿}^{\prime}\overline{𝑿})^{-1}\overline{𝑿}^{\prime}𝒀 = (\widehat{\beta} _ {1,\mathrm{ols}}^{\prime}, \dots, \widehat{\beta} _ {m,\mathrm{ols}}^{\prime})^{\prime}$ gives $J(\widehat{\beta} _ {\mathrm{ols}}) = 0$, while for every $\beta \ne \widehat{\beta} _ {\mathrm{ols}}$, $\overline{𝑿}^{\prime}(𝒀 - \overline{𝑿}\beta) = \overline{𝑿}^{\prime}\overline{𝑿}(\widehat{\beta} _ {\mathrm{ols}} - \beta) \ne 0$ and $𝑾 \gt 0$ imply $J(\beta) \gt 0$. Note why equation-by-equation OLS is optimal here even under cross-equation error correlation: (13.24) imposes only within-equation orthogonality $𝔼[X _ {j}e _ {j}] = 0$ ($\ell = \bar{k}$ just-identified), whereas SUR GLS achieves efficiency gains only when one imposes the stronger cross-equation moment conditions $𝔼[X _ {\ell}e _ {j}] = 0$ ($\ell \ne j$) with distinct regressors across equations ($\ell _ {\mathrm{sur}} \gt \bar{k}$).

**Note.** Section 13.18 writes the just-identified sample moment equations immediately before solving for the multivariate least squares formula. Section 13.18 Multivariate Regression. Source passage: Ch_13/Ch_13.md, lines 541-549; proof lines 535-539; manuscript p. 427.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch13/LinearAndConstrainedGMM.lean#L3835-L3938)

---

### Definition (13.18 restricted multivariate GMM estimators)

**Depends on:** Definition (13.18 multivariate regression GMM formulation), Definition (13.15 linearly constrained GMM estimator), Definition (13.6 one-step GMM estimator), Definition (13.10 two-step GMM and weight matrix estimators)

**Statement.**
A important advantage of the GMM framework is the ability to incorporate cross-equation constraints. Consider the class of restrictions $𝑹^{\prime} \beta=𝒄$. Minimization of the GMM criterion subject to this restriction has solutions as described in (13.15). The restricted GMM estimator is

$$
    \widehat{\beta} _ {\mathrm{gmm}}=\widehat{\beta} _ {\mathrm{ols}}-\left(\overline{𝑿}^{\prime} \overline{𝑿} 𝑾 \overline{𝑿}^{\prime} \overline{𝑿}\right)^{-1} 𝑹\left(𝑹^{\prime}\left(\overline{𝑿}^{\prime} \overline{𝑿} 𝑾 \overline{𝑿}^{\prime} \overline{𝑿}\right)^{-1} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta} _ {\mathrm{ols}}-𝒄\right) .
$$

This estimator depends on the weight matrix because it is over-identified.

A simple choice for weight matrix is $𝑾=\overline{𝑿}^{\prime} \overline{𝑿}$. This leads to the one-step estimator

$$
    \widehat{\beta} _ {1}=\widehat{\beta} _ {\mathrm{ols}}-\left(\overline{𝑿}^{\prime} \overline{𝑿}\right)^{-1} 𝑹\left(𝑹^{\prime}\left(\overline{𝑿}^{\prime} \overline{𝑿}\right)^{-1} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta} _ {\mathrm{ols}}-𝒄\right) .
$$

The asymptotically efficient choice sets $𝑾=\widehat{\Omega}^{-1}$ where $\widehat{\Omega}=n^{-1} \sum _ {i=1}^{n} \bar{X} _ {i}^{\prime} \widehat{e} _ {i} \widehat{e} _ {i}^{\prime} \bar{X} _ {i}$ and $\widehat{e} _ {i}=Y _ {i}-\bar{X} _ {i} \widehat{\beta} _ {1}$. This leads to the two-step estimator

$$
    \widehat{\beta} _ {2}=\widehat{\beta} _ {\mathrm{ols}}-\left(\overline{𝑿}^{\prime} \overline{𝑿} \widehat{\Omega}^{-1} \overline{𝑿}^{\prime} \overline{𝑿}\right)^{-1} 𝑹\left(𝑹^{\prime}\left(\overline{𝑿}^{\prime} \overline{𝑿} \widehat{\Omega}^{-1} \overline{𝑿}^{\prime} \overline{𝑿}\right)^{-1} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta} _ {\mathrm{ols}}-𝒄\right) .
$$

When the regressors $X$ are common across all equations the multivariate regression model can be written conveniently as in (11.3): $Y=𝑩^{\prime} X+e$ with $𝔼\left[X e^{\prime}\right]=0$. The moment restrictions can be written as the matrix system $𝔼\left[X\left(Y^{\prime}-X^{\prime} 𝑩\right)\right]=0$. Written as a vector system this is (13.24) and leads to the same restricted GMM estimators.

**Referenced equations:**

$$
    \widehat{\beta} _ {\mathrm{gmm}}=\left(𝑿^{\prime} 𝒁 \widehat{𝑺}^{-1} 𝒁^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒁 \widehat{𝑺}^{-1} 𝒁^{\prime} 𝒀 . \qquad (13.15)
$$

$$
    \widehat{\beta} _ {\mathrm{cgmm}}=\widehat{\beta} _ {\mathrm{gmm}}-\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta} _ {\mathrm{gmm}}-𝒄\right) . \qquad (13.16)
$$

$$
    Y=𝑩^{\prime} X+e \qquad (11.3)
$$

$$
    𝔼\left[\bar{X}^{\prime}(Y-\bar{X} \beta)\right]=0 . \qquad (13.24)
$$

**Note (printed slip).** The text refers to constrained GMM solutions 'as described in (13.15)'; read (13.16) in Section 13.15.

**Note (printed slip).** For the one-step restricted estimator $\widehat{\beta} _ {1}$, the text sets the weight matrix to $𝑾 = \overline{𝑿}^{\prime}\overline{𝑿}$; obtaining the displayed formula for $\widehat{\beta} _ {1}$ requires the inverse weight matrix $𝑾 = (\overline{𝑿}^{\prime}\overline{𝑿})^{-1}$.

**Note (addendum).** Mathematical completion: Under full-rank cross-equation restrictions $𝑹^{\prime}\beta = 𝒄$ ($𝑹 \in ℝ^{\bar{k} \times q}$, $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$, $1 \le q \le \bar{k}$) and $\mathop{\mathrm{rank}}\nolimits(\overline{𝑿}) = \bar{k}$, the $\bar{k}$ moments estimate $\bar{k} - q$ free parameters ($q$ overidentifying restrictions), making $\widehat{\beta} _ {\mathrm{gmm}}$ depend nontrivially on $𝑾 \gt 0$ (correcting the two printed slips: $\widehat{\beta} _ {1}$ uses $𝑾 = (\overline{𝑿}^{\prime}\overline{𝑿})^{-1}$, and (13.16) supplies the general formula). In the two-step estimator $\widehat{\beta} _ {2}$, nonsingularity of $\widehat{\Omega} = n^{-1}\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\widehat{e} _ {i}\widehat{e} _ {i}^{\prime}\bar{X} _ {i}$ requires $n \ge \bar{k}$ (since each outer product $\bar{X} _ {i}^{\prime}\widehat{e} _ {i}\widehat{e} _ {i}^{\prime}\bar{X} _ {i}$ has rank at most ${1}$), and $(\overline{𝑿}^{\prime}\overline{𝑿}\widehat{\Omega}^{-1}\overline{𝑿}^{\prime}\overline{𝑿})^{-1} = n^{-2}\widehat{𝑸} _ {\bar{X}}^{-1}\widehat{\Omega}\widehat{𝑸} _ {\bar{X}}^{-1}$ ($\widehat{𝑸} _ {\bar{X}} := n^{-1}\overline{𝑿}^{\prime}\overline{𝑿}$) reduces $\widehat{\beta} _ {2}$ to minimum distance on $\widehat{\beta} _ {\mathrm{ols}}$ with one-step residual covariance $\widehat{\Omega}$. For common regressors $Y _ {i} = 𝑩^{\prime}X _ {i} + e _ {i}$ ($𝑩 = [\beta _ {1}, \dots, \beta _ {m}] \in ℝ^{k \times m}$), setting $\beta = \mathop{\mathrm{vec}}\nolimits(𝑩) \in ℝ^{mk}$ and $\bar{X} _ {i} = 𝑰 _ {m} \otimes X _ {i}^{\prime}$ gives $\mathop{\mathrm{vec}}\nolimits(X _ {i}(Y _ {i}^{\prime} - X _ {i}^{\prime}𝑩)) = (𝑰 _ {m} \otimes X _ {i})(Y _ {i} - \bar{X} _ {i}\beta) = \bar{X} _ {i}^{\prime}(Y _ {i} - \bar{X} _ {i}\beta)$ by `Theorem A.7`.

**Note.** Section 13.18 Multivariate Regression. Source passage: Ch_13/Ch_13.md, lines 551-571; manuscript p. 427.

---

### Definition (13.19 GMM distance statistic)

**Depends on:** Definition 13.1, Definition (13.8 efficient GMM estimator), Definition (13.10 two-step GMM and weight matrix estimators), Definition (13.15 linearly constrained GMM estimator), Definition (13.15 constrained GMM covariance estimator and iterated estimator), Definition (13.16 nonlinearly constrained GMM estimator)

**Statement.**
In Section 13.14 we introduced Wald tests of the hypothesis $ℍ _ {0}: \theta=\theta _ {0}$ where $\theta=r(\beta)$ for a given function $r(\beta): ℝ^{k} \rightarrow \Theta \subset ℝ^{q}$. When $r(\beta)$ is nonlinear an alternative is to use a criterion-based statistic. This is sometimes called the GMM Distance statistic and sometimes called a LR-like statistic (the LR is for likelihood-ratio). The idea was first put forward by Newey and West (1987a).

The idea is to compare the unrestricted and restricted estimators by contrasting the criterion functions. The unrestricted estimator takes the form

$$
    \widehat{\beta} _ {\mathrm{gmm}}=\underset{\beta}{\mathop{\mathrm{argmin}}\nolimits} \widehat{J}(\beta)
$$

where

$$
    \widehat{J}(\beta)=n \bar{g} _ {n}(\beta)^{\prime} \widehat{\Omega}^{-1} \bar{g} _ {n}(\beta)
$$

is the unrestricted GMM criterion with an efficient weight matrix estimate $\widehat{\Omega}$. The minimized value of the criterion is $\widehat{J}=\widehat{J}\left(\widehat{\beta} _ {\mathrm{gmm}}\right)$.

As in Section 13.15, the estimator subject to $r(\beta)=\theta _ {0}$ is

$$
    \widehat{\beta} _ {\mathrm{cgmm}}=\underset{r(\beta)=\theta _ {0}}{\mathop{\mathrm{argmin}}\nolimits} \widetilde{J}(\beta)
$$

where

$$
    \widetilde{J}(\beta)=n \bar{g} _ {n}(\beta)^{\prime} \widetilde{\Omega}^{-1} \bar{g} _ {n}(\beta)
$$

which depends on an efficient weight matrix estimator, either $\widehat{\Omega}$ (the same as the unrestricted estimator) or $\widetilde{\Omega}$ (the iterated weight matrix from constrained estimation). The minimized value of the criterion is $\widetilde{J}=\widetilde{J}\left(\widehat{\beta} _ {\mathrm{cgmm}}\right)$.

The GMM distance (or LR-like) statistic is the difference in the criterion functions: $D=\widetilde{J}-\widehat{J}$. The distance test shares the useful feature of LR tests in that it is a natural by-product of the computation of alternative models.

**Note (addendum).** Mathematical completion: Two weighting principles govern the GMM distance statistic $D = \widetilde{J}(\widehat{\beta} _ {\mathrm{cgmm}}) - \widehat{J}(\widehat{\beta} _ {\mathrm{gmm}})$ (Newey and West (1987a); Newey and McFadden (1994, Definition (the distance metric statistic for GMM))): (1) *Necessity of efficient weighting*: Both $\widehat{J}$ and $\widetilde{J}$ must weight $\bar{g} _ {n}(\beta)$ by consistent estimators of $\Omega^{-1}$; if an arbitrary weight matrix $𝑾 \ne c\Omega^{-1}$ is used instead, the criterion difference converges under $ℍ _ {0}$ to $\sum _ {j=1}^{q}\lambda _ {j}\chi _ {1,j}^{2}$ with non-unit eigenvalues of $(𝑹^{\prime}(𝑸^{\prime}𝑾𝑸)^{-1}𝑹)^{-1}(𝑹^{\prime}𝑽 _ {\beta}(𝑾)𝑹)$ rather than $\chi _ {q}^{2}$. (2) *Common vs distinct weight matrices (*$\widetilde{\Omega} = \widehat{\Omega}$ *vs* $\widetilde{\Omega} \ne \widehat{\Omega}$): Evaluating both criteria at the *same* efficient weight matrix $\widetilde{\Omega}^{-1} = \widehat{\Omega}^{-1} \gt 0$ guarantees $D \ge 0$ in every finite sample (`Theorem 13.13`), ensures exact invariance to smooth reparameterizations of $ℍ _ {0} : r(\beta) = \theta _ {0}$, and preserves validity even under local violations of overidentifying restrictions; by contrast, when $\widetilde{\Omega} \ne \widehat{\Omega}$, $D$ can be negative in finite samples, and if $𝔼[Ze] \ne 0$ (so $\sqrt{n}\bar{g} _ {n}$ diverges at rate $\sqrt{n}$ while $\widetilde{\Omega}^{-1} - \widehat{\Omega}^{-1} = O _ {p}(n^{-1/2}){}$), the discrepancy $n\bar{g} _ {n}^{\prime}(\widetilde{\Omega}^{-1} - \widehat{\Omega}^{-1})\bar{g} _ {n} = O _ {p}(\sqrt{n})$ explodes and invalidates the $\chi _ {q}^{2}$ limit!

**Note.** Section 13.19 Distance Test. Source passage: Ch_13/Ch_13.md, lines 577-607; manuscript p. 427-428.

**Note (references).** (1) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (2) Newey, Whitney K. and Kenneth D. West (1987a): “Hypothesis testing with efficient method of moments estimation,” *International Economic Review*, 28, 777-787. · [DOI 10.2307/2526578](https://doi.org/10.2307/2526578)

---

### Theorem 13.12

**Depends on:** Definition (13.19 GMM distance statistic), Result (13.15 closed-form linearly constrained GMM estimator), Theorem 13.4, Assumption 12.2, Assumption 7.3

**Regime.** i.i.d. linear IV observations under Assumption 12.2, continuously differentiable q-dimensional restriction r(beta) = theta_0 with full-rank Jacobian under Assumption 7.3, consistent efficient weight matrix estimates, and null hypothesis H_0, inherited: Assumption 12.2, Assumption 7.3

**Delivers.** Asymptotic chi-square distribution with q degrees of freedom and asymptotic size alpha for the GMM distance test.

**Statement.**
**Theorem 13.12** Under Assumption 12.2, Assumption 7.3, and $ℍ _ {0}$, then as $n \rightarrow$ $\infty, D \xrightarrow[d]{ } \chi _ {q}^{2}$. For $c$ satisfying $\alpha=1-G _ {q}(c), ℙ\left[D\gt c \mid ℍ _ {0}\right] \longrightarrow \alpha$. The test "Reject $ℍ _ {0}$ if $D\gt c$ " has asymptotic size $\alpha$.

**Referenced equations:**

$$
    \widehat{\beta} _ {\mathrm{cgmm}}=\widehat{\beta} _ {\mathrm{gmm}}-\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta} _ {\mathrm{gmm}}-𝒄\right) . \qquad (13.16)
$$

**Proof.**
Set $\widetilde{e} _ {i}=Y _ {i}-X _ {i}^{\prime} \widehat{\beta} _ {\mathrm{cgmm}}$ and $\widehat{e} _ {i}=Y _ {i}-X _ {i}^{\prime} \widehat{\beta} _ {\mathrm{gmm}}$. By standard covariance matrix analysis $\widehat{\Omega} \underset{p}{\longrightarrow} \Omega$ and $\widetilde{\Omega} \underset{p}{\longrightarrow} \Omega$. Thus we can replace $\widehat{\Omega}$ and $\widetilde{\Omega}$ in the criteria without affecting the asymptotic distribution. In particular

$$
    \begin{aligned}
    \widetilde{J}\left(\widehat{\beta} _ {\mathrm{cgmm}}\right) & =\frac{1}{n} \widetilde{𝒆}^{\prime} 𝒁 \widetilde{\Omega}^{-1} 𝒁^{\prime} \widetilde{𝒆} \cr
    & =\frac{1}{n} \widetilde{𝒆}^{\prime} 𝒁 \widehat{\Omega}^{-1} 𝒁^{\prime} \widetilde{𝒆}+o _ {p}(1) . \qquad (13.25)
    \end{aligned}
$$

Now observe that

$$
    𝒁^{\prime} \widetilde{𝒆}=𝒁^{\prime} \widehat{𝒆}-𝒁^{\prime} 𝑿\left(\widehat{\beta} _ {\mathrm{cgmm}}-\widehat{\beta} _ {\mathrm{gmm}}\right) .
$$

Thus

$$
    \begin{aligned}
    \frac{1}{n} \widetilde{𝒆}^{\prime} 𝒁 \widehat{\Omega}^{-1} 𝒁^{\prime} \widetilde{𝒆} & =\frac{1}{n} \widehat{𝒆}^{\prime} 𝒁 \widehat{\Omega}^{-1} 𝒁^{\prime} \widehat{𝒆}-\frac{2}{n}\left(\widehat{\beta} _ {\mathrm{cgmm}}-\widehat{\beta} _ {\mathrm{gmm}}\right)^{\prime} 𝑿^{\prime} 𝒁 \widehat{\Omega}^{-1} 𝒁^{\prime} \widehat{𝒆} \cr
    & +\frac{1}{n}\left(\widehat{\beta} _ {\mathrm{cgmm}}-\widehat{\beta} _ {\mathrm{gmm}}\right)^{\prime} 𝑿^{\prime} 𝒁 \widehat{\Omega}^{-1} 𝒁^{\prime} 𝑿\left(\widehat{\beta} _ {\mathrm{cgmm}}-\widehat{\beta} _ {\mathrm{gmm}}\right) \cr
    & =\widehat{J}\left(\widehat{\beta} _ {\mathrm{gmm}}\right)+\frac{1}{n}\left(\widehat{\beta} _ {\mathrm{cgmm}}-\widehat{\beta} _ {\mathrm{gmm}}\right)^{\prime} 𝑿^{\prime} 𝒁 \widehat{\Omega}^{-1} 𝒁^{\prime} 𝑿\left(\widehat{\beta} _ {\mathrm{cgmm}}-\widehat{\beta} _ {\mathrm{gmm}}\right) \qquad (13.26)
    \end{aligned}
$$

where the second equality holds because $𝑿^{\prime} 𝒁 \widehat{\Omega}^{-1} 𝒁^{\prime} \widehat{𝒆}=0$ is the first-order condition for $\widehat{\beta} _ {\mathrm{gmm}}$. By (13.16) and Theorem 13.4, under $ℍ _ {0}$

$$
    \begin{aligned}
    \sqrt{n}\left(\widehat{\beta} _ {\mathrm{cgmm}}-\widehat{\beta} _ {\mathrm{gmm}}\right) & =-\left(𝑿^{\prime} 𝒁 \Omega^{-1} 𝒁^{\prime} 𝑿\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑿^{\prime} 𝒁 \Omega^{-1} 𝒁^{\prime} 𝑿\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime} \sqrt{n}\left(\widehat{\beta} _ {\mathrm{gmm}}-\beta\right)+o _ {p}(1) \cr
    & \xrightarrow[d]{ }\left(𝑸^{\prime} \Omega^{-1} 𝑸\right)^{-1} 𝑹 Z \qquad (13.27)
    \end{aligned}
$$

where

$$
    \begin{aligned}
    Z & \sim \mathrm{\nobreakspace N}\left(0, 𝑽 _ {𝑹}\right)  \qquad (13.28)\cr
    𝑽 _ {𝑹} & =\left(𝑹 𝑽^{\prime}\left(𝑸^{\prime} \Omega^{-1} 𝑸\right)^{-1} 𝑹\right)^{-1} .
    \end{aligned}
$$

Putting together (13.25), (13.26), (13.27) and (13.28),

$$
    \begin{aligned}
    D & =\widetilde{J}\left(\widehat{\beta} _ {\mathrm{cgmm}}\right)-\widehat{J}\left(\widehat{\beta} _ {\mathrm{gmm}}\right) \cr
    & =\sqrt{n}\left(\widehat{\beta} _ {\mathrm{cgmm}}-\widehat{\beta} _ {\mathrm{gmm}}\right)^{\prime} \frac{1}{n} 𝑿^{\prime} 𝒁 \widehat{\Omega}^{-1} \frac{1}{n} 𝒁^{\prime} 𝑿 \sqrt{n}\left(\widehat{\beta} _ {\mathrm{cgmm}}-\widehat{\beta} _ {\mathrm{gmm}}\right) \cr
    & \xrightarrow[d]{ } Z^{\prime} 𝑽 _ {𝑹}^{-1} Z \sim \chi _ {q}^{2}
    \end{aligned}
$$

because $𝑽 _ {𝑹}\gt0$ and Z is $q \times 1$.

**Note (printed slip).** In (13.28) of the proof, the covariance formula prints $𝑽 _ {𝑹} = (𝑹𝑽^{\prime}(𝑸^{\prime}\Omega^{-1}𝑸)^{-1}𝑹)^{-1}$ with a spurious $𝑽$; read $𝑽 _ {𝑹} = (𝑹^{\prime}(𝑸^{\prime}\Omega^{-1}𝑸)^{-1}𝑹)^{-1}$.

**Note (addendum).** Mathematical completion (completing the nonlinear expansion and covariance-replacement step in the proof): Assume `Assumption 12.2` (including ${\Omega \gt 0}$ and $𝔼[Z e] = 0$), `Assumption 7.3` ($r : ℝ^{k} \to ℝ^{q}$ with $1 \le q \le k$, $C^{1}$ near $\beta$, and $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$ for $𝑹 = \frac{\partial}{\partial\beta}r(\beta)^{\prime}$), that $\widehat{\beta} _ {\mathrm{cgmm}}$ exists, i.e. attains $\min _ {r(b) = \theta _ {0}}\widetilde{J}(b)$, with probability tending to one (a closed constraint set does not guarantee this: for $r(b) = b _ {1} - e^{b _ {2}}$, $X = (1, D)^{\prime}$ with $D$ the indicator of $W _ {1} \gt 0$, and $Z = (1, W _ {1}, W _ {2})^{\prime}$, on a subevent of $\lbrace D _ {1} = \cdots = D _ {n} = 0\rbrace$ with positive probability for every $n$ the criterion depends on $b$ only through $b _ {1}$ and is minimized at some $b _ {1} \le 0$, so no constrained minimizer exists), $\widehat{\Omega} \xrightarrow{p} \Omega$, $\widetilde{\Omega} \xrightarrow{p} \Omega$, $\alpha \in (0, 1)$, and $ℍ _ {0} : r(\beta) = \theta _ {0}$. Three steps make the printed proof in Section 13.28 completely rigorous for *nonlinear* $r(\beta)$: (1) *Justification of (13.25)*: Applying `Theorem 13.11` to $r _ {\theta _ {0}}(b) := r(b) - \theta _ {0}$ gives $\widehat{\beta} _ {\mathrm{cgmm}} - \beta = O _ {p}(n^{-1/2})$, so $n^{-1/2}𝒁^{\prime}\widetilde{𝒆} = n^{-1/2}𝒁^{\prime}𝒆 - (n^{-1}𝒁^{\prime}𝑿)\sqrt{n}(\widehat{\beta} _ {\mathrm{cgmm}} - \beta) = O _ {p}(1)$ under $ℍ _ {0}$ and $𝔼[Z e] = 0$; since $\Vert\widetilde{\Omega}^{-1} - \widehat{\Omega}^{-1}\Vert \xrightarrow{p} 0$ (`Theorem 6.6`), $\vert n^{-1}\widetilde{𝒆}^{\prime}𝒁(\widetilde{\Omega}^{-1} - \widehat{\Omega}^{-1})𝒁^{\prime}\widetilde{𝒆}\vert \le \Vert n^{-1/2}𝒁^{\prime}\widetilde{𝒆}\Vert^{2}\Vert\widetilde{\Omega}^{-1} - \widehat{\Omega}^{-1}\Vert = O _ {p}(1)o _ {p}(1) = o _ {p}(1)$, establishing (13.25). (2) *Nonlinear replacement for (13.16) in (13.27)*: The printed proof invokes linear (13.16), whereas `Theorem 13.12` allows nonlinear $r$; by the KKT/MVT linearization proved in `Theorem 13.11` (with $𝑾 = \Omega^{-1}$, so $𝑽 _ {\beta} = (𝑸^{\prime}\Omega^{-1}𝑸)^{-1}$) and $\sqrt{n}(\widehat{\beta} _ {\mathrm{gmm}} - \beta) = 𝑽 _ {\beta}𝑸^{\prime}\Omega^{-1}(n^{-1/2}𝒁^{\prime}𝒆) + o _ {p}(1)$, subtracting unconstrained from constrained expansions gives $\sqrt{n}(\widehat{\beta} _ {\mathrm{cgmm}} - \widehat{\beta} _ {\mathrm{gmm}}) = -𝑽 _ {\beta}𝑹(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1}𝑹^{\prime}\sqrt{n}(\widehat{\beta} _ {\mathrm{gmm}} - \beta) + o _ {p}(1) \xrightarrow{d} 𝑽 _ {\beta}𝑹Z$ where $Z := -(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1}𝑹^{\prime}U _ {\beta} \sim \mathrm{N}(0, 𝑽 _ {𝑹})$ for $U _ {\beta} \sim \mathrm{N}(0, 𝑽 _ {\beta})$ and $𝑽 _ {𝑹} := (𝑹^{\prime}(𝑸^{\prime}\Omega^{-1}𝑸)^{-1}𝑹)^{-1} \gt 0$ (correcting the typo in (13.28) and noting $-Z \stackrel{d}{=} Z$). (3) $\chi _ {q}^{2}$ *limit, Wald equivalence, and size* $\alpha$: Since $\widehat{𝑸}^{\prime}\widehat{\Omega}^{-1}\widehat{𝑸} \xrightarrow{p} 𝑽 _ {\beta}^{-1}$, (13.26) and `Theorem 6.7` yield $D = W + o _ {p}(1) \xrightarrow{d} (𝑽 _ {\beta}𝑹Z)^{\prime}𝑽 _ {\beta}^{-1}(𝑽 _ {\beta}𝑹Z) = Z^{\prime}(𝑹^{\prime}𝑽 _ {\beta}𝑹)Z = Z^{\prime}𝑽 _ {𝑹}^{-1}Z \sim \chi _ {q}^{2}$ (`Theorem 5.3`, item 5; Newey and McFadden (1994, Theorem 9.2)), and continuity of $G _ {q}$ at $c = G _ {q}^{-1}(1 - \alpha)$ gives $ℙ[D \gt c \mid ℍ _ {0}] \to \alpha$.

**Note.** Section 13.28 gives the proof for a linear restriction using (13.16), which depends on Exercise 13.6, marked UNVERIFIED (an exercise posed without a solution). Section 13.19 Distance Test. Source passage: Ch_13/Ch_13.md, lines 611-611; proof lines 880-933; manuscript p. 428.

**Note (references).** (1) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch13/OveridTestsAndNonlinearGMM.lean#L1330-L1463). Also: [`theorem_13_12`](../../../lean/Hansen_METRICS/Ch13/OveridTestsAndNonlinearGMM.lean#L1281-L1328)

---

### Theorem 13.13

**Depends on:** Definition (13.19 GMM distance statistic), Definition (13.14 GMM Wald statistic), Result (13.15 efficient linearly constrained GMM estimator), Definition (13.12 GMM covariance matrix estimators and standard errors)

**Regime.** Deterministic finite-sample comparison of unrestricted and constrained efficient GMM criteria evaluated with a common positive definite covariance matrix estimate Omega_tilde = Omega_hat. No moment condition.

**Delivers.** Non-negativity D >= 0 of the GMM distance statistic under a common weight matrix and exact equality D = W with the Wald statistic under linear hypotheses.

**Statement.**
**Theorem 13.13** If $\widetilde{\Omega}=\widehat{\Omega}$ then $D \geq 0$. Furthermore, if $r$ is linear in $\beta$ then $D$ equals the Wald statistic.

**Referenced equations:**

$$
    \widehat{\beta} _ {\mathrm{cgmm}}=\widehat{\beta} _ {\mathrm{gmm}}-\widehat{𝑽} _ {\beta} 𝑹\left(𝑹^{\prime} \widehat{𝑽} _ {\boldsymbol{\beta}} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta} _ {\mathrm{gmm}}-𝒄\right) \qquad (13.19)
$$

$$
    \widehat{𝑽} _ {\beta}=\left(\widehat{𝑸}^{\prime} \widehat{\Omega}^{-1} \widehat{𝑸}\right)^{-1}=\left(\left(\frac{1}{n} 𝑿^{\prime} 𝒁\right) \widehat{\Omega}^{-1}\left(\frac{1}{n} 𝒁^{\prime} 𝑿\right)\right)^{-1} . \qquad (13.11)
$$

**Proof.**
The statement that $\widetilde{\Omega}=\widehat{\Omega}$ implies $D \geq 0$ follows from the fact that in this case the criterion functions $\widehat{J}(\beta)=\widetilde{J}(\beta)$ are identical so the constrained minimum cannot be smaller than the unconstrained. The statement that linear hypotheses and $\widetilde{\Omega}=\widehat{\Omega}$ implies $D=W$ follows from applying the expression for the constrained GMM estimator (13.19) and using the covariance matrix formula (13.11).

**Note (addendum).** Mathematical completion (complete deterministic proof and $\text{negative-}D$ counterexample when $\widetilde{\Omega} \ne \widehat{\Omega}$): (1) *Non-negativity* $D \ge 0$: Requires only that $\widetilde{\Omega} = \widehat{\Omega} \gt 0$ and minimizers $\widehat{\beta} _ {\mathrm{gmm}} \in \mathop{\mathrm{argmin}}\nolimits _ {b \in ℝ^{k}}\widehat{J}(b)$ and $\widehat{\beta} _ {\mathrm{cgmm}} \in \mathop{\mathrm{argmin}}\nolimits _ {r(b) = \theta _ {0}}\widehat{J}(b)$ exist (holding for arbitrary nonlinear moments $g _ {i}(\beta)$ and arbitrary constraints $r(\beta) = \theta _ {0}$): since $\lbrace b \in ℝ^{k} : r(b) = \theta _ {0}\rbrace \subseteq ℝ^{k}$, $\widehat{J}(\widehat{\beta} _ {\mathrm{gmm}}) \le \widehat{J}(\widehat{\beta} _ {\mathrm{cgmm}}) = \widetilde{J}(\widehat{\beta} _ {\mathrm{cgmm}})$, so $D = \widetilde{J}(\widehat{\beta} _ {\mathrm{cgmm}}) - \widehat{J}(\widehat{\beta} _ {\mathrm{gmm}}) \ge 0$. Counterexample when $\widetilde{\Omega} \ne \widehat{\Omega}$: in any overidentified sample with $\widehat{J}(\widehat{\beta} _ {\mathrm{gmm}}) \gt 0$ where $r(\widehat{\beta} _ {\mathrm{gmm}}) = \theta _ {0}$ holds in sample (so $\widehat{\beta} _ {\mathrm{cgmm}} = \widehat{\beta} _ {\mathrm{gmm}}$) and $\widetilde{\Omega} = 2\widehat{\Omega}$, $D = \frac{1}{2}\widehat{J}(\widehat{\beta} _ {\mathrm{gmm}}) - \widehat{J}(\widehat{\beta} _ {\mathrm{gmm}}) = -\frac{1}{2}\widehat{J}(\widehat{\beta} _ {\mathrm{gmm}}) \lt 0$. (2) *Exact finite-sample equality* $D = W$ *for linear hypotheses*: Requires the linear IV model (`Definition (13.5 overidentified linear IV moment model)`), $\widetilde{\Omega} = \widehat{\Omega} \gt 0$, $\mathop{\mathrm{rank}}\nolimits(𝒁^{\prime}𝑿) = k$ (so $\widehat{𝑽} _ {\beta} = (\widehat{𝑸}^{\prime}\widehat{\Omega}^{-1}\widehat{𝑸})^{-1} \gt 0$ in (13.11)), $r(\beta) = 𝑹^{\prime}\beta$ with $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$, and that $W$ uses the *same* $\widehat{\Omega}$ inside $\widehat{𝑽} _ {\theta} = 𝑹^{\prime}\widehat{𝑽} _ {\beta}𝑹$. Under $\widetilde{\Omega} = \widehat{\Omega}$, (13.26) holds *identically* without $o _ {p}(1)$ remainder: $D = n(\widehat{\beta} _ {\mathrm{cgmm}} - \widehat{\beta} _ {\mathrm{gmm}})^{\prime}\widehat{𝑽} _ {\beta}^{-1}(\widehat{\beta} _ {\mathrm{cgmm}} - \widehat{\beta} _ {\mathrm{gmm}})$; substituting $\widehat{\beta} _ {\mathrm{cgmm}} - \widehat{\beta} _ {\mathrm{gmm}} = -\widehat{𝑽} _ {\beta}𝑹(𝑹^{\prime}\widehat{𝑽} _ {\beta}𝑹)^{-1}(𝑹^{\prime}\widehat{\beta} _ {\mathrm{gmm}} - \theta _ {0})$ from (13.19) (`Result (13.15 efficient linearly constrained GMM estimator)`) gives $D = n(𝑹^{\prime}\widehat{\beta} _ {\mathrm{gmm}} - \theta _ {0})^{\prime}(𝑹^{\prime}\widehat{𝑽} _ {\beta}𝑹)^{-1}(𝑹^{\prime}\widehat{𝑽} _ {\beta}𝑹)(𝑹^{\prime}\widehat{𝑽} _ {\beta}𝑹)^{-1}(𝑹^{\prime}\widehat{\beta} _ {\mathrm{gmm}} - \theta _ {0}) = n(𝑹^{\prime}\widehat{\beta} _ {\mathrm{gmm}} - \theta _ {0})^{\prime}\widehat{𝑽} _ {\theta}^{-1}(𝑹^{\prime}\widehat{\beta} _ {\mathrm{gmm}} - \theta _ {0}) = W$.

**Note.** Section 13.19 proves both assertions in the paragraph immediately following the theorem. The proof of the linear-hypothesis equality invokes (13.19), which depends on Exercise 13.7 and Exercise 13.6, both marked UNVERIFIED (exercises posed without solutions). Section 13.19 Distance Test. Source passage: Ch_13/Ch_13.md, lines 619-619; proof lines 621-621; manuscript p. 428.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch13/OveridTestsAndNonlinearGMM.lean#L1551-L1582). Also: [`theorem_13_13_distance_nonneg`](../../../lean/Hansen_METRICS/Ch13/OveridTestsAndNonlinearGMM.lean#L1510-L1549)

---

### Definition (13.20 continuously-updated GMM estimator)

**Depends on:** Definition 13.1, Definition (13.3 method of moments estimator)

**Statement.**
An alternative to the two-step GMM estimator can be constructed by letting the weight matrix be an explicit function of $\beta$. These leads to the criterion function

$$
    J(\beta)=n \bar{g} _ {n}(\beta)^{\prime}\left(\frac{1}{n} \sum _ {i=1}^{n} g _ {i}(\beta) g _ {i}(\beta)^{\prime}\right)^{-1} \bar{g} _ {n}(\beta) .
$$

The $\widehat{\beta}$ which minimizes this function is called the **continuously-updated GMM (CU-GMM) estimator** and was introduced by L. Hansen, Heaton and Yaron (1996).

**Note (addendum).** Mathematical completion: Writing $\widehat{\Omega}(\beta) := n^{-1}\sum _ {i=1}^{n}g _ {i}(\beta)g _ {i}(\beta)^{\prime}$ and $\widehat{\Omega}^{\ast}(\beta) := \widehat{\Omega}(\beta) - \bar{g} _ {n}(\beta)\bar{g} _ {n}(\beta)^{\prime}$, well-posedness of $J _ {\mathrm{cu}}(\beta) = n\bar{g} _ {n}(\beta)^{\prime}\widehat{\Omega}(\beta)^{-1}\bar{g} _ {n}(\beta)$ requires $\widehat{\Omega}(\beta) \gt 0$ on $B$ ($n \ge \ell$). Three key properties distinguish CU-GMM (Hansen, Heaton, and Yaron (1996)) from two-step and iterated GMM: (1) *Centering invariance*: By Sherman–Morrison, $J _ {\mathrm{cu}}^{\ast}(\beta) := n\bar{g} _ {n}(\beta)^{\prime}\widehat{\Omega}^{\ast}(\beta)^{-1}\bar{g} _ {n}(\beta) = \frac{J _ {\mathrm{cu}}(\beta)}{1 - J _ {\mathrm{cu}}(\beta)/n}$ (for $J _ {\mathrm{cu}}(\beta) \lt n$), a strictly increasing transformation on $[0, n)$, so centered and uncentered CU-GMM have *identical* minimizers! (2) *Transformation and reparameterization invariance*: Replacing $g _ {i}(\beta)$ by $𝑨(\beta)g _ {i}(\beta)$ for any nonsingular parameter-dependent matrix $𝑨(\beta) \in ℝ^{\ell \times \ell}$ leaves $J _ {\mathrm{cu}}(\beta)$ identically unchanged (and in linear IV, CU-GMM is invariant to normalization of structural equations, akin to LIML in `Definition (12.13 limited information maximum likelihood estimator)`). (3) *FOC score adjustment and higher-order bias removal*: Differentiating $\widehat{\Omega}(\beta)^{-1}$ via $\frac{\partial}{\partial\beta _ {j}}\widehat{\Omega}(\beta)^{-1} = -\widehat{\Omega}(\beta)^{-1}(\frac{\partial}{\partial\beta _ {j}}\widehat{\Omega}(\beta))\widehat{\Omega}(\beta)^{-1}$ (`Theorem A.6`) yields the CU-GMM FOC $\bigl(\frac{\partial}{\partial\beta _ {j}}\bar{g} _ {n}(\widehat{\beta})\bigr)^{\prime}\widehat{\Omega}(\widehat{\beta})^{-1}\bar{g} _ {n}(\widehat{\beta}) - \bigl(\frac{1}{n}\sum _ {i=1}^{n}\frac{\partial g _ {i}(\widehat{\beta})}{\partial\beta _ {j}}g _ {i}(\widehat{\beta})^{\prime}\widehat{\Omega}(\widehat{\beta})^{-1}\bar{g} _ {n}(\widehat{\beta})\bigr)^{\prime}\widehat{\Omega}(\widehat{\beta})^{-1}\bar{g} _ {n}(\widehat{\beta}) = 0$ ($j = 1, \dots, k$). Under regularity conditions, the second term is $O _ {p}(n^{-1})$ so CU-GMM retains the first-order efficient limit $\mathrm{N}(0, (𝑸^{\prime}\Omega^{-1}𝑸)^{-1})$, while in the $O(n^{-1})$ stochastic expansion it *exactly cancels* the correlation bias between the sample Jacobian $\frac{\partial}{\partial\beta^{\prime}}\bar{g} _ {n}(\beta _ {0})$ (and weight derivative $\partial\widehat{𝑾}/\partial\beta$) and $\bar{g} _ {n}(\beta _ {0})$, eliminating the $O((\ell - k)/n)$ many-moment bias of two-step/iterated GMM at the cost of heavier finite-sample tails (Newey and Smith (2004, Theorem 2.1); Newey and Smith (2004, Theorem 4.2); Newey and Windmeijer (2009, Theorem 1)).

**Note.** Section 13.20 Continuously-Updated GMM. Source passage: Ch_13/Ch_13.md, lines 631-637; manuscript p. 429.

**Note (references).** (1) Hansen, Lars Peter, John Heaton, and A. Yaron (1996): “Finite sample properties of some alternative GMM estimators,” *Journal of Business and Economic Statistics*, 14, 262-280. · [DOI 10.1080/07350015.1996.10524656](https://doi.org/10.1080/07350015.1996.10524656) (2) Newey, Whitney K. and Frank Windmeijer (2009): “Generalized method of moments with many weak moment conditions,” *Econometrica*, 77, 687-719. · [DOI 10.3982/ecta6224](https://doi.org/10.3982/ecta6224) (3) Newey, Whitney K. and Richard J. Smith (2004): “Higher order properties of GMM and generalized empirical likelihood estimators,” *Econometrica*, 72, 219-255. · [DOI 10.1111/j.1468-0262.2004.00482.x](https://doi.org/10.1111/j.1468-0262.2004.00482.x)

---

### Definition (13.21 GMM overidentification statistic)

**Depends on:** Definition 13.1, Definition (13.8 efficient GMM estimator), Definition (13.10 two-step GMM and weight matrix estimators)

**Statement.**
Note that $\bar{g} _ {n} \xrightarrow[p]{ } 𝔼[Z e]$ and thus $\bar{g} _ {n}$ can be used to assess the hypothesis $𝔼[Z e]=0$. Assuming that an efficient weight matrix estimator is used the criterion function at the parameter estimator is $J=$ $J\left(\widehat{\beta} _ {\mathrm{gmm}}\right)=n \bar{g} _ {n}^{\prime} \widehat{\Omega}^{-1} \bar{g} _ {n}$. This is a quadratic form in $\bar{g} _ {n}$ and is thus a natural test statistic for $ℍ _ {0}: 𝔼[Z e]=0$. Note that we assume that the criterion function is constructed with an efficient weight matrix estimator. This is important for the distribution theory.

**Note (addendum).** Mathematical completion: Here $\bar{g} _ {n}$ denotes $\bar{g} _ {n}(\widehat{\beta} _ {\mathrm{gmm}}) = n^{-1}𝒁^{\prime}(𝒀 - 𝑿\widehat{\beta} _ {\mathrm{gmm}})$ evaluated at an efficient GMM estimator $\widehat{\beta} _ {\mathrm{gmm}}$, and $\widehat{\Omega} \xrightarrow{p} \Omega$ (without arbitrary scalar rescaling, since multiplying $\widehat{\Omega}^{-1}$ by $c \gt 0$ multiplies $J$ by $c$). Three properties are essential: (1) When $\ell = k$ and $\det(𝒁^{\prime}𝑿) \ne 0$, $\bar{g} _ {n}(\widehat{\beta} _ {\mathrm{gmm}}) = 0$ makes $J = 0$ identically, so $J$ is informative only when $\ell \gt k$. (2) Using a non-efficient weight matrix $\widehat{𝑾} \xrightarrow{p} 𝑾 \ne c\Omega^{-1}$ inside $n\bar{g} _ {n}(\widehat{\beta} _ {\mathrm{gmm}})^{\prime}\widehat{𝑾}\bar{g} _ {n}(\widehat{\beta} _ {\mathrm{gmm}})$ fails to produce a $\chi _ {\ell - k}^{2}$ null limit (recovering $\chi _ {\ell - k}^{2}$ from a one-step estimator requires projecting with an idempotent generalized inverse; Newey and McFadden (1994, Result (the overidentification statistic from a subset of moments))). (3) Rejecting $ℍ _ {0}$ via $J$ tests whether *there exists any* $\beta \in ℝ^{k}$ with $𝔼[Z(Y - X^{\prime}\beta)] = 0$: $J$ is consistent against violations $𝔼[Ze] = \mu _ {g} \notin \mathop{\mathrm{col}}\nolimits(𝑸)$, but has asymptotic power equal only to size $\alpha$ against violations $\mu _ {g} = 𝑸\delta \in \mathop{\mathrm{col}}\nolimits(𝑸)$, which are absorbed into the pseudo-true shift $\beta + \delta$ (Newey (1985)).

**Note.** Section 13.21 OverIdentification Test. Source passage: Ch_13/Ch_13.md, lines 651-651; manuscript p. 429.

**Note (references).** (1) Newey, Whitney K. (1985): “Generalized method of moments specification testing,” *Journal of Econometrics*, 29, 229-256. · [DOI 10.1016/0304-4076(85)90154-x](https://doi.org/10.1016/0304-4076%2885%2990154-x) (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

---

[Previous part](part_03.md) · [Next part](part_05.md)
