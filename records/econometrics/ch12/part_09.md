[Econometrics: records](../README.md) / [`ch12`](../ch12.md) / part 9 of 14

### Definition (12.28 control function regression)

**Depends on:** Definition (12.4 exogenous regressor and partitioned structural equation), Definition (12.7 linear reduced form and least squares estimators)

**Statement.**
The structural and reduced form equations for the standard IV model are

$$
    \begin{gathered}
    Y=X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+e \cr
    X _ {2}=\Gamma _ {12}^{\prime} Z _ {1}+\Gamma _ {22}^{\prime} Z _ {2}+u _ {2} .
    \end{gathered}
$$

Since the instrumental variable assumption specifies that $𝔼[Z e]=0, X _ {2}$ is endogenous (correlated with $e)$ if $u _ {2}$ and $e$ are correlated. We can therefore consider the linear projection of $e$ on $u _ {2}$

$$
    \begin{aligned}
    e & =u _ {2}^{\prime} \alpha+\nu \cr
    \alpha & =\left(𝔼\left[u _ {2} u _ {2}^{\prime}\right]\right)^{-1} 𝔼\left[u _ {2} e\right] \cr
    𝔼\left[u _ {2} \nu\right] & =0 .
    \end{aligned}
$$

Substituting this into the structural form equation we find

$$
    \begin{aligned}
    Y & =X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+u _ {2}^{\prime} \alpha+\nu  \qquad (12.59)\cr
    𝔼\left[X _ {1} \nu\right] & =0 \cr
    𝔼\left[X _ {2} \nu\right] & =0 \cr
    𝔼\left[u _ {2} \nu\right] & =0 .
    \end{aligned}
$$

Notice that $X _ {2}$ is uncorrelated with $\nu$. This is because $X _ {2}$ is correlated with $e$ only through $u _ {2}$, and $\nu$ is the error after $e$ has been projected orthogonal to $u _ {2}$.

If $u _ {2}$ were observed we could then estimate (12.59) by least squares. Since it is not observed we estimate it by the reduced-form residual $\widehat{u} _ {2 i}=X _ {2 i}-\widehat{\Gamma} _ {12}^{\prime} Z _ {1 i}-\widehat{\Gamma} _ {22}^{\prime} Z _ {2 i}$. Then the coefficients $\left(\beta _ {1}, \beta _ {2}, \alpha\right)$ can be estimated by least squares of $Y$ on $\left(X _ {1}, X _ {2}, \widehat{u} _ {2}\right)$. We can write this as

$$
    Y _ {i}=X _ {i}^{\prime} \widehat{\beta}+\widehat{u} _ {2 i}^{\prime} \widehat{\alpha}+\widehat{\nu} _ {i} \qquad (12.60)
$$

or in matrix notation as

$$
    𝒀=𝑿 \widehat{\beta}+\widehat{𝑼} _ {2} \widehat{\alpha}+\widehat{\boldsymbol{\nu}} .
$$

This turns out to be an alternative algebraic expression for the 2SLS estimator.

**Note (addendum).** Mathematical completion: Under `Assumption 12.1` together with $\Sigma _ {22} := 𝔼[u _ {2}u _ {2}^{\prime}] \gt 0$ (ruling out exact linear predictability of any component of $X _ {2}$ from $Z$), the population control-function coefficient $\alpha = \Sigma _ {22}^{-1}𝔼[u _ {2}e]$ in (12.59) is uniquely defined (`Theorem 2.9`), and the orthogonality conditions $𝔼[X _ {1}\nu] = 0$ and $𝔼[X _ {2}\nu] = 0$ follow purely from linear projection algebra without any conditional-distribution assumptions: since $X _ {1} = Z _ {1}$ is a subvector of $Z$ and $\nu = e - u _ {2}^{\prime}\alpha$, we have $𝔼[Z\nu] = 𝔼[Ze] - 𝔼[Zu _ {2}^{\prime}]\alpha = 0 - 0 = 0$ (hence $𝔼[X _ {1}\nu] = 0$) and $𝔼[X _ {2}\nu] = \Gamma _ {12}^{\prime}𝔼[Z _ {1}\nu] + \Gamma _ {22}^{\prime}𝔼[Z _ {2}\nu] + 𝔼[u _ {2}\nu] = 0 + 0 + 0 = 0$! Importantly, this pure-projection equivalence holds *specifically because (12.59) is linear in* $(X _ {1}, X _ {2}, u _ {2})$; in nonlinear or limited-dependent-variable control-function models (Rivers and Vuong (1988, Section 2); Imbens and Newey (2009, Theorem 1); Wooldridge (2015, Section 2)), replacing IV with a control function requires the much stronger conditional mean/independence assumptions $𝔼[e \mid X, Z] = 𝔼[e \mid u _ {2}]$ (or $e \perp Z \mid u _ {2}$) and functional-form linearity of $𝔼[e \mid u _ {2}] = u _ {2}^{\prime}\alpha$.

**Note.** Defines the population control function projection $e = u _ 2'\alpha + \nu$ in (12.59) and the two-step control function OLS regression $Y _ i = X _ i'\widehat{\beta} + \widehat{u} _ {2i}'\widehat{\alpha} + \widehat{\nu} _ i$ in (12.60). Section 12.28 Control Function Regression. Source passage: Ch_12/Ch_12.md, lines 1855-1899; manuscript p. 370.

**Note (references).** (1) Imbens, Guido W. and Whitney K. Newey (2009): “Identification and estimation of triangular simultaneous equations models without additivity,” *Econometrica*, 77, 1481-1512. · [DOI 10.3982/ecta7108](https://doi.org/10.3982/ecta7108) (2) Rivers, Douglas and Quang H. Vuong (1988): “Limited information estimators and exogeneity tests for simultaneous probit models,” *Journal of Econometrics*, 39, 347-366. · [DOI 10.1016/0304-4076(88)90063-2](https://doi.org/10.1016/0304-4076%2888%2990063-2) (3) Wooldridge, Jeffrey M. (2015): “Control function methods in applied econometrics,” *Journal of Human Resources*, 50, 420-445. · [DOI 10.3368/jhr.50.2.420](https://doi.org/10.3368/jhr.50.2.420)

---

### Result (12.28 algebraic equivalence of control function OLS and 2SLS)

**Depends on:** Definition (12.12 projection-matrix and fitted-value representations of 2SLS), Definition (12.28 control function regression)

**Regime.** deterministic sample algebra; full-rank design matrices in (12.60) and (12.31)

**Delivers.** exact algebraic identity beta_hat = beta_hat_2sls between the control function OLS slope estimator and 2SLS

**Statement.**
Again, what we have found is that OLS estimation of equation (12.60) yields algebraically the 2SLS estimator $\widehat{\beta} _ {2 \mathrm{sls}}$.

**Referenced equations:**

$$
    Y _ {i}=X _ {i}^{\prime} \widehat{\beta}+\widehat{u} _ {2 i}^{\prime} \widehat{\alpha}+\widehat{\nu} _ {i} \qquad (12.60)
$$

$$
    𝑷 _ {𝒁}=𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} \qquad (12.30)
$$

$$
    \widehat{\beta} _ {2 \mathrm{sls}}=\left(𝑿^{\prime} 𝑷 _ {𝒁} 𝑿\right)^{-1} 𝑿^{\prime} 𝑷 _ {𝒁} 𝒀 _ {1} . \qquad (12.31)
$$

**Proof.**
Indeed, we now show that $\widehat{\beta}=\widehat{\beta} _ {2 \text { sls }}$. First, note that the reduced form residual can be written as

$$
    \widehat{𝑼} _ {2}=\left(𝑰 _ {n}-𝑷 _ {𝒁}\right) 𝑿 _ {2}
$$

where $𝑷 _ {𝒁}$ is defined in (12.30). By the FWL representation

$$
    \widehat{\beta}=\left(\widetilde{𝑿}^{\prime} \widetilde{𝑿}\right)^{-1}\left(\widetilde{𝑿}^{\prime} 𝒀\right) \qquad (12.61)
$$

where $\widetilde{𝑿}=\left[\widetilde{𝑿} _ {1}, \widetilde{𝑿} _ {2}\right]$ with

$$
    \widetilde{𝑿} _ {1}=𝑿 _ {1}-\widehat{𝑼} _ {2}\left(\widehat{𝑼} _ {2}^{\prime} \widehat{𝑼} _ {2}\right)^{-1} \widehat{𝑼} _ {2}^{\prime} 𝑿 _ {1}=𝑿 _ {1}
$$

(since $\widehat{𝑼} _ {2}^{\prime} 𝑿 _ {1}=0$ ) and

$$
    \begin{aligned}
    \widetilde{𝑿} _ {2} & =𝑿 _ {2}-\widehat{𝑼} _ {2}\left(\widehat{𝑼} _ {2}^{\prime} \widehat{𝑼} _ {2}\right)^{-1} \widehat{𝑼} _ {2}^{\prime} 𝑿 _ {2} \cr
    & =𝑿 _ {2}-\widehat{𝑼} _ {2}\left(𝑿 _ {2}^{\prime}\left(𝑰 _ {n}-𝑷 _ {𝒁}\right) 𝑿 _ {2}\right)^{-1} 𝑿 _ {2}^{\prime}\left(𝑰 _ {n}-𝑷 _ {𝒁}\right) 𝑿 _ {2} \cr
    & =𝑿 _ {2}-\widehat{𝑼} _ {2} \cr
    & =𝑷 _ {𝒁} 𝑿 _ {2} .
    \end{aligned}
$$

Thus $\widetilde{𝑿}=\left[𝑿 _ {1}, 𝑷 _ {𝒁} 𝑿 _ {2}\right]=𝑷 _ {𝒁} 𝑿$. Substituted into (12.61) we find

$$
    \widehat{\beta}=\left(𝑿^{\prime} 𝑷 _ {𝒁} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝑷 _ {𝒁} 𝒀\right)=\widehat{\beta} _ {2 \mathrm{sls}}
$$

which is (12.31) as claimed.

**Note (addendum).** Mathematical completion: Exact finite-sample rank hypotheses for the algebraic identity $\widehat{\beta} = \widehat{\beta} _ {2\mathrm{sls}}$ between control-function OLS (12.60) and 2SLS (12.31) are $𝒁^{\prime}𝒁 \gt 0$ ($\mathop{\mathrm{rank}}\nolimits(𝒁) = \ell$), $\mathop{\mathrm{rank}}\nolimits(𝑷 _ {𝒁}𝑿) = k$ (so $𝑿^{\prime}𝑷 _ {𝒁}𝑿 \gt 0$), *and* nonsingularity of the reduced-form residual cross-product $\widehat{𝑼} _ {2}^{\prime}\widehat{𝑼} _ {2} = 𝑿 _ {2}^{\prime}(𝑰 _ {n} - 𝑷 _ {𝒁})𝑿 _ {2} \gt 0$ (which requires $n \ge \ell + k _ {2}$ and $\mathop{\mathrm{col}}\nolimits(𝑿 _ {2}) \cap \mathop{\mathrm{col}}\nolimits(𝒁) = \lbrace0\rbrace$; counterexample if $\widehat{𝑼} _ {2}^{\prime}\widehat{𝑼} _ {2} \gt 0$ fails: when $n = \ell = k$ with invertible $𝒁$ and $𝒁^{\prime}𝑿$, $𝑷 _ {𝒁} = 𝑰 _ {n}$ so $\widehat{\beta} _ {2\mathrm{sls}} = (𝑿^{\prime}𝑿)^{-1}𝑿^{\prime}𝒀$ is uniquely defined, whereas $\widehat{𝑼} _ {2} = 0$ makes the $(k + k _ {2})$-column control-function design $[𝑿, \widehat{𝑼} _ {2}]$ singular!). On the domain where all three matrices are positive definite, note that $𝑿 _ {1} = 𝒁 _ {1}$ gives $\widehat{𝑼} _ {2}^{\prime}𝑿 _ {1} = 𝑿 _ {2}^{\prime}(𝑰 _ {n} - 𝑷 _ {𝒁})𝒁 _ {1} = 0$, and idempotence $(𝑰 _ {n} - 𝑷 _ {𝒁})^{2} = 𝑰 _ {n} - 𝑷 _ {𝒁}$ gives $\widehat{𝑼} _ {2}^{\prime}𝑿 _ {2} = \widehat{𝑼} _ {2}^{\prime}\widehat{𝑼} _ {2}$, making every step of the FWL calculation (`Theorem 3.5`) exact. Warning on standard errors: although the *point estimate* $\widehat{\beta}$ from OLS of (12.60) equals $\widehat{\beta} _ {2\mathrm{sls}}$, the control-function OLS residual $\widehat{\nu} _ {i} = Y _ {i} - X _ {i}^{\prime}\widehat{\beta} _ {2\mathrm{sls}} - \widehat{u} _ {2i}^{\prime}\widehat{\alpha} = \widehat{e} _ {i} - \widehat{u} _ {2i}^{\prime}\widehat{\alpha}$ differs from the 2SLS structural residual $\widehat{e} _ {i}$ whenever $\widehat{\alpha} \neq 0$ (converging in second moment to $\sigma _ {\nu}^{2} = \sigma _ {e}^{2} - \alpha^{\prime}\Sigma _ {22}\alpha \lt \sigma _ {e}^{2}$ when ${\alpha \neq 0}$), so unadjusted OLS standard errors on $\widehat{\beta}$ from (12.60) are *inconsistent* when endogeneity is present (${\alpha \neq 0}$).

**Note.** The FWL proof partitioning out $\widehat{𝑼} _ 2$ precedes the summary statement. Section 12.28 Control Function Regression. Source passage: Ch_12/Ch_12.md, lines 1938-1938; proof lines 1901-1936; manuscript p. 371.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/EndogeneityAndOveridentification.lean#L517-L546)

---

### Theorem 12.13

**Depends on:** Definition (12.27 expectation-error generated regressor model and joint OLS estimator), Theorem 12.12, Definition (12.28 control function regression)

**Regime.** i.i.d.; E[Y^4] < inf, E&#124;&#124;Z&#124;&#124;^4 < inf, E&#124;&#124;X&#124;&#124;^4 < inf, full-rank reduced form and E[u_2 u_2'] > 0

**Delivers.** asymptotic normality sqrt(n)(alpha_hat - alpha) ->\_d N(0, V_alpha) with V_alpha = V_22 + V\_{gamma gamma} - V\_{gamma 2} - V'\_{gamma 2}

**Statement.**
**Theorem 12.13** If $𝔼\left[Y^{4}\right]\lt\infty, 𝔼\Vert Z\Vert^{4}\lt\infty, 𝔼\Vert X\Vert^{4}\lt\infty, 𝑨^{\prime} 𝔼\left[Z Z^{\prime}\right] 𝑨\gt0$, and $𝔼\left[u u^{\prime}\right]\gt0$, as $n \rightarrow \infty$

$$
    \sqrt{n}(\widehat{\alpha}-\alpha) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑽 _ {\alpha}\right)
$$

where

$$
    𝑽 _ {\alpha}=𝑽 _ {22}+𝑽 _ {\gamma \gamma}-𝑽 _ {\gamma 2}-𝑽 _ {\gamma 2}^{\prime} .
$$

**Referenced equations:**

$$
    \begin{aligned}
    Y & =X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+u _ {2}^{\prime} \alpha+\nu  \qquad (12.59)\cr
    𝔼\left[X _ {1} \nu\right] & =0 \cr
    𝔼\left[X _ {2} \nu\right] & =0 \cr
    𝔼\left[u _ {2} \nu\right] & =0 .
    \end{aligned}
$$

$$
    \sqrt{n}\binom{\widehat{\beta}-\beta}{\widehat{\alpha}-\alpha} \underset{d}{\rightarrow} \mathrm{\nobreakspace N}(0, 𝑽) \qquad (12.58)
$$

**Proof.**
We now consider the distribution of the control function estimator $(\widehat{\beta}, \widehat{\alpha})$. It is a generated regression model, and in fact is covered by the model examined in Section 12.27 after a slight reparametrization. Let $W=\bar{\Gamma}^{\prime} Z$. Note $u=X-W$. Then the main equation (12.59) can be written as $Y=W^{\prime} \beta+u _ {2}^{\prime} \gamma+\nu$ where $\gamma=\alpha+\beta _ {2}$. This is the model in Section 12.27.

Set $\widehat{\gamma}=\widehat{\alpha}+\widehat{\beta} _ {2}$. It follows from (12.58) that as $n \rightarrow \infty$ we have the joint distribution

$$
    \sqrt{n}\binom{\widehat{\beta} _ {2}-\beta _ {2}}{\widehat{\gamma}-\gamma} \underset{d}{\rightarrow} \mathrm{\nobreakspace N}(0, 𝑽)
$$

where

$$
    𝑽=\left(\begin{array}{ll}
    𝑽 _ {22} & 𝑽 _ {2 \gamma} \cr
    𝑽 _ {\gamma 2} & 𝑽 _ {\gamma \gamma}
    \end{array}\right)
$$

$$
    \begin{aligned}
    𝑽 _ {22} & =\left[\left(\bar{\Gamma}^{\prime} 𝔼\left[Z Z^{\prime}\right] \bar{\Gamma}\right)^{-1} \bar{\Gamma}^{\prime} 𝔼\left[Z Z^{\prime} e^{2}\right] \bar{\Gamma}\left(\bar{\Gamma}^{\prime} 𝔼\left[Z Z^{\prime}\right] \bar{\Gamma}\right)^{-1}\right] _ {22} \cr
    𝑽 _ {\gamma 2} & =\left[\left(𝔼\left[u _ {2} u _ {2}^{\prime}\right]\right)^{-1} 𝔼\left[u Z^{\prime} e \nu\right] \bar{\Gamma}\left(\bar{\Gamma}^{\prime} 𝔼\left[Z Z^{\prime}\right] \bar{\Gamma}\right)^{-1}\right] _ {\cdot 2} \cr
    𝑽 _ {\gamma \gamma} & =\left(𝔼\left[u _ {2} u _ {2}^{\prime}\right]\right)^{-1} 𝔼\left[u _ {2} u _ {2}^{\prime} \nu^{2}\right]\left(𝔼\left[u _ {2} u _ {2}^{\prime}\right]\right)^{-1} \cr
    e & =Y-X^{\prime} \beta .
    \end{aligned}
$$

The asymptotic distribution of $\widehat{\gamma}=\widehat{\alpha}-\widehat{\beta} _ {2}$ can be deduced.

**Note (printed slip).** The theorem statement prints $𝑨'𝔼[ZZ']𝑨 \gt 0$ and $𝔼[uu'] \gt 0$, carrying over notation from Theorem 12.12 in place of $\bar{\Gamma}'𝔼[ZZ']\bar{\Gamma} \gt 0$ and $𝔼[u _ 2 u _ 2'] \gt 0$.

**Note (printed slip).** In the proof, the formula for $𝑽 _ {\gamma 2}$ prints $𝔼[u Z' e \nu]$ without the subscript ${2}$ on $u _ 2$, and the closing sentence of the proof prints $\widehat{\gamma} = \widehat{\alpha} - \widehat{\beta} _ 2$ instead of $\widehat{\alpha} = \widehat{\gamma} - \widehat{\beta} _ 2$.

**Note (addendum).** Mathematical completion: Exact `Mathlib` hypotheses for `Theorem 12.13` (resolving the notation carry-over noted in the printed-slip remark) are `Assumption 12.1` together with $𝔼[Y^{4}] \lt \infty$, $𝔼\Vert X\Vert^{4} \lt \infty$, $𝔼\Vert Z\Vert^{4} \lt \infty$ (i.e., parts 1–3 of `Assumption 12.2`), and $\Sigma _ {22} := 𝔼[u _ {2}u _ {2}^{\prime}] \gt 0$; positive definiteness of $𝑽 _ {\alpha}$ is not needed, because the limit holds with $𝑽 _ {\alpha} \ge 0$ (a possibly degenerate normal). Complete justification of the embedding into `Theorem 12.12` despite $X _ {1} = Z _ {1}$ having *zero* reduced-form error ($u _ {1} \equiv 0$, so the full $k \times k$ matrix $𝔼[uu^{\prime}] = \mathop{\mathrm{diag}}\nolimits(0 _ {k _ {1}}, \Sigma _ {22})$ is singular when $k _ {1} \ge 1$!): Write $\widehat{𝑾} := [𝒁 _ {1}, 𝑷 _ {𝒁}𝑿 _ {2}] = 𝒁\widehat{\bar{\Gamma}} \in ℝ^{n \times k}$ and $\widehat{𝑼} _ {2} := 𝑴 _ {𝒁}𝑿 _ {2} \in ℝ^{n \times k _ {2}}$. Since $𝑿 _ {2} = \widehat{𝑾} _ {2} + \widehat{𝑼} _ {2}$, the control-function sample regression $𝒀 = 𝒁 _ {1}\widehat{\beta} _ {1} + 𝑿 _ {2}\widehat{\beta} _ {2} + \widehat{𝑼} _ {2}\widehat{\alpha} + \widehat{\boldsymbol{\nu}} = \widehat{𝑾}\widehat{\beta} + \widehat{𝑼} _ {2}\widehat{\gamma} + \widehat{\boldsymbol{\nu}}$ with $\widehat{\gamma} := \widehat{\alpha} + \widehat{\beta} _ {2}$ is an nonsingular upper-triangular reparametrization of the design $[𝒁 _ {1}, 𝑿 _ {2}, \widehat{𝑼} _ {2}] = [\widehat{𝑾}, \widehat{𝑼} _ {2}]\bigl[\substack{𝑰 _ {k _ {1}}\cr 0\cr 0}\mkern4mu \substack{0\cr 𝑰 _ {k _ {2}}\cr 𝑰 _ {k _ {2}}}\mkern4mu \substack{0\cr 0\cr 𝑰 _ {k _ {2}}}\bigr]$. Because $\widehat{𝑾}^{\prime}\widehat{𝑼} _ {2} = \widehat{\bar{\Gamma}}^{\prime}𝒁^{\prime}𝑴 _ {𝒁}𝑿 _ {2} = 0$, $\widehat{\beta} = (\widehat{𝑾}^{\prime}\widehat{𝑾})^{-1}\widehat{𝑾}^{\prime}𝒀 = \widehat{\beta} _ {2\mathrm{sls}}$ and $\widehat{\gamma} = (\widehat{𝑼} _ {2}^{\prime}\widehat{𝑼} _ {2})^{-1}\widehat{𝑼} _ {2}^{\prime}𝒀$ decouple identically! Applying Steps 1–3 of `Theorem 12.12`'s completion to the non-degenerate $k _ {2}$-vector $u _ {2i} = X _ {2i} - \bar{\Gamma} _ {2}^{\prime}Z _ {i}$ (where $\bar{\Gamma}^{\prime}𝔼[ZZ^{\prime}]\bar{\Gamma} = 𝑸 _ {XZ}𝑸 _ {ZZ}^{-1}𝑸 _ {ZX} \gt 0$, $\Sigma _ {22} \gt 0$, $𝔼[Zu _ {2}^{\prime}] = 0$, $𝔼[Z\nu] = 0$, $𝔼[u _ {2}\nu] = 0$, and $Y _ {i} = Z _ {i}^{\prime}\bar{\Gamma}\beta + u _ {2i}^{\prime}\gamma + \nu _ {i}$ with $\gamma = \alpha + \beta _ {2}$ and $e _ {i} = \nu _ {i} + u _ {2i}^{\prime}\alpha = Y _ {i} - X _ {i}^{\prime}\beta$) yields $\sqrt{n}\binom{\widehat{\beta} _ {2} - \beta _ {2}}{\widehat{\gamma} - \gamma} \xrightarrow{d} \mathrm{N}\Big(0, \bigl[\substack{𝑽 _ {22}\cr 𝑽 _ {\gamma 2}}\mkern4mu \substack{𝑽 _ {\gamma 2}^{\prime}\cr 𝑽 _ {\gamma\gamma}}\bigr]\Big)$ with $𝑽 _ {\gamma 2} = \big[\Sigma _ {22}^{-1}𝔼[u _ {2}Z^{\prime}e\nu]\bar{\Gamma}(\bar{\Gamma}^{\prime}𝔼[ZZ^{\prime}]\bar{\Gamma})^{-1}\big] _ {\cdot 2}$. Finally, applying the continuous linear map $(b _ {2}^{\prime}, g^{\prime})^{\prime} \mapsto g - b _ {2} = [-𝑰 _ {k _ {2}}, 𝑰 _ {k _ {2}}]\binom{b _ {2}}{g}$ to $\widehat{\alpha} - \alpha = (\widehat{\gamma} - \gamma) - (\widehat{\beta} _ {2} - \beta _ {2})$ (`Theorem 6.7`) yields $\sqrt{n}(\widehat{\alpha} - \alpha) \xrightarrow{d} \mathrm{N}(0, 𝑽 _ {\alpha})$ with $𝑽 _ {\alpha} = 𝑽 _ {22} + 𝑽 _ {\gamma\gamma} - 𝑽 _ {\gamma 2} - 𝑽 _ {\gamma 2}^{\prime}$.

**Note.** The reparametrization $\gamma = \alpha + \beta _ 2$ reducing the control function estimator to Theorem 12.12 precedes the theorem box. Section 12.28 Control Function Regression. Source passage: Ch_12/Ch_12.md, lines 1968-1978; proof lines 1940-1966; manuscript p. 371.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/GeneratedRegressors.lean#L2966-L3584)

---

### Definition (12.28 covariance matrix estimators for control function residual coefficient)

**Depends on:** Definition (12.28 control function regression)

**Statement.**
Under conditional homoskedasticity we have the important simplifications

$$
    \begin{aligned}
    𝑽 _ {22} & =\left[\left(\bar{\Gamma}^{\prime} 𝔼\left[Z Z^{\prime}\right] \bar{\Gamma}\right)^{-1}\right] _ {22} 𝔼\left[e^{2}\right] \cr
    𝑽 _ {\gamma \gamma} & =\left(𝔼\left[u _ {2} u _ {2}^{\prime}\right]\right)^{-1} 𝔼\left[\nu^{2}\right] \cr
    𝑽 _ {\gamma 2} & =0 \cr
    𝑽 _ {\alpha} & =𝑽 _ {22}+𝑽 _ {\gamma \gamma} .
    \end{aligned}
$$

An estimator for $𝑽 _ {\alpha}$ in the general case is

$$
    \widehat{𝑽} _ {\alpha}=\widehat{𝑽} _ {22}+\widehat{𝑽} _ {\gamma \gamma}-\widehat{𝑽} _ {\gamma 2}-\widehat{𝑽} _ {\gamma 2}^{\prime} \qquad (12.62)
$$

where

$$
    \begin{aligned}
    \widehat{𝑽} _ {22} & =\left[\frac{1}{n}\left(𝑿^{\prime} 𝑷 _ {𝒁} 𝑿\right)^{-1} 𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1}\left(\sum _ {i=1}^{n} Z _ {i} Z _ {i}^{\prime} \mkern0mu \widehat{e} _ {i}^{2}\right)\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝑿\left(𝑿^{\prime} 𝑷 _ {𝒁} 𝑿\right)^{-1}\right] _ {22} \cr
    \widehat{𝑽} _ {\gamma 2} & =\left[\frac{1}{n}\left(\widehat{𝑼}^{\prime} \widehat{𝑼}\right)^{-1}\left(\sum _ {i=1}^{n} \widehat{u} _ {i} \widehat{W} _ {i}^{\prime} \widehat{e} _ {i} \widehat{\nu} _ {i}\right)\left(𝑿^{\prime} 𝑷 _ {𝒁} 𝑿\right)^{-1}\right] _ {\cdot 2} \cr
    \widehat{e} _ {i} & =Y _ {i}-X _ {i}^{\prime} \widehat{\beta} \cr
    \widehat{\nu} _ {i} & =Y _ {i}-X _ {i}^{\prime} \widehat{\beta}-\widehat{u} _ {2 i}^{\prime} \widehat{\gamma} .
    \end{aligned}
$$

Under the assumption of conditional homoskedasticity we have the estimator

$$
    \begin{aligned}
    & \widehat{𝑽} _ {\alpha}^{0}=\widehat{𝑽} _ {\beta \beta}^{0}+\widehat{𝑽} _ {\gamma \gamma}^{0} \cr
    & \widehat{𝑽} _ {\beta \beta}=\left[\left(𝑿^{\prime} 𝑷 _ {𝒁} 𝑿\right)^{-1}\right] _ {22}\left(\sum _ {i=1}^{n} \mkern0mu \widehat{e} _ {i}^{2}\right) \cr
    & \widehat{𝑽} _ {\gamma \gamma}=\left(\widehat{𝑼}^{\prime} \widehat{𝑼}\right)^{-1}\left(\sum _ {i=1}^{n} \mkern0mu \widehat{\nu} _ {i}^{2}\right) .
    \end{aligned}
$$

**Note (printed slip).** Below (12.62), $\widehat{𝑽} _ {22}$ and $\widehat{𝑽} _ {\gamma 2}$ are printed with leading factor $\frac{1}{n}$ instead of $n$ (making them $O _ p(n^{-2})$ rather than $O _ p(1)$ estimators of $𝑽 _ {22}$ and $𝑽 _ {\gamma 2}$), $\widehat{𝑽} _ {\gamma 2}$ omits the subscript ${2}$ on $\widehat{𝑼} _ 2$ and $\widehat{u} _ {2i}$, and $\widehat{\nu} _ i$ prints $Y _ i - X _ i'\widehat{\beta} - \widehat{u} _ {2i}'\widehat{\gamma}$ with $\widehat{\gamma}$ in place of $\widehat{\alpha}$ (compare (12.60)).

**Note (printed slip).** In the homoskedastic display, $\widehat{𝑽} _ {\beta\beta}$ and $\widehat{𝑽} _ {\gamma\gamma}$ omit the superscript ${0}$ printed in $\widehat{𝑽} _ \alpha^0 = \widehat{𝑽} _ {\beta\beta}^0 + \widehat{𝑽} _ {\gamma\gamma}^0$, and $\widehat{𝑽} _ {\gamma\gamma}$ omits the subscript ${2}$ on $\widehat{𝑼} _ 2$.

**Note (addendum).** Mathematical completion: For `Mathlib` implementation, record the exact dimensionally and asymptotically consistent ($O _ {p}(1){}$) estimators correcting the scaling and subscript slips noted above: $\widehat{𝑽} _ {22} = \big[n(𝑿^{\prime}𝑷 _ {𝒁}𝑿)^{-1}𝑿^{\prime}𝒁(𝒁^{\prime}𝒁)^{-1}(\sum _ {i=1}^{n}Z _ {i}Z _ {i}^{\prime}\widehat{e} _ {i}^{2})(𝒁^{\prime}𝒁)^{-1}𝒁^{\prime}𝑿(𝑿^{\prime}𝑷 _ {𝒁}𝑿)^{-1}\big] _ {22}$ (which is simply the $(2, 2)$ block $[\widehat{𝑽} _ {\beta}] _ {22}$ of the robust 2SLS covariance matrix (12.40)!), $\widehat{𝑽} _ {\gamma\gamma} = (n^{-1}\widehat{𝑼} _ {2}^{\prime}\widehat{𝑼} _ {2})^{-1}\big(n^{-1}\sum _ {i=1}^{n}\widehat{u} _ {2i}\widehat{u} _ {2i}^{\prime}\widehat{\nu} _ {i}^{2}\big)(n^{-1}\widehat{𝑼} _ {2}^{\prime}\widehat{𝑼} _ {2})^{-1}$, and $\widehat{𝑽} _ {\gamma 2} = \big[n(\widehat{𝑼} _ {2}^{\prime}\widehat{𝑼} _ {2})^{-1}(\sum _ {i=1}^{n}\widehat{u} _ {2i}\widehat{W} _ {i}^{\prime}\widehat{e} _ {i}\widehat{\nu} _ {i})(𝑿^{\prime}𝑷 _ {𝒁}𝑿)^{-1}\big] _ {\cdot 2}$ with $\widehat{e} _ {i} = Y _ {i} - X _ {i}^{\prime}\widehat{\beta}$ and $\widehat{\nu} _ {i} = Y _ {i} - X _ {i}^{\prime}\widehat{\beta} - \widehat{u} _ {2i}^{\prime}\widehat{\alpha} = Y _ {i} - \widehat{W} _ {i}^{\prime}\widehat{\beta} - \widehat{u} _ {2i}^{\prime}\widehat{\gamma}$. Likewise, in the homoskedastic display (valid under $𝔼[\nu _ {i} \mid X _ {i}, Z _ {i}] = 0$, $𝔼[\nu _ {i}^{2} \mid X _ {i}, Z _ {i}] = \sigma _ {\nu}^{2}$, and $𝔼[u _ {2i}u _ {2i}^{\prime} \mid Z _ {i}] = \Sigma _ {22}$, see `Definition (12.27 covariance matrix estimators for expectation-error regression)`), both summands in $\widehat{𝑽} _ {\alpha}^{0}$ equal $O _ {p}(1)$ because $(𝑿^{\prime}𝑷 _ {𝒁}𝑿)^{-1} = O _ {p}(n^{-1})$ and $(\widehat{𝑼} _ {2}^{\prime}\widehat{𝑼} _ {2})^{-1} = O _ {p}(n^{-1})$ cancel $\sum _ {i=1}^{n}\widehat{e} _ {i}^{2} = O _ {p}(n)$ and $\sum _ {i=1}^{n}\widehat{\nu} _ {i}^{2} = O _ {p}(n)$. Crucially, observe what happens under the exogeneity null $ℍ _ {0} : \alpha = 0$: then $e _ {i} = \nu _ {i}$, and a direct matrix calculation shows that $𝑽 _ {\alpha} = 𝑽 _ {22} + 𝑽 _ {\gamma\gamma} - 𝑽 _ {\gamma 2} - 𝑽 _ {\gamma 2}^{\prime}$ coincides *identically*—even under arbitrary conditional heteroskedasticity!—with the $(3, 3)$ block of the unadjusted Eicker–Huber–White OLS sandwich covariance of regressing $Y$ on $(X _ {1}, X _ {2}, \widehat{u} _ {2})$ (`Theorem 12.14`; Wooldridge (2015, Section 2)).

**Note.** Section 12.28 Control Function Regression. Source passage: Ch_12/Ch_12.md, lines 1980-2016; manuscript p. 372.

**Note (references).** (1) Wooldridge, Jeffrey M. (2015): “Control function methods in applied econometrics,” *Journal of Human Resources*, 50, 420-445. · [DOI 10.3368/jhr.50.2.420](https://doi.org/10.3368/jhr.50.2.420)

---

### Definition (12.29 control function Wald and F endogeneity tests)

**Depends on:** Definition (12.28 control function regression)

**Statement.**
The 2SLS estimator allows the regressor $X _ {2}$ to be endogenous, meaning that $X _ {2}$ is correlated with the structural error $e$. If this correlation is zero then $X _ {2}$ is exogenous and the structural equation can be estimated by least squares. This is a testable restriction. Effectively, the null hypothesis is

$$
    ℍ _ {0}: 𝔼\left[X _ {2} e\right]=0
$$

with the alternative

$$
    ℍ _ {1}: 𝔼\left[X _ {2} e\right] \neq 0 .
$$

The maintained hypothesis is $𝔼[Z e]=0$. Since $X _ {1}$ is a component of $Z$ this implies $𝔼\left[X _ {1} e\right]=0$. Consequently we could alternatively write the null as $ℍ _ {0}: 𝔼[X e]=0$ (and some authors do so).

Recall the control function regression (12.59)

$$
    \begin{aligned}
    Y & =X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+u _ {2}^{\prime} \alpha+\nu \cr
    \alpha & =\left(𝔼\left[u _ {2} u _ {2}^{\prime}\right]\right)^{-1} 𝔼\left[u _ {2} e\right] .
    \end{aligned}
$$

Specifically, estimate the reduced form by least squares

$$
    X _ {2 i}=\widehat{\Gamma} _ {12}^{\prime} Z _ {1 i}+\widehat{\Gamma} _ {22}^{\prime} Z _ {2 i}+\widehat{u} _ {2 i}
$$

to obtain the residuals. Then estimate the control function by least squares

$$
    Y _ {i}=X _ {i}^{\prime} \widehat{\beta}+\widehat{u} _ {2 i}^{\prime} \widehat{\alpha}+\widehat{\nu} _ {i} . \qquad (12.63)
$$

Let $W, W^{0}$ and $F=W^{0} / k _ {2}$ denote the Wald, homoskedastic Wald, and $F$ statistics for $\alpha=0$.

**Referenced equations:**

$$
    \begin{aligned}
    Y & =X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+u _ {2}^{\prime} \alpha+\nu  \qquad (12.59)\cr
    𝔼\left[X _ {1} \nu\right] & =0 \cr
    𝔼\left[X _ {2} \nu\right] & =0 \cr
    𝔼\left[u _ {2} \nu\right] & =0 .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: In the estimated control-function OLS regression (12.63) ($Y _ {i} = X _ {1i}^{\prime}\widehat{\beta} _ {1} + X _ {2i}^{\prime}\widehat{\beta} _ {2} + \widehat{u} _ {2i}^{\prime}\widehat{\alpha} + \widehat{\nu} _ {i}$, which has $k _ {1} + 2k _ {2}$ total regressors), let $𝑫 := [𝑿 _ {1}, 𝑿 _ {2}, \widehat{𝑼} _ {2}] \in ℝ^{n \times (k _ {1} + 2k _ {2})}$. Assuming $\mathop{\mathrm{rank}}\nolimits(𝑫) = k _ {1} + 2k _ {2}$ (which holds if and only if $𝒁^{\prime}𝒁 \gt 0$, $\mathop{\mathrm{rank}}\nolimits(𝑴 _ {1}𝒁 _ {2}\widehat{\Gamma} _ {22}) = k _ {2}$—i.e., $\mathop{\mathrm{rank}}\nolimits(𝑷 _ {𝒁}𝑿) = k$—and $\widehat{𝑼} _ {2}^{\prime}\widehat{𝑼} _ {2} = 𝑿 _ {2}^{\prime}𝑴 _ {𝒁}𝑿 _ {2} \gt 0$, necessitating $\ell _ {2} \ge k _ {2}$ and $n \gt k _ {1} + 2k _ {2}$), the heteroskedasticity-robust Wald statistic $W$ is the *standard unadjusted OLS* Eicker–Huber–White Wald statistic for $\alpha = 0$ in (12.63), namely $W = n\widehat{\alpha}^{\prime}\big(\big[(n^{-1}𝑫^{\prime}𝑫)^{-1}(n^{-1}\sum _ {i=1}^{n}D _ {i}D _ {i}^{\prime}\widehat{\nu} _ {i}^{2})(n^{-1}𝑫^{\prime}𝑫)^{-1}\big] _ {\alpha\alpha}\big)^{-1}\widehat{\alpha}$, while $W^{0} = \widehat{\alpha}^{\prime}(\widehat{𝑼} _ {2}^{\prime}𝑴 _ {𝑿}\widehat{𝑼} _ {2})\widehat{\alpha}/s _ {\nu}^{2}$ and $F = W^{0}/k _ {2}$ use the degrees-of-freedom-adjusted error variance $s _ {\nu}^{2} := (n - k _ {1} - 2k _ {2})^{-1}\sum _ {i=1}^{n}\widehat{\nu} _ {i}^{2}$ so `Theorem 12.15` holds in exact finite samples.

**Note.** Formulates the endogeneity test of $ℍ _ 0: 𝔼[X _ 2 e] = 0$ via $ℍ _ 0: \alpha = 0$ in the estimated control function regression (12.63) using the Wald, homoskedastic Wald, and $F$ statistics $W$, $W^0$, and $F = W^0 / k _ 2$. Section 12.29 Endogeneity Tests. Source passage: Ch_12/Ch_12.md, lines 2020-2041, 2045-2057; manuscript p. 372-373.

---

[Previous part](part_08.md) · [Next part](part_10.md)
