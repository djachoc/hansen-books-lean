[Econometrics: records](../README.md) / [`ch12`](README.md)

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
