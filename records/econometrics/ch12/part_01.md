[Econometrics: records](../README.md) / [`ch12`](../ch12.md) / part 1 of 14

### Definition (12.2 structural equation and endogeneity)

**Depends on:** none

**Statement.**
We say that there is **endogeneity** in the linear model

$$
    Y=X^{\prime} \beta+e \qquad (12.1)
$$

if $\beta$ is the parameter of interest and

$$
    𝔼[X e] \neq 0 . \qquad (12.2)
$$

This is a core problem in econometrics and largely differentiates the field from statistics. To distinguish (12.1) from the regression and projection models, we will call (12.1) a **structural equation** and $\beta$ a **structural parameter**. When (12.2) holds, it is typical to say that $X$ is **endogenous** for $\beta$.

**Note (addendum).** Mathematical completion: On a probability space $(\Omega, ℱ, ℙ)$ with Borel-measurable random variables $Y : \Omega \to ℝ$, $X : \Omega \to ℝ^{k}$, and $e := Y - X^{\prime}\beta : \Omega \to ℝ$ for a structural parameter $\beta \in ℝ^{k}$, writing the cross-moment condition $𝔼[Xe] \neq 0$ in (12.2) requires componentwise integrability $𝔼\Vert Xe\Vert \lt \infty$ (implied via `Result (Cauchy-Schwarz Inequality B.32)` and `Result (Minkowski's Inequality B.34)` by the $L^{2}$ conditions $𝔼[Y^{2}] \lt \infty$ and $𝔼\Vert X\Vert^{2} \lt \infty$). Three foundational distinctions govern Lean 4 formalization: (1) *Weak orthogonality versus mean independence*: regressor exogeneity in linear IV is the weak orthogonality condition $𝔼[X e] = 0$ (`Definition (12.4 exogenous regressor and partitioned structural equation)`), which is strictly weaker than the conditional expectation restriction $𝔼[e \mid X] = 0$ $ℙ$-a.s. of Chapter 2 (`Definition 2.1`); conversely, $𝔼[Xe] \neq 0$ implies $ℙ(𝔼[e \mid X] \neq 0) \gt 0$ whenever $𝔼\vert e\vert \lt \infty$. (2) *Unidentifiability from* $(Y, X)$ *alone*: for any candidate vector $b \in ℝ^{k}$, setting $e(b) := Y - X^{\prime}b$ satisfies $Y = X^{\prime}b + e(b)$ identically, so without an external restriction (such as an instrumental variable $Z$ in `Definition 12.1`), $\beta$ is not a functional of the joint law of $(Y, X)$ alone (`Definition (12.8 parameter identification)`). (3) *Zero-mean error convention*: if $X$ includes a constant ${1}$, $𝔼[Xe] \neq 0$ can reflect either a non-zero error mean $𝔼[e] \neq 0$ (absorbed into the intercept) or non-zero covariance $\mathop{\mathrm{Cov}}\nolimits(X, e) \neq 0$ with slope regressors.

**Note.** Introduces the linear structural equation (12.1), structural parameter, and the endogeneity condition $𝔼[Xe] \neq 0$ in (12.2). Section 12.2 Overview. Source passage: Ch_12/Ch_12.md, lines 13-25; manuscript p. 332.

---

### Result (12.2 inconsistency and endogeneity bias of OLS)

**Depends on:** Definition (12.2 structural equation and endogeneity)

**Regime.** i.i.d. sample; linear structural model with E[Xe] != 0 and invertible E[XX']

**Delivers.** discrepancy between linear projection and structural parameter and inconsistency of OLS (endogeneity bias)

**Statement.**
Endogeneity implies that the least squares estimator is inconsistent for the structural parameter. Indeed, under i.i.d. sampling, least squares is consistent for the projection coefficient.

$$
    \widehat{\beta} \xrightarrow[p]{ }\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼[X Y]=\beta^{\ast} \neq \beta .
$$

The inconsistency of least squares is typically referred to as **endogeneity bias** or **estimation bias** due to endogeneity. This is an imperfect label as the actual issue is inconsistency, not bias.

**Referenced equations:**

$$
    𝔼[X e] \neq 0 . \qquad (12.2)
$$

**Proof.**
Endogeneity cannot happen if the coefficient is defined by linear projection. Indeed, we can define the linear projection coefficient $\beta^{\ast}=𝔼\left[X X^{\prime}\right]^{-1} 𝔼[X Y]$ and linear projection equation

$$
    \begin{aligned}
    Y & =X^{\prime} \beta^{\ast}+e^{\ast} \cr
    𝔼\left[X e^{\ast}\right] & =0 .
    \end{aligned}
$$

However, under endogeneity (12.2) the projection coefficient $\beta^{\ast}$ does not equal the structural parameter $\beta$. Indeed,

$$
    \begin{aligned}
    \beta^{\ast} & =\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼[X Y] \cr
    & =\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼\left[X\left(X^{\prime} \beta+e\right)\right] \cr
    & =\beta+\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼[X e] \neq \beta
    \end{aligned}
$$

the final relation because $𝔼[X e] \neq 0$.

Thus endogeneity requires that the coefficient be defined differently than projection. We describe such definitions as **structural**. We will present three examples in the following section.

**Note (addendum).** Mathematical completion: Exact `Mathlib` hypotheses for the probability limit are that $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ are i.i.d. Borel-measurable draws from $(Y, X)$ satisfying $𝔼[Y^{2}] \lt \infty$, $𝔼\Vert X\Vert^{2} \lt \infty$, and strict positive definiteness $𝑸 _ {XX} := 𝔼[XX^{\prime}] \gt 0$ (`Theorem 2.9`), together with the structural decomposition $Y _ {i} = X _ {i}^{\prime}\beta + e _ {i}$ where $𝔼[Xe] \neq 0$. Complete step-by-step derivation: (1) By `Result (Minkowski's Inequality B.34)`, $(𝔼[e^{2}])^{1/2} \le (𝔼[Y^{2}])^{1/2} + \Vert\beta\Vert(𝔼\Vert X\Vert^{2})^{1/2} \lt \infty$, and by `Result (Cauchy-Schwarz Inequality B.32)`, $𝔼\Vert X _ {i}X _ {i}^{\prime}\Vert _ {F} = 𝔼\Vert X\Vert^{2} \lt \infty$, $𝔼\Vert X _ {i}Y _ {i}\Vert \le (𝔼\Vert X\Vert^{2})^{1/2}(𝔼[Y^{2}])^{1/2} \lt \infty$, and $𝔼\Vert X _ {i}e _ {i}\Vert \le (𝔼\Vert X\Vert^{2})^{1/2}(𝔼[e^{2}])^{1/2} \lt \infty$. (2) By Khinchin's WLLN (`Theorem 6.1`), $\widehat{𝑸} _ {XX} := n^{-1}\sum _ {i=1}^{n}X _ {i}X _ {i}^{\prime} \xrightarrow{p} 𝑸 _ {XX}$ and $\widehat{𝑸} _ {XY} := n^{-1}\sum _ {i=1}^{n}X _ {i}Y _ {i} \xrightarrow{p} 𝔼[XY]$. Since $\mathrm{GL} _ {k}(ℝ)$ is open and $𝑸 _ {XX} \gt 0$, $ℙ(\det\widehat{𝑸} _ {XX} \neq 0) \to 1$ and matrix inversion is continuous at $𝑸 _ {X X}$, so the Continuous Mapping Theorem (`Theorem 6.6`) yields $\widehat{\beta} = \widehat{𝑸} _ {XX}^{-1}\widehat{𝑸} _ {XY} \xrightarrow{p} 𝑸 _ {XX}^{-1}𝔼[X(X^{\prime}\beta + e)] = \beta + 𝑸 _ {XX}^{-1}𝔼[Xe] =: \beta^{\ast}$. (3) Since $𝑸 _ {X X}^{-1}$ is nonsingular, $𝑸 _ {XX}^{-1}𝔼[Xe] = 0 \iff 𝔼[Xe] = 0$; hence $𝔼[Xe] \neq 0$ implies $\beta^{\ast} \neq \beta$, so $\widehat{\beta}$ fails to converge in probability to $\beta$ (by uniqueness of probability limits on Hausdorff spaces). In particular, under omitted variables where $Y = X _ {1}^{\prime}\beta _ {1} + X _ {2}^{\prime}\beta _ {2} + u$ with $𝔼[X _ {1}u] = 0$, regressing $Y$ on $X _ {1}$ alone sets $e = X _ {2}^{\prime}\beta _ {2} + u$ and converges to $\beta _ {1}^{\ast} = \beta _ {1} + 𝑸 _ {X _ {1}X _ {1}}^{-1}𝔼[X _ {1}X _ {2}^{\prime}]\beta _ {2} \neq \beta _ {1}$ whenever $𝔼[X _ {1}X _ {2}^{\prime}]\beta _ {2} \neq 0$. Dropping $𝔼[Y^{2}] \lt \infty$ (or at least $𝔼\Vert XY\Vert \lt \infty$) falsifies convergence to $\beta^{\ast}$: if $X _ {i} \equiv 1$ and $e _ {i}$ are i.i.d. $\mathrm{Cauchy}(0, 1)$, $\widehat{\beta} - \beta = \bar{e} _ {n} \sim \mathrm{Cauchy}(0, 1)$ has no probability limit.

**Note.** The derivation comparing the linear projection coefficient $\beta^\ast$ to the structural parameter $\beta$ immediately precedes the inconsistency statement. Section 12.2 Overview. Source passage: Ch_12/Ch_12.md, lines 50-56; proof lines 27-48; manuscript p. 333.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/TwoSLSAndAsymptotics.lean#L274-L347). Also: [`result_12_2_inconsistency_endogeneity_bias_ols_population`](../../../lean/Hansen_METRICS/Ch12/TwoSLSAndAsymptotics.lean#L349-L412)

---

### Definition (12.4 exogenous regressor and partitioned structural equation)

**Depends on:** Definition (12.2 structural equation and endogeneity)

**Statement.**
We have defined endogeneity as the context where a regressor is correlated with the equation error. The converse of endogeneity is exogeneity. That is, we say a regressor $X$ is **exogenous** for $\beta$ if $𝔼[X e]=$ 0. In general the distinction in an economic model is that a regressor $X$ is endogenous if it is jointly determined with $Y$, while a regressor $X$ is exogenous if it is determined separately from $Y$.

In most applications only a subset of the regressors are treated as endogenous. Partition $X=\left(X _ {1}, X _ {2}\right)$ with dimensions $\left(k _ {1}, k _ {2}\right)$ so that $X _ {1}$ contains the **exogenous** regressors and $X _ {2}$ contains the **endogenous** regressors. As the dependent variable $Y$ is also endogenous, we sometimes differentiate $X _ {2}$ by calling it the **endogenous right-hand-side variable**. Similarly partition $\beta=\left(\beta _ {1}, \beta _ {2}\right)$. With this notation the **structural equation** is

$$
    Y=X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+e . \qquad (12.3)
$$

An alternative notation is as follows. Let $Y _ {2}=X _ {2}$ be the endogenous regressors and rename the dependent variable $Y$ as $Y _ {1}$. Then the structural equation is

$$
    Y _ {1}=X _ {1}^{\prime} \beta _ {1}+Y _ {2}^{\prime} \beta _ {2}+e . \qquad (12.4)
$$

This is especially useful so that the notation clarifies which variables are endogenous and which exogenous. We also write $\vec{Y}=\left(Y _ {1}, Y _ {2}\right)$ as the set of endogenous variables. We use the notation $\vec{Y}$ so that there is no confusion with $Y$ as defined in (12.3).

The assumptions regarding the regressors and regression error are

$$
    \begin{aligned}
    & 𝔼\left[X _ {1} e\right]=0 \cr
    & 𝔼\left[Y _ {2} e\right] \neq 0 .
    \end{aligned}
$$

The endogenous regressors $Y _ {2}$ are the critical variables discussed in the examples of the previous section - simultaneous variables, choice variables, mis-measured regressors - that are potentially correlated with the equation error $e$. In many applications $k _ {2}$ is small (1 or 2). The exogenous variables $X _ {1}$ are the remaining regressors (including the equation intercept) and can be low or high dimensional.

**Note (addendum).** Mathematical completion: In the partitioned structural model $Y _ {1} = X _ {1}^{\prime}\beta _ {1} + Y _ {2}^{\prime}\beta _ {2} + e$ with $𝔼[X _ {1}e] = 0$ and $𝔼[Y _ {2}e] \neq 0$, assuming $𝔼[Y _ {1}^{2}] \lt \infty$, $𝔼\Vert X _ {1}\Vert^{2} \lt \infty$, $𝔼\Vert Y _ {2}\Vert^{2} \lt \infty$, and positive-definite joint second-moment matrix $𝑸 _ {XX} \gt 0$ (so $𝑸 _ {11} := 𝔼[X _ {1}X _ {1}^{\prime}] \gt 0$ and the residualized covariance $𝑸 _ {22 \cdot 1} := 𝔼[\widetilde{Y} _ {2}\widetilde{Y} _ {2}^{\prime}] \gt 0$ for $\widetilde{Y} _ {2} := Y _ {2} - 𝑸 _ {21}𝑸 _ {11}^{-1}X _ {1}$ by `Result (A.6 partitioned matrix inverse)`), endogeneity of $Y _ {2}$ generally contaminates OLS estimation of the *exogenous* subvector $\beta _ {1}$ as well! Specifically, by the population FWL decomposition (`Theorem 3.2`), $𝔼[\widetilde{Y} _ {2}e] = 𝔼[Y _ {2}e] - 𝑸 _ {21}𝑸 _ {11}^{-1}𝔼[X _ {1}e] = 𝔼[Y _ {2}e] \neq 0$, so the linear projection slopes $(\beta _ {1}^{\ast}, \beta _ {2}^{\ast})$ satisfy $\beta _ {2}^{\ast} - \beta _ {2} = 𝑸 _ {22 \cdot 1}^{-1}𝔼[Y _ {2}e] \neq 0$ and $\beta _ {1}^{\ast} - \beta _ {1} = -𝑸 _ {11}^{-1}𝑸 _ {12}(\beta _ {2}^{\ast} - \beta _ {2}) = -𝑸 _ {11}^{-1}𝑸 _ {12}𝑸 _ {22 \cdot 1}^{-1}𝔼[Y _ {2}e]$. Consequently, OLS of $Y _ {1}$ on $(X _ {1}, Y _ {2})$ is consistent for $\beta _ {1}$ if and only if $𝑸 _ {12}𝑸 _ {22 \cdot 1}^{-1}𝔼[Y _ {2}e] = 0$ (for example, when $X _ {1}$ and $Y _ {2}$ are orthogonal, $𝑸 _ {12} := 𝔼[X _ {1}Y _ {2}^{\prime}] = 0$).

**Note.** Defines regressor exogeneity $𝔼[X e] = 0$ and partitions $X = (X _ 1, X _ 2)$ into $k _ 1$ exogenous and $k _ 2$ endogenous right-hand-side variables $Y _ 2 = X _ 2$, with $\vec{Y} = (Y _ 1, Y _ 2)$. Section 12.4 Endogenous Regressors. Source passage: Ch_12/Ch_12.md, lines 170-195; manuscript p. 335-336.

---

### Definition 12.1

**Depends on:** Definition (12.4 exogenous regressor and partitioned structural equation)

**Statement.**
**Definition 12.1** The ${\ell \times 1}$ random vector $Z$ is an **instrumental variable** for (12.3) if

$$
    \begin{aligned}
    𝔼[Z e] & =0  \qquad (12.5)
    \end{aligned}
$$

$$
    \begin{aligned}
    𝔼\left[Z Z^{\prime}\right] & \gt0  \qquad (12.6)
    \end{aligned}
$$

$$
    \begin{aligned}
    \mathop{\mathrm{rank}}\nolimits\left(𝔼\left[Z X^{\prime}\right]\right) & =k . \qquad (12.7)
    \end{aligned}
$$

**Referenced equations:**

$$
    Y=X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+e . \qquad (12.3)
$$

**Note (addendum).** Mathematical completion: Well-posedness of (12.5)–(12.7) on $(\Omega, ℱ, ℙ)$ requires Borel measurability of $(Y, X, Z)$ and integrability of the products $Z e$, $ZZ^{\prime}$, and $ZX^{\prime}$, which is guaranteed via `Result (Cauchy-Schwarz Inequality B.32)` by the $L^{2}$ conditions $𝔼[e^{2}] \lt \infty$ (equivalently $𝔼[Y^{2}] \lt \infty$ given $𝔼\Vert X\Vert^{2} \lt \infty$), $𝔼\Vert X\Vert^{2} \lt \infty$, and $𝔼\Vert Z\Vert^{2} \lt \infty$ (`Assumption 12.1`). Three algebraic properties hold immediately: (1) Symmetric positive definiteness $𝔼[ZZ^{\prime}] \gt 0$ in (12.6) means $c^{\prime}𝔼[ZZ^{\prime}]c = 𝔼[(c^{\prime}Z)^{2}] \gt 0$ for every $c \in ℝ^{\ell} \setminus \lbrace0\rbrace$, equivalently $ℙ(c^{\prime}Z = 0) \lt 1$ for all $c \neq 0$ (no non-trivial a.s. linear dependency among the components of $Z$). (2) Since $𝔼[ZX^{\prime}] \in ℝ^{\ell \times k}$ satisfies $\mathop{\mathrm{rank}}\nolimits(𝔼[ZX^{\prime}]) \le \min(\ell, k)$, the full-rank relevance condition (12.7) forces the *order condition* $\ell \ge k$ as a necessary—but not sufficient—algebraic prerequisite. (3) For any nonsingular transformation $𝑪 \in \mathrm{GL} _ {\ell}(ℝ)$, $Z$ satisfies (12.5)–(12.7) if and only if $\widetilde{Z} := 𝑪Z$ satisfies (12.5)–(12.7), since $𝔼[\widetilde{Z}e] = 𝑪𝔼[Ze]$, $𝔼[\widetilde{Z}\widetilde{Z}^{\prime}] = 𝑪𝔼[ZZ^{\prime}]𝑪^{\prime} \gt 0$ (`Theorem A.4`), and $\mathop{\mathrm{rank}}\nolimits(𝑪𝔼[ZX^{\prime}]) = \mathop{\mathrm{rank}}\nolimits(𝔼[ZX^{\prime}])$.

**Note.** Defines an ${\ell \times 1}$ instrumental variable vector $Z$ via instrument exogeneity (12.5), positive-definite instrument second-moment matrix (12.6), and the full-rank relevance condition (12.7). Section 12.5 Instruments. Source passage: Ch_12/Ch_12.md, lines 201-219; manuscript p. 336.

---

### Definition (12.5 included and excluded exogenous variables and identification order)

**Depends on:** Definition (12.4 exogenous regressor and partitioned structural equation), Definition 12.1

**Statement.**
There are three components to the definition as given. The first (12.5) is that the instruments are uncorrelated with the regression error. The second (12.6) is a normalization which excludes linearly redundant instruments. The third (12.7) is often called the **relevance condition** and is essential for the identification of the model, as we discuss later. A necessary condition for (12.7) is that $\ell \geq k$.

Condition (12.5) - that the instruments are uncorrelated with the equation error - is often described as that they are **exogenous** in the sense that they are determined outside the model for $Y$.

Notice that the regressors $X _ {1}$ satisfy condition (12.5) and thus should be included as instrumental variables. They are therefore a subset of the variables $Z$. Notationally we make the partition

$$
    Z=\binom{Z _ {1}}{Z _ {2}}=\binom{X _ {1}}{Z _ {2}} \begin{aligned}
    & k _ {1} \cr
    & \ell _ {2}
    \end{aligned} . \qquad (12.8)
$$

Here, $X _ {1}=Z _ {1}$ are the **included exogenous variables** and $Z _ {2}$ are the **excluded exogenous variables**. That is, $Z _ {2}$ are variables which could be included in the equation for $Y$ (in the sense that they are uncorrelated with $e$ ) yet can be excluded as they have true zero coefficients in the equation. With this notation we can also write the structural equation (12.4) as

$$
    Y _ {1}=Z _ {1}^{\prime} \beta _ {1}+Y _ {2}^{\prime} \beta _ {2}+e . \qquad (12.9)
$$

This is useful notation as it clarifies that the variable $Z _ {1}$ is exogenous and the variable $Y _ {2}$ is endogenous.

Many authors describe $Z _ {1}$ as the "exogenous variables", $Y _ {2}$ as the "endogenous variables", and $Z _ {2}$ as the "instrumental variables".

We say that the model is **just-identified** if $\ell=k$ and **over-identified** if $\ell\gt k$.

**Referenced equations:**

$$
    \begin{aligned}
    𝔼[Z e] & =0  \qquad (12.5)
    \end{aligned}
$$

$$
    \begin{aligned}
    𝔼\left[Z Z^{\prime}\right] & \gt0  \qquad (12.6)
    \end{aligned}
$$

$$
    \begin{aligned}
    \mathop{\mathrm{rank}}\nolimits\left(𝔼\left[Z X^{\prime}\right]\right) & =k . \qquad (12.7)
    \end{aligned}
$$

$$
    Y _ {1}=X _ {1}^{\prime} \beta _ {1}+Y _ {2}^{\prime} \beta _ {2}+e . \qquad (12.4)
$$

**Note (addendum).** Mathematical completion: Under the partition $Z = (Z _ {1}^{\prime}, Z _ {2}^{\prime})^{\prime} \in ℝ^{k _ {1} + \ell _ {2}}$ with $Z _ {1} = X _ {1}$ and $X = (Z _ {1}^{\prime}, Y _ {2}^{\prime})^{\prime} \in ℝ^{k _ {1} + k _ {2}}$ ($\ell = k _ {1} + \ell _ {2}$, $k = k _ {1} + k _ {2}$), the order condition $\ell \ge k$ is equivalent to $\ell _ {2} \ge k _ {2}$ (at least as many excluded exogenous instruments $Z _ {2}$ as endogenous right-hand-side regressors $Y _ {2}$), with just-identification $\ell = k \iff \ell _ {2} = k _ {2}$ and over-identification $\ell \gt k \iff \ell _ {2} \gt k _ {2}$. Moreover, under (12.6) ($𝑸 _ {ZZ} = 𝔼[ZZ^{\prime}] \gt 0$, which implies $𝑸 _ {Z _ {1}Z _ {1}} = 𝔼[Z _ {1}Z _ {1}^{\prime}] \gt 0$), block Gaussian elimination on $𝑸 _ {ZX} = 𝔼[ZX^{\prime}]$ gives $\bigl[\substack{𝑰 _ {k _ {1}}\cr -𝑸 _ {Z _ {2}Z _ {1}}𝑸 _ {Z _ {1}Z _ {1}}^{-1}}\mkern4mu \substack{0\cr 𝑰 _ {\ell _ {2}}}\bigr]\bigl[\substack{𝑸 _ {Z _ {1}Z _ {1}}\cr 𝑸 _ {Z _ {2}Z _ {1}}}\mkern4mu \substack{𝑸 _ {Z _ {1}Y _ {2}}\cr 𝑸 _ {Z _ {2}Y _ {2}}}\bigr] = \bigl[\substack{𝑸 _ {Z _ {1}Z _ {1}}\cr 0}\mkern4mu \substack{𝑸 _ {Z _ {1}Y _ {2}}\cr 𝑸 _ {\widetilde{Z} _ {2}Y _ {2}}}\bigr]$ where $\widetilde{Z} _ {2} := Z _ {2} - 𝑸 _ {Z _ {2}Z _ {1}}𝑸 _ {Z _ {1}Z _ {1}}^{-1}Z _ {1}$ is the population residual of $Z _ {2}$ projected orthogonal to $Z _ {1}$ and $𝑸 _ {\widetilde{Z} _ {2}Y _ {2}} := 𝔼[\widetilde{Z} _ {2}Y _ {2}^{\prime}] = 𝑸 _ {Z _ {2}Y _ {2}} - 𝑸 _ {Z _ {2}Z _ {1}}𝑸 _ {Z _ {1}Z _ {1}}^{-1}𝑸 _ {Z _ {1}Y _ {2}} \in ℝ^{\ell _ {2} \times k _ {2}}$. By block-triangular rank additivity (Horn and Johnson (2012, Section 0.8.5)), $\mathop{\mathrm{rank}}\nolimits(𝑸 _ {ZX}) = \mathop{\mathrm{rank}}\nolimits(𝑸 _ {Z _ {1}Z _ {1}}) + \mathop{\mathrm{rank}}\nolimits(𝑸 _ {\widetilde{Z} _ {2}Y _ {2}}) = k _ {1} + \mathop{\mathrm{rank}}\nolimits(𝑸 _ {\widetilde{Z} _ {2}Y _ {2}})$, so the full-rank relevance condition (12.7) holds if and only if $\mathop{\mathrm{rank}}\nolimits(𝑸 _ {\widetilde{Z} _ {2}Y _ {2}}) = k _ {2}$ (the excluded instruments $Z _ {2}$ retain full column-rank covariance $k _ {2}$ with $Y _ {2}$ *after* partialling out the included exogenous regressors $Z _ {1}$).

**Note.** Defines the relevance condition, partitions $Z = (Z _ 1, Z _ 2) = (X _ 1, Z _ 2)$ into $k _ 1$ included and $\ell _ 2$ excluded exogenous variables, writes the structural equation as (12.9), and defines just-identified ($\ell = k$) and over-identified ($\ell \gt k$) models. Section 12.5 Instruments. Source passage: Ch_12/Ch_12.md, lines 221-244; manuscript p. 336-337.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Definition (12.7 linear reduced form and least squares estimators)

**Depends on:** Definition 12.1, Definition (12.5 included and excluded exogenous variables and identification order)

**Statement.**
The reduced form is the relationship between the endogenous regressors $Y _ {2}$ and the instruments $Z$. A linear reduced form model for $Y _ {2}$ is

$$
    Y _ {2}=\Gamma^{\prime} Z+u _ {2}=\Gamma _ {12}^{\prime} Z _ {1}+\Gamma _ {22}^{\prime} Z _ {2}+u _ {2} \qquad (12.10)
$$

This is a multivariate regression as introduced in Chapter 11. The $\ell \times k _ {2}$ coefficient matrix $\Gamma$ is defined by linear projection:

$$
    \Gamma=𝔼\left[Z Z^{\prime}\right]^{-1} 𝔼\left[Z Y _ {2}^{\prime}\right] \qquad (12.11)
$$

This implies $𝔼\left[Z u _ {2}^{\prime}\right]=0$. The projection coefficient (12.11) is well defined and unique under (12.6).

We also construct the reduced form for $Y _ {1}$. Substitute (12.10) into (12.9) to obtain

$$
    \begin{aligned}
    Y _ {1} & =Z _ {1}^{\prime} \beta _ {1}+\left(\Gamma _ {12}^{\prime} Z _ {1}+\Gamma _ {22}^{\prime} Z _ {2}+u _ {2}\right)^{\prime} \beta _ {2}+e \cr
    & =Z _ {1}^{\prime} \lambda _ {1}+Z _ {2}^{\prime} \lambda _ {2}+u _ {1}  \qquad (12.12)
    \end{aligned}
$$

$$
    \begin{aligned}
    & =Z^{\prime} \lambda+u _ {1} \qquad (12.13)
    \end{aligned}
$$

where

$$
    \begin{aligned}
    & \lambda _ {1}=\beta _ {1}+\Gamma _ {12} \beta _ {2}  \qquad (12.14)
    \end{aligned}
$$

$$
    \begin{aligned}
    & \lambda _ {2}=\Gamma _ {22} \beta _ {2}  \qquad (12.15)\cr
    & u _ {1}=u _ {2}^{\prime} \beta _ {2}+e .
    \end{aligned}
$$

We can also write

$$
    \lambda=\bar{\Gamma} \beta \qquad (12.16)
$$

where

$$
    \bar{\Gamma}=\left[\begin{array}{cc}
    𝑰 _ {k _ {1}} & \Gamma _ {12} \cr
    0 & \Gamma _ {22}
    \end{array}\right]=\left[\begin{array}{c}
    𝑰 _ {k _ {1}} \cr
    0
    \end{array} \nobreakspace\Gamma\right] .
$$

Together, the reduced form equations for the system are

$$
    \begin{aligned}
    & Y _ {1}=\lambda^{\prime} Z+u _ {1} \cr
    & Y _ {2}=\Gamma^{\prime} Z+u _ {2} .
    \end{aligned}
$$

or

$$
    \vec{Y}=\left[\begin{array}{cc}
    \lambda _ {1}^{\prime} & \lambda _ {2}^{\prime} \cr
    \Gamma _ {12}^{\prime} & \Gamma _ {22}^{\prime}
    \end{array}\right] Z+u \qquad (12.17)
$$

where $u=\left(u _ {1}, u _ {2}\right)$.

The relationships (12.14)-(12.16) are critically important for understanding the identification of the structural parameters $\beta _ {1}$ and $\beta _ {2}$, as we discuss below. These equations show the tight relationship between the structural parameters ( $\beta _ {1}$ and $\beta _ {2}$ ) and the reduced form parameters ( $\Gamma$ and $\lambda$ ).

The reduced form equations are projections so the coefficients may be estimated by least squares (see Chapter 11). The least squares estimators of (12.11) and (12.13) are

$$
    \begin{aligned}
    \widehat{\Gamma} & =\left(\sum _ {i=1}^{n} Z _ {i} Z _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} Z _ {i} Y _ {2 i}^{\prime}\right)  \qquad (12.18)
    \end{aligned}
$$

$$
    \begin{aligned}
    \widehat{\lambda} & =\left(\sum _ {i=1}^{n} Z _ {i} Z _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} Z _ {i} Y _ {1 i}\right) . \qquad (12.19)
    \end{aligned}
$$

**Referenced equations:**

$$
    \begin{aligned}
    𝔼\left[Z Z^{\prime}\right] & \gt0  \qquad (12.6)
    \end{aligned}
$$

$$
    Y _ {1}=Z _ {1}^{\prime} \beta _ {1}+Y _ {2}^{\prime} \beta _ {2}+e . \qquad (12.9)
$$

**Note (addendum).** Mathematical completion: Existence and uniqueness of the population reduced-form matrices $\Gamma \in ℝ^{\ell \times k _ {2}}$ in (12.11) and $\lambda \in ℝ^{\ell}$ in (12.13) require $𝔼[Y _ {1}^{2}] \lt \infty$, $𝔼\Vert Y _ {2}\Vert^{2} \lt \infty$, $𝔼\Vert Z\Vert^{2} \lt \infty$, and $𝑸 _ {ZZ} = 𝔼[ZZ^{\prime}] \gt 0$ (`Theorem 2.9`). Crucially, substituting (12.10) into (12.9) makes $Y _ {1} = Z^{\prime}\lambda + u _ {1}$ with $\lambda = \bar{\Gamma}\beta$ and $u _ {1} = u _ {2}^{\prime}\beta _ {2} + e$ the *population linear projection* of $Y _ {1}$ onto $Z$ (and not merely an algebraic identity) if and only if instrument exogeneity (12.5) ($𝔼[Z e] = 0$) holds: indeed, since $𝔼[Zu _ {2}^{\prime}] = 0$ by construction of the linear projection (12.11), we have $𝔼[Zu _ {1}] = 𝔼[Zu _ {2}^{\prime}]\beta _ {2} + 𝔼[Ze] = 𝔼[Ze]$, which vanishes if and only if $𝔼[Z e] = 0$, in which case $𝔼[ZZ^{\prime}]^{-1}𝔼[ZY _ {1}] = 𝔼[ZZ^{\prime}]^{-1}𝔼[Z(Z^{\prime}\bar{\Gamma}\beta + u _ {1})] = \bar{\Gamma}\beta = \lambda$! Also note that because $Z _ {1}$ is the first $k _ {1}$ coordinates of $Z$, projecting $Z _ {1}$ onto $Z$ gives $𝔼[ZZ^{\prime}]^{-1}𝔼[ZZ _ {1}^{\prime}] = [𝑰 _ {k _ {1}}, 0]^{\prime}$, which justifies $\bar{\Gamma} = [[𝑰 _ {k _ {1}}, 0]^{\prime}, \Gamma] = 𝔼[ZZ^{\prime}]^{-1}𝔼[ZX^{\prime}]$. In finite samples, the reduced-form OLS estimators $(\widehat{\Gamma}, \widehat{\lambda})$ in (12.18)–(12.19) exist and are unique if and only if $\sum _ {i=1}^{n}Z _ {i}Z _ {i}^{\prime} \gt 0$, i.e., $\mathop{\mathrm{rank}}\nolimits(𝒁) = \ell$ (requiring $n \ge \ell$).

**Note.** Defines the multivariate linear projection reduced form for $Y _ 2$ and $Y _ 1$ in (12.10)-(12.17), the parameter mapping $\lambda = \bar{\Gamma}\beta$ in (12.16), and the reduced-form OLS estimators $(\widehat{\Gamma}, \widehat{\lambda})$ in (12.18)-(12.19). Section 12.7 Reduced Form. Source passage: Ch_12/Ch_12.md, lines 298-394; manuscript p. 339.

---

### Definition (12.8 parameter identification)

**Depends on:** Definition 12.1, Definition (12.7 linear reduced form and least squares estimators)

**Statement.**
A parameter is **identified** if it is a unique function of the probability distribution of the observables. One way to show that a parameter is identified is to write it as an explicit function of population moments. For example, the reduced form coefficient matrices $\Gamma$ and $\lambda$ are identified because they can be written as explicit functions of the moments of the variables $(Y, X, Z)$. That is,

$$
    \begin{aligned}
    \Gamma & =𝔼\left[Z Z^{\prime}\right]^{-1} 𝔼\left[Z Y _ {2}^{\prime}\right]  \qquad (12.20)
    \end{aligned}
$$

$$
    \begin{aligned}
    \lambda & =𝔼\left[Z Z^{\prime}\right]^{-1} 𝔼\left[Z Y _ {1}\right] . \qquad (12.21)
    \end{aligned}
$$

These are uniquely determined by the probability distribution of ( $Y _ {1}, Y _ {2}, Z$ ) if Definition 12.1 holds, because this includes the requirement that $𝔼\left[Z Z^{\prime}\right]$ is invertible.

**Note (addendum).** Mathematical completion: Formally (`hansen_2022_probabilitystatistics :: Definition 11.1`; Koopmans and Reiersøl (1950, Section 2); Matzkin (2007, Section 2)), let $𝒫 = \lbrace P _ {\theta} : \theta \in \Theta\rbrace$ be a family of structural probability models indexed by $\theta \in \Theta$, and let $\Pi(P _ {\theta})$ denote the induced probability distribution of the observable vector $W = (Y _ {1}, Y _ {2}^{\prime}, Z^{\prime})^{\prime}$ on $(ℝ^{1 + k _ {2} + \ell}, ℬ)$. A structural parameter $\psi : \Theta \to \Psi$ is *point-identified* at $\theta _ {0} \in \Theta$ relative to $𝒫$ if for every $\theta \in \Theta$, $\Pi(P _ {\theta}) = \Pi(P _ {\theta _ {0}}) \implies \psi(\theta) = \psi(\theta _ {0})$ (globally point-identified on $\Theta$ if $\psi(\theta) = \Phi(\Pi(P _ {\theta}))$ for a single well-defined map $\Phi$ on $\lbrace\Pi(P _ {\theta}) : \theta \in \Theta\rbrace$). On the class of distributions with $𝔼[Y _ {1}^{2}] \lt \infty$, $𝔼\Vert Y _ {2}\Vert^{2} \lt \infty$, $𝔼\Vert Z\Vert^{2} \lt \infty$, and $𝔼[ZZ^{\prime}] \gt 0$, the moment functionals $\Gamma(\Pi) = (\int zz^{\prime}\thinspace d\Pi)^{-1}(\int zy _ {2}^{\prime}\thinspace d\Pi)$ and $\lambda(\Pi) = (\int zz^{\prime}\thinspace d\Pi)^{-1}(\int zy _ {1}\thinspace d\Pi)$ in (12.20)–(12.21) are uniquely determined rational functions of the second moments of $\Pi$.

**Note.** Defines identification of a parameter as being uniquely determined by the joint probability distribution of the observables. Section 12.8 Identification. Source passage: Ch_12/Ch_12.md, lines 398-412; manuscript p. 340.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Koopmans, Tjalling C. and Olav Reiersøl (1950): “The identification of structural characteristics,” *The Annals of Mathematical Statistics*, 21, 165-181. · [DOI 10.1214/aoms/1177729837](https://doi.org/10.1214/aoms/1177729837) (3) Matzkin, Rosa L. (2007): “Nonparametric identification,” in James J. Heckman and Edward E. Leamer (editors) *Handbook of Econometrics*, Volume 6B, 5307-5368, North Holland. · [DOI 10.1016/s1573-4412(07)06073-4](https://doi.org/10.1016/s1573-4412%2807%2906073-4)

---

### Result (12.8 rank condition and identification of structural parameters from reduced form)

**Depends on:** Definition 12.1, Definition (12.5 included and excluded exogenous variables and identification order), Definition (12.7 linear reduced form and least squares estimators), Definition (12.8 parameter identification)

**Regime.** population moments satisfying Definition 12.1(1)-(2), i.e. E[Ze] = 0 and E[ZZ'] > 0

**Delivers.** equivalence of rank(Gamma_bar) = k, rank(E[ZX']) = k, and rank(Gamma_22) = k_2, and closed-form recovery of beta

**Statement.**
$\beta$ is identified if $\mathop{\mathrm{rank}}\nolimits(\bar{\Gamma})=k$, which is true if and only if $\mathop{\mathrm{rank}}\nolimits\left(\Gamma _ {22}\right)=k _ {2}$ (by the upper-diagonal structure of $\bar{\Gamma}$ ). Thus the key to identification of the model rests on the $\ell _ {2} \times k _ {2}$ matrix $\Gamma _ {22}$ in (12.10). To see this, recall the reduced form relationships (12.14)-(12.15). We can see that $\beta _ {2}$ is identified from (12.15) alone, and the necessary and sufficient condition is $\mathop{\mathrm{rank}}\nolimits\left(\Gamma _ {22}\right)=k _ {2}$. If this is satisfied then the solution equals $\beta _ {2}=\left(\Gamma _ {22}^{\prime} \Gamma _ {22}\right)^{-1} \Gamma _ {22}^{\prime} \lambda _ {2} . \beta _ {1}$ is identified from this and (12.14), with the explicit solution $\beta _ {1}=\lambda _ {1}-\Gamma _ {12}\left(\Gamma _ {22}^{\prime} \Gamma _ {22}\right)^{-1} \Gamma _ {22}^{\prime} \lambda _ {2}$. In the just-identified case $\left(\ell _ {2}=k _ {2}\right)$ these equations simplify as $\beta _ {2}=\Gamma _ {22}^{-1} \lambda _ {2}$ and $\beta _ {1}=\lambda _ {1}-\Gamma _ {12} \Gamma _ {22}^{-1} \lambda _ {2}$.

**Referenced equations:**

$$
    Y _ {2}=\Gamma^{\prime} Z+u _ {2}=\Gamma _ {12}^{\prime} Z _ {1}+\Gamma _ {22}^{\prime} Z _ {2}+u _ {2} \qquad (12.10)
$$

$$
    \begin{aligned}
    & \lambda _ {1}=\beta _ {1}+\Gamma _ {12} \beta _ {2}  \qquad (12.14)
    \end{aligned}
$$

$$
    \begin{aligned}
    & \lambda _ {2}=\Gamma _ {22} \beta _ {2}  \qquad (12.15)\cr
    & u _ {1}=u _ {2}^{\prime} \beta _ {2}+e .
    \end{aligned}
$$

$$
    \lambda=\bar{\Gamma} \beta \qquad (12.16)
$$

$$
    \begin{aligned}
    \mathop{\mathrm{rank}}\nolimits\left(𝔼\left[Z X^{\prime}\right]\right) & =k . \qquad (12.7)
    \end{aligned}
$$

**Proof.**
We are interested in the structural parameter $\beta$. It relates to $(\lambda, \Gamma)$ through (12.16). $\beta$ is identified if it uniquely determined by this relation. This is a set of $\ell$ equations with $k$ unknowns with $\ell \geq k$. From linear algebra we know that there is a unique solution if and only if $\bar{\Gamma}$ has full rank $k$.

$$
    \mathop{\mathrm{rank}}\nolimits(\bar{\Gamma})=k . \qquad (12.22)
$$

Under (12.22) $\beta$ can be uniquely solved from (12.16). If (12.22) fails then (12.16) has fewer equations than coefficients so there is not a unique solution.

We can write $\bar{\Gamma}=𝔼\left[Z Z^{\prime}\right]^{-1} 𝔼\left[Z X^{\prime}\right]$. Combining this with (12.16) we obtain

$$
    𝔼\left[Z Z^{\prime}\right]^{-1} 𝔼\left[Z Y _ {1}\right]=𝔼\left[Z Z^{\prime}\right]^{-1} 𝔼\left[Z X^{\prime}\right] \beta
$$

or

$$
    𝔼\left[Z Y _ {1}\right]=𝔼\left[Z X^{\prime}\right] \beta
$$

which is a set of $\ell$ equations with $k$ unknowns. This has a unique solution if (and only if)

$$
    \mathop{\mathrm{rank}}\nolimits\left(𝔼\left[Z X^{\prime}\right]\right)=k \qquad (12.23)
$$

which was listed in (12.7) as a condition of Definition 12.1. (Indeed, this is why it was listed as part of the definition.) We can also see that (12.22) and (12.23) are equivalent ways of expressing the same requirement. If this condition fails then $\beta$ will not be identified. The condition (12.22)-(12.23) is called the **relevance condition**.

It is useful to have explicit expressions for the solution $\beta$. The easiest case is when $\ell=k$. Then (12.22) implies $\bar{\Gamma}$ is invertible so the structural parameter equals $\beta=\bar{\Gamma}^{-1} \lambda$. It is a unique solution because $\bar{\Gamma}$ and $\lambda$ are unique and $\bar{\Gamma}$ is invertible.

When $\ell\gt k$ we can solve for $\beta$ by applying least squares to the system of equations $\lambda=\bar{\Gamma} \beta$. This is $\ell$ equations with $k$ unknowns and no error. The least squares solution is $\beta=\left(\bar{\Gamma}^{\prime} \bar{\Gamma}\right)^{-1} \bar{\Gamma}^{\prime} \lambda$. Under (12.22) the matrix $\bar{\Gamma}^{\prime} \bar{\Gamma}$ is invertible so the solution is unique.

**Note (addendum).** Mathematical completion: Assume $(Y _ {1}, Y _ {2}, Z)$ has finite second moments ($𝔼[Y _ {1}^{2}], 𝔼\Vert Y _ {2}\Vert^{2}, 𝔼\Vert Z\Vert^{2} \lt \infty$) and satisfies parts (12.5)–(12.6) of `Definition 12.1` ($𝔼[Z e] = 0$ and $𝑸 _ {ZZ} := 𝔼[ZZ^{\prime}] \gt 0$). Complete proof of the four equivalent rank characterizations and uniqueness: (1) *Moment-system identification*: Under $𝔼[Z(Y _ {1} - X^{\prime}\beta)] = 0$, any observationally equivalent structural parameter $\widetilde{\beta} \in ℝ^{k}$ satisfying $𝔼[Z(Y _ {1} - X^{\prime}\widetilde{\beta})] = 0$ obeys $𝑸 _ {ZX}(\widetilde{\beta} - \beta) = 0$ where $𝑸 _ {ZX} := 𝔼[ZX^{\prime}] \in ℝ^{\ell \times k}$. By the rank-nullity theorem, $\ker(𝑸 _ {ZX}) = \lbrace0\rbrace \iff \mathop{\mathrm{rank}}\nolimits(𝑸 _ {ZX}) = k$ (conversely, if $\mathop{\mathrm{rank}}\nolimits(𝑸 _ {ZX}) \lt k$ and no further restrictions are placed on $(e, u _ {2})$ beyond $𝔼[Z e] = 0$, choosing any $d \in \ker(𝑸 _ {ZX}) \setminus \lbrace0\rbrace$ sets $\widetilde{\beta} := \beta + d \neq \beta$ and $\widetilde{e} := e - X^{\prime}d$ with $𝔼[Z\widetilde{e}] = 𝔼[Ze] - 𝑸 _ {ZX}d = 0$, proving non-identification!). In particular, the order condition $\ell \ge k$ is necessary ONLY: for $k _ {1} = 1, k _ {2} = 1, \ell _ {2} = 2$ ($\ell = 3 \gt k = 2$) with $Z = (1, Z _ {21}, Z _ {22})^{\prime}$, $\mathop{\mathrm{Cov}}\nolimits(Z _ {2}) = 𝑰 _ {2}$, and $Y _ {2} = 1 + u _ {2}$ independent of $Z _ {2}$ ($\Gamma _ {22} = 0$), $\ell \gt k$ holds yet $\mathop{\mathrm{rank}}\nolimits(𝑸 _ {ZX}) = 1 \lt 2$ and every $\widetilde{\beta} _ {2} \in ℝ$ is observationally equivalent. (2) *Equivalence with* $\mathop{\mathrm{rank}}\nolimits(\bar{\Gamma}) = k$: Since $\bar{\Gamma} = 𝑸 _ {ZZ}^{-1}𝑸 _ {ZX}$ and $𝑸 _ {ZZ}^{-1} \in \mathrm{GL} _ {\ell}(ℝ)$, left multiplication by an invertible matrix preserves column-space dimension, so $\mathop{\mathrm{rank}}\nolimits(\bar{\Gamma}) = \mathop{\mathrm{rank}}\nolimits(𝑸 _ {ZX})$. (3) *Equivalence with* $\mathop{\mathrm{rank}}\nolimits(\Gamma _ {22}) = k _ {2}$ *and partialled-out rank*: Since $\bar{\Gamma} = \bigl[\substack{𝑰 _ {k _ {1}}\cr 0}\mkern4mu \substack{\Gamma _ {12}\cr \Gamma _ {22}}\bigr]$ is block upper-triangular with invertible $(1, 1)$ block $𝑰 _ {k _ {1}}$, row reduction $\bigl[\substack{𝑰 _ {k _ {1}}\cr 0}\mkern4mu \substack{-\Gamma _ {12}\Gamma _ {22}^{+}\cr 𝑰 _ {\ell _ {2}}}\bigr]$ or direct kernel computation ($\bar{\Gamma}(d _ {1}^{\prime}, d _ {2}^{\prime})^{\prime} = 0 \iff d _ {1} = -\Gamma _ {12}d _ {2}$ and $\Gamma _ {22}d _ {2} = 0$) yields $\dim\ker(\bar{\Gamma}) = \dim\ker(\Gamma _ {22})$, hence $\mathop{\mathrm{rank}}\nolimits(\bar{\Gamma}) = k _ {1} + \mathop{\mathrm{rank}}\nolimits(\Gamma _ {22})$ (Horn and Johnson (2012, Section 0.8.5)); moreover, by partitioned inversion of $𝑸 _ {ZZ} \gt 0$ (`Result (A.6 partitioned matrix inverse)`), $\Gamma _ {22} = 𝑸 _ {\widetilde{Z} _ {2}\widetilde{Z} _ {2}}^{-1}𝑸 _ {\widetilde{Z} _ {2}Y _ {2}}$ where $\widetilde{Z} _ {2} := Z _ {2} - 𝑸 _ {Z _ {2}Z _ {1}}𝑸 _ {Z _ {1}Z _ {1}}^{-1}Z _ {1}$ has $𝑸 _ {\widetilde{Z} _ {2}\widetilde{Z} _ {2}} \gt 0$, so $\mathop{\mathrm{rank}}\nolimits(\Gamma _ {22}) = \mathop{\mathrm{rank}}\nolimits(𝑸 _ {\widetilde{Z} _ {2}Y _ {2}}) = k _ {2}$. (4) *Invariance of closed-form recovery under consistent overidentification*: Under $\lambda = \bar{\Gamma}\beta$ and $\mathop{\mathrm{rank}}\nolimits(\bar{\Gamma}) = k$, $\bar{\Gamma}^{\prime}𝑾\bar{\Gamma} \gt 0$ (`Theorem A.4`) for *every* symmetric positive-definite weight matrix $𝑾 \in ℝ^{\ell \times \ell}$, and $(\bar{\Gamma}^{\prime}𝑾\bar{\Gamma})^{-1}\bar{\Gamma}^{\prime}𝑾\lambda = (\bar{\Gamma}^{\prime}𝑾\bar{\Gamma})^{-1}\bar{\Gamma}^{\prime}𝑾\bar{\Gamma}\beta = \beta$ recovers the exact same $\beta$ whether $𝑾 = 𝑰 _ {\ell}$ (giving $(\bar{\Gamma}^{\prime}\bar{\Gamma})^{-1}\bar{\Gamma}^{\prime}\lambda$ in the proof) or $𝑾 = 𝑸 _ {Z Z}$ (giving the 2SLS population estimand $(𝑸 _ {X Z}𝑸 _ {Z Z}^{-1}𝑸 _ {Z X})^{-1}𝑸 _ {X Z}𝑸 _ {Z Z}^{-1}𝔼[Z Y _ {1}]$), whereas under misspecification $\lambda \notin \mathop{\mathrm{col}}\nolimits(\bar{\Gamma})$ different $𝑾 \gt 0$ define distinct pseudo-true projections.

**Note.** The derivation from $\lambda = \bar{\Gamma}\beta$ and $𝔼[ZY _ 1] = 𝔼[ZX']\beta$, including explicit solutions for $\ell = k$ and $\ell \gt k$, immediately precedes the summary statement. Section 12.8 Identification. Source passage: Ch_12/Ch_12.md, lines 446-446; proof lines 414-444; manuscript p. 340.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/TwoSLSAndAsymptotics.lean#L498-L707)

---

[Next part](part_02.md)
