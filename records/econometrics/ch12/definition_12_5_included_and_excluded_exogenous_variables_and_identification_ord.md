[Econometrics: records](../README.md) / [`ch12`](README.md)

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
