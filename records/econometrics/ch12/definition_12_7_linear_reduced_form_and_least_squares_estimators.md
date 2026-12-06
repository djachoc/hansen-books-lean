[Econometrics: records](../README.md) / [`ch12`](README.md)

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
