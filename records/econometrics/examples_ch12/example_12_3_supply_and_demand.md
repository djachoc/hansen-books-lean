[Econometrics: records](../README.md) / [`examples_ch12`](README.md)

### Example (12.3 supply and demand)

**Depends on:** Definition (12.2 structural equation and endogeneity), Result (12.2 inconsistency and endogeneity bias of OLS)

**Statement.**
**Example: Supply and Demand.** The variables $Q$ and $P$ (quantity and price) are determined jointly by the demand equation

$$
    Q=-\beta _ {1} P+e _ {1}
$$

and the supply equation

$$
    Q=\beta _ {2} P+e _ {2} .
$$

Assume that $e=\left(e _ {1}, e _ {2}\right)$ satisfies $𝔼[e]=0$ and $𝔼\left[e e^{\prime}\right]=𝑰 _ {2}$ (the latter for simplicity). The question is: if we regress $Q$ on $P$, what happens?

It is helpful to solve for $Q$ and $P$ in terms of the errors. In matrix notation,

$$
    \left[\begin{array}{cc}
    1 & \beta _ {1} \cr
    1 & -\beta _ {2}
    \end{array}\right]\binom{Q}{P}=\binom{e _ {1}}{e _ {2}}
$$

so

$$
    \begin{aligned}
    \binom{Q}{P} & =\left[\begin{array}{cc}
    1 & \beta _ {1} \cr
    1 & -\beta _ {2}
    \end{array}\right]^{-1}\binom{e _ {1}}{e _ {2}} \cr
    & =\left[\begin{array}{cc}
    \beta _ {2} & \beta _ {1} \cr
    1 & -1
    \end{array}\right]\binom{e _ {1}}{e _ {2}}\left(\frac{1}{\beta _ {1}+\beta _ {2}}\right) \cr
    & =\binom{\left(\beta _ {2} e _ {1}+\beta _ {1} e _ {2}\right) /\left(\beta _ {1}+\beta _ {2}\right)}{\left(e _ {1}-e _ {2}\right) /\left(\beta _ {1}+\beta _ {2}\right)} .
    \end{aligned}
$$

The projection of $Q$ on $P$ yields $Q=\beta^{\ast} P+e^{\ast}$ with $𝔼\left[P e^{\ast}\right]=0$ and the projection coefficient is

$$
    \beta^{\ast}=\frac{𝔼[P Q]}{𝔼\left[P^{2}\right]}=\frac{\beta _ {2}-\beta _ {1}}{2} .
$$

The projection coefficient $\beta^{\ast}$ equals neither the demand slope $\beta _ {1}$ nor the supply slope $\beta _ {2}$, but equals an average of the two. (The fact that it is a simple average is an artifact of the covariance structure.)

The OLS estimator satisfies $\widehat{\beta} \xrightarrow[p]{ } \beta^{\ast}$ and the limit does not equal either $\beta _ {1}$ or $\beta _ {2}$. This is called **simultaneous equations bias**. This occurs generally when $Y$ and $X$ are jointly determined, as in a market equilibrium.

Generally, when both the dependent variable and a regressor are simultaneously determined then the regressor should be treated as endogenous.

To illustrate, Figure 12.1(b) draws a supply/demand model with Quantity on the y -axis and Price on the x-axis. The supply and demand equations are $Q=P+\varepsilon _ {1}$ and $Q=4-P-\varepsilon _ {2}$, respectively. Suppose that the errors each have the Rademacher distribution $\varepsilon \in\lbrace-1,+1\rbrace$. This model has four equilibrium outcomes, marked by the four points in the figure. The regression line through these four points has a slope of zero and is marked as "Regression". This is what would be measured by a least squares regression of observed quantity on observed price. This is endogeneity bias due to simultaneity.

**Note (addendum).** Mathematical completion: Solving the simultaneous linear system requires the non-parallelism determinant condition $\det\bigl[\substack{1\cr 1}\mkern4mu \substack{\beta _ {1}\cr -\beta _ {2}}\bigr] = -(\beta _ {1} + \beta _ {2}) \neq 0$ (achieved under normal downward-sloping demand $\beta _ {1} \gt 0$ and upward-sloping supply $\beta _ {2} \gt 0$). Relaxing the simplifying covariance normalization $𝔼[ee^{\prime}] = 𝑰 _ {2}$ to a general zero-mean covariance matrix $𝔼[ee^{\prime}] = \bigl[\substack{\sigma _ {1}^{2}\cr \sigma _ {12}}\mkern4mu \substack{\sigma _ {12}\cr \sigma _ {2}^{2}}\bigr]$ with $\mathop{\mathrm{Var}}\nolimits(e _ {1} - e _ {2}) = \sigma _ {1}^{2} - 2\sigma _ {12} + \sigma _ {2}^{2} \gt 0$ (so $𝔼[P^{2}] \gt 0$), direct substitution of $P = (e _ {1} - e _ {2})/(\beta _ {1} + \beta _ {2})$ and $Q = (\beta _ {2}e _ {1} + \beta _ {1}e _ {2})/(\beta _ {1} + \beta _ {2})$ yields the exact general simultaneity limit $\beta^{\ast} = \frac{𝔼[PQ]}{𝔼[P^{2}]} = \frac{\beta _ {2}(\sigma _ {1}^{2} - \sigma _ {12}) - \beta _ {1}(\sigma _ {2}^{2} - \sigma _ {12})}{\sigma _ {1}^{2} - 2\sigma _ {12} + \sigma _ {2}^{2}}$. In particular, when demand and supply shocks are uncorrelated ($\sigma _ {12} = 0$), $\beta^{\ast} = w\beta _ {2} + (1 - w)(-\beta _ {1})$ with $w := \frac{\sigma _ {1}^{2}}{\sigma _ {1}^{2} + \sigma _ {2}^{2}} \in [0, 1]$ is a convex variance-weighted average of the supply slope $\beta _ {2}$ (traced out by demand shifts $\sigma _ {1}^{2}$) and the demand slope $-\beta _ {1}$ (traced out by supply shifts $\sigma _ {2}^{2}$), reducing to $(\beta _ {2} - \beta _ {1})/2$ when $\sigma _ {1}^{2} = \sigma _ {2}^{2}$. In Figure 12.1(b), $Q = P + \varepsilon _ {1}$ and $Q = 4 - P - \varepsilon _ {2}$ with independent Rademacher $\varepsilon _ {1}, \varepsilon _ {2} \in \lbrace-1, +1\rbrace$ yield the four equally likely equilibria $(P, Q) \in \lbrace(1, 2), (2, 3), (2, 1), (3, 2)\rbrace$, for which $\bar{P} = 2$, $\bar{Q} = 2$, and $\mathop{\mathrm{Cov}}\nolimits(P, Q) = 0$ give exact zero projection slope.

**Note.** Derives simultaneous equations bias when quantity and price are jointly determined in market equilibrium. Section 12.3 Examples. Source passage: Ch_12/Ch_12.md, lines 101-152; manuscript p. 334-335.
