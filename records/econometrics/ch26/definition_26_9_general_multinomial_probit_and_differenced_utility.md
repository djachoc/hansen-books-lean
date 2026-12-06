[Econometrics: records](../README.md) / [`ch26`](README.md)

### Definition (26.9 general multinomial probit and differenced utility)

**Depends on:** Definition (26.8 simple multinomial probit and MLE)

**Statement.**
A model which avoids the correlation constraints of multinomial and nested logit is **general multinomial probit**, which is (26.17) with the error vector $\varepsilon \sim \mathrm{N}(0, \Sigma)$ and unconstrained $\Sigma$.

Identification of the coefficients is the same as multinomial logit. The coefficients $\beta _ {j}$ and $\gamma$ are only identified up to scale, and the coefficients $\beta _ {j}$ are only identified relative to a base alternative $J$.

Identification of the covariance matrix $\Sigma$ requires more attention. It turns out to be useful to rewrite the model in terms of differenced utility, where differences are taken with respect to the base alternative $J$. The differenced utilities are

$$
    U _ {j}^{\ast}-U _ {J}^{\ast}=W^{\prime}\left(\beta _ {j}-\beta _ {J}\right)+\left(X _ {j}-X _ {J}\right)^{\prime} \gamma+\varepsilon _ {j J} \qquad (26.19)
$$

where $\varepsilon _ {j J}=\varepsilon _ {j}-\varepsilon _ {J}$. Let $\Sigma _ {J}$ be the covariance matrix of $\varepsilon _ {j J}$ for $j=1, \ldots, J-1$. For example, suppose that the errors $\varepsilon _ {j}$ are i.i.d. $\mathrm{N}(0,1)$. In this case $\Sigma _ {J}$ equals

$$
    \Sigma _ {J}=\left[\begin{array}{cccc}
    2 & 1 & \cdots & 1 \cr
    1 & 2 & \cdots & 1 \cr
    \vdots & \vdots & \ddots & \vdots \cr
    1 & 1 & \cdots & 2
    \end{array}\right] . \qquad (26.20)
$$

The scale of (26.19) is not identified so $\Sigma _ {J}$ is normalizing by fixing one diagonal element of $\Sigma _ {J}$. In Stata, for example, `cmmprobit` normalizes the variance of one element - the "scale alternative" - to 2, in order to match the case (26.20). Consequently, $\Sigma _ {J}$ has $(J-1) J / 2-1$ free covariance parameters.

**Referenced equations:**

$$
    U _ {j}^{\ast}=W^{\prime} \beta _ {j}+X _ {j}^{\prime} \gamma+\varepsilon _ {j} \qquad (26.17)
$$

**Note (addendum).** Mathematical completion (proof of covariance identification and $\frac{J(J-1)}{2} - 1$ parameter count): Let $M _ {J} := [I _ {J-1},\thinspace -𝟏 _ {J-1}] \in ℝ^{(J-1) \times J}$ be the differencing matrix with respect to base alternative $J$, so $\varepsilon^{(J)} := (\varepsilon _ {1J}, \dots, \varepsilon _ {J-1,J})' = M _ {J}\varepsilon \sim \mathrm{N}(0, \Sigma _ {J})$ where $\Sigma _ {J} = M _ {J}\Sigma M _ {J}'$ has entries $(\Sigma _ {J}) _ {j\ell} = \Sigma _ {j\ell} + \Sigma _ {JJ} - \Sigma _ {jJ} - \Sigma _ {\ell J}$ (at $\Sigma = I _ {J}$, $\Sigma _ {J} = I _ {J-1} + 𝟏 _ {J-1}𝟏 _ {J-1}'$, giving diagonal ${2}$ and off-diagonal ${1}$ in (26.20)). Non-degeneracy of the $(J-1)$-dimensional Gaussian orthant probabilities requires $\Sigma _ {J} \gt 0$ (positive definite). Because $M _ {J}𝟏 _ {J} = 0$, replacing $\Sigma$ by $\widetilde{\Sigma} = \Sigma + 𝟏 _ {J}a' + a𝟏 _ {J}' + c𝟏 _ {J}𝟏 _ {J}' \ge 0$ ($a \in ℝ^{J}, c \in ℝ$) satisfies $M _ {J}\widetilde{\Sigma}M _ {J}' = \Sigma _ {J}$ and leaves the joint law of utility differences (26.19)—hence all choice probabilities—identical; thus $J$ of the $\frac{J(J+1)}{2}$ entries of $\Sigma$ are non-identified, leaving only the $\frac{J(J-1)}{2}$ distinct entries of symmetric $\Sigma _ {J}$ ($\frac{J(J+1)}{2} - J = \frac{J(J-1)}{2}$). Finally, multiplying $(\beta _ {j} - \beta _ {J}, \gamma, \varepsilon^{(J)})$ by $s \gt 0$ rescales $\Sigma _ {J} \mapsto s^{2}\Sigma _ {J}$ without changing $\mathop{\mathrm{argmax}}\nolimits _ {j} U _ {j}^{\ast}$; fixing one positive diagonal entry $(\Sigma _ {J}) _ {11} = 2$ reduces the free covariance parameters to $\frac{J(J-1)}{2} - 1$ (${0}$ for $J = 2$, ${2}$ for $J = 3$, ${5}$ for $J = 4$; Dansie (1985); Bunch (1991, Theorem 1)). Point identification of $(\beta _ {1}, \dots, \beta _ {J-1}, \gamma, \Sigma _ {J})$ holds when an alternative-varying regressor $X _ {j}$ with ${\gamma \ne 0}$ has full-dimensional support on $ℝ^{J-1}$ given $W$, whereas with only alternative-invariant regressors $W$ identification relies thinly on Gaussian tail nonlinearity (Bunch (1991, Theorem 1); Keane (1992)).

**Note.** Section 26.9 General Multinomial Probit. Source passage: Ch_26/Ch_26.md, lines 441-462; manuscript p. 842-843.

**Note (references).** (1) Bunch, David S. (1991): “Estimability in the multinomial probit model,” *Transportation Research Part B: Methodological*, 25, 1-12. · [DOI 10.1016/0191-2615(91)90009-8](https://doi.org/10.1016/0191-2615%2891%2990009-8) (2) Dansie, B. R. (1985): “Parameter estimability in the multinomial probit model,” *Transportation Research Part B: Methodological*, 19, 526-528. · [DOI 10.1016/0191-2615(85)90047-5](https://doi.org/10.1016/0191-2615%2885%2990047-5) (3) Keane, Michael P. (1992): “A note on identification in the multinomial probit model,” *Journal of Business and Economic Statistics*, 10, 193-200. · [DOI 10.1080/07350015.1992.10509898](https://doi.org/10.1080/07350015.1992.10509898)
