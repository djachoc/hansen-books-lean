[Econometrics: records](../README.md) / [`ch24`](README.md)

### Definition (24.4 linear quantile regression model)

**Depends on:** Definition (24.4 quantile regression model)

**Statement.**
An important feature of the quantile regression model is that the error $e$ is not centered at zero. Instead it is centered so that its $\tau^{th}$ quantile is zero. This is a normalization but it points out that the meaning of the intercept changes when we move from mean regression to quantile regression and as we move between quantiles. The **linear quantile regression model** is

$$
    \begin{aligned}
    Y & =X^{\prime} \beta _ {\tau}+e  \qquad (24.9)\cr
    ℚ _ {\tau}[e \mid X] & =0 .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: For fixed $\tau \in (0, 1)$, point identification of $\beta _ {\tau} \in ℝ^{k}$ from $ℚ _ {\tau}[Y \mid X] = X^{\prime}\beta _ {\tau}$ ($P _ {X}$-a.s.) requires $P _ {X}$-a.s. uniqueness of the conditional $\tau$-quantile (e.g. $F(\cdot \mid X)$ strictly increasing across $\tau$) and regressor non-collinearity $ℙ[X^{\prime}d = 0] \lt 1$ for all $d \in ℝ^{k} \setminus \lbrace0\rbrace$. Moreover, if (24.9) is posited simultaneously for $\tau _ {1} \lt \tau _ {2}$, quantile monotonicity imposes $X^{\prime}(\beta _ {\tau _ {2}} - \beta _ {\tau _ {1}}) \ge 0$ for $P _ {X}$-a.e. $X$ (so if $X = (1, \widetilde{X}^{\prime})^{\prime}$ and $\mathop{\mathrm{supp}}\nolimits(\widetilde{X}) = ℝ^{k-1}$, all slope subvectors must be constant across $\tau$, restricting slope heterogeneity to models with bounded or cone-supported $\widetilde{X}$).

**Note.** Section 24.4 Quantile Regression. Source passage: Ch_24/Ch_24.md, lines 185-192; manuscript p. 794.
