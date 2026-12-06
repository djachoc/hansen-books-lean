[Econometrics: records](../README.md) / [`ch02`](README.md)

### Definition (2.18 projection error)

**Depends on:** Definition 2.5, Definition (2.8 CEF error)

**Statement.**
The **projection error** is

$$
    e=Y-X^{\prime} \beta . \qquad (2.23)
$$

This equals the error (2.9) from the regression equation when (and only when) the conditional expectation is linear in $X$, otherwise they are distinct.

Rewriting, we obtain a decomposition of $Y$ into linear predictor and error

$$
    Y=X^{\prime} \beta+e . \qquad (2.24)
$$

In general, we call equation (2.24) or $X^{\prime} \beta$ the best linear predictor of $Y$ given $X$, or the linear projection of $Y$ on $X$. Equation (2.24) is also often called the **regression** of $Y$ on $X$ but this can sometimes be confusing as economists use the term "regression" in many contexts. (Recall that we said in Section 2.15 that the linear CEF model is also called the linear regression model.)

**Referenced equations:**

$$
    Y=m(X)+e . \qquad (2.9)
$$

**Note (addendum).** Mathematical completion: Under `Assumption 2.1`, the equivalence asserted in the text holds up to $ℙ$-null sets: $e _ {\mathrm{proj}} := Y - X^{\prime}\beta$ equals the CEF error $e _ {\mathrm{CEF}} := Y - m(X)$ $ℙ$-almost surely if and only if $m(X) = X^{\prime}b _ {0}$ $ℙ$-almost surely for some $b _ {0} \in ℝ^{k}$ (indeed, if $e _ {\mathrm{proj}} = e _ {\mathrm{CEF}}$ $ℙ$-a.s. then $m(X) = X^{\prime}\beta$ $ℙ$-a.s.; conversely, if $m(X) = X^{\prime}b _ {0}$ $ℙ$-a.s. then `Result (2.25 equivalence of linear approximation and prediction)` gives $0 \le 𝔼[(m(X) - X^{\prime}\beta)^{2}] \le 𝔼[(m(X) - X^{\prime}b _ {0})^{2}] = 0$, forcing $X^{\prime}\beta = m(X)$ and $e _ {\mathrm{proj}} = e _ {\mathrm{CEF}}$ $ℙ$-a.s.).

**Note.** Section 2.18 Best Linear Predictor. Source passage: Ch_02/Ch_02.md, lines 1031-1045; manuscript p. 35.
