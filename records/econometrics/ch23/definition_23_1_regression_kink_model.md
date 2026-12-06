[Econometrics: records](../README.md) / [`ch23`](README.md)

### Definition (23.1 regression kink model)

**Depends on:** Definition (23.1 nonlinear regression model)

**Statement.**
Our third example is the **regression kink model**. This is essentially a piecewise continuous linear spline where the knot is treated as a free parameter. The model used in our application is the nonlinear AR(1) model

$$
    Y _ {t}=\beta _ {1}\left(X _ {t-1}-c\right) _ {-}+\beta _ {2}\left(X _ {t-1}-c\right) _ {+}+\beta _ {3} Y _ {t-1}+\beta _ {4}+e _ {t} \qquad (23.4)
$$

where $(a) _ {-}$ and $(a) _ {+}$ are the negative-part and positive-part functions, $c$ is the kink point, and the slopes are $\beta _ {1}$ and $\beta _ {2}$ on the two sides of the kink. The parameters are $\theta=\left(\beta _ {1}, \beta _ {2}, \beta _ {3}, \beta _ {4}, c\right)$. The regression function is linear in $\left(\beta _ {1}, \beta _ {2}, \beta _ {3}, \beta _ {4}\right)$ and nonlinear in $c$.

**Note (addendum).** Mathematical completion: For $\beta _ {1}$ and $\beta _ {2}$ in (23.4) to represent the slopes on $\lbrace X _ {t-1} \lt c\rbrace$ and $\lbrace X _ {t-1} \gt c\rbrace$ directly (matching Figure 23.1(b) and $\widehat{\beta} _ {1} \gt 0$ in Table 23.1), $(a) _ {-}$ denotes the signed negative-part function $(a) _ {-} := \min(a, 0) = a\mathbb{1}\lbrace a \lt 0\rbrace \le 0$ (distinct from `Mathlib`'s nonnegative convention $a^{-} = \max(-a, 0) \ge 0$, which would negate $\beta _ {1}$) alongside $(a) _ {+} := \max(a, 0) = a\mathbb{1}\lbrace a \gt 0\rbrace \ge 0$, so $(a) _ {-} + (a) _ {+} = a$ and $(0) _ {-} = (0) _ {+} = 0$. Three properties are essential for formalization: (1) $c \mapsto m(X _ {t-1}, Y _ {t-1}, \theta)$ is globally Lipschitz continuous ($\vert(x - c _ {1}) _ {\pm} - (x - c _ {2}) _ {\pm}\vert \le \vert c _ {1} - c _ {2}\vert$) and continuous at $X _ {t-1} = c$ with value $\beta _ {3}Y _ {t-1} + \beta _ {4}$, but has a kink at $c = X _ {t-1}$ with $\frac{\partial}{\partial c}m = -\beta _ {1}\mathbb{1}\lbrace X _ {t-1} \lt c\rbrace - \beta _ {2}\mathbb{1}\lbrace X _ {t-1} \gt c\rbrace$ for $c \ne X _ {t-1}$, violating samplewise differentiability in `Assumption 23.2` Part 3 when $\beta _ {1} \ne \beta _ {2}$ (asymptotic normality instead uses smoothed population Hessian $𝑸$ when $X _ {t-1}$ has a positive continuous density at $c _ {0}$, as in `Theorem 22.6` and Hansen (2017, Theorem 1)); (2) if $\beta _ {1} = \beta _ {2} = \beta$, $\beta _ {1}(X _ {t-1} - c) _ {-} + \beta _ {2}(X _ {t-1} - c) _ {+} = \beta X _ {t-1} - \beta c$ collapses into the intercept and $c$ is completely unidentified; and (3) because $Y _ {t-1}$ is a lagged dependent variable, observations are weakly dependent time series requiring $\vert\beta _ {3}\vert \lt 1$ and $𝔼[e _ {t} \mid ℱ _ {t-1}] = 0$ rather than i.i.d. sampling.

**Note.** Section 23.1 Introduction. Source passage: Ch_23/Ch_23.md, lines 63-69; manuscript p. 773.

**Note (references).** (1) Hansen, Bruce E. (2017): “Regression kink with an unknown threshold,” *Journal of Business and Economic Statistics*, 35, 228-240. · [DOI 10.1080/07350015.2015.1073595](https://doi.org/10.1080/07350015.2015.1073595)
