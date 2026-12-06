[Econometrics: records](../README.md) / [`examples_ch02`](README.md)

### Example (2.17 gender and marital status)

**Depends on:** Definition (2.17 dummy variable), Example (2.17 recoding a gender indicator), Definition (2.15 linear CEF model)

**Statement.**
Now suppose we have two dummy variables $X _ {1}$ and $X _ {2}$. For example, $X _ {2}=1$ if the person is married, else $X _ {2}=0$. The conditional expectation given $X _ {1}$ and $X _ {2}$ takes at most four possible values:

$$
    𝔼\left[Y \mid X _ {1}, X _ {2}\right]=\left\lbrace\begin{array}{lll}
    \mu _ {00} & \text { if } & X _ {1}=0 \text { and } X _ {2}=0 \quad \text { (unmarried men) } \cr
    \mu _ {01} & \text { if } & X _ {1}=0 \text { and } X _ {2}=1 \quad \text { (married men) } \cr
    \mu _ {10} & \text { if } & X _ {1}=1 \text { and } X _ {2}=0 \quad \text { (unmarried women) } \cr
    \mu _ {11} & \text { if } & X _ {1}=1 \text { and } X _ {2}=1 \quad \text { (married women). }
    \end{array}\right.
$$

In this case we can write the conditional mean as a linear function of $X, X _ {2}$ and their product $X _ {1} X _ {2}$ :

$$
    𝔼\left[Y \mid X _ {1}, X _ {2}\right]=\beta _ {1} X _ {1}+\beta _ {2} X _ {2}+\beta _ {3} X _ {1} X _ {2}+\beta _ {4}
$$

where $\beta _ {1}=\mu _ {10}-\mu _ {00}, \beta _ {2}=\mu _ {01}-\mu _ {00}, \beta _ {3}=\mu _ {11}-\mu _ {10}-\mu _ {01}+\mu _ {00}$, and $\beta _ {4}=\mu _ {00}$.

We can view the coefficient $\beta _ {1}$ as the effect of gender on expected log wages for unmarried wage earners, the coefficient $\beta _ {2}$ as the effect of marriage on expected log wages for men wage earners, and the coefficient $\beta _ {3}$ as the difference between the effects of marriage on expected log wages among women and among men. Alternatively, it can also be interpreted as the difference between the effects of gender on expected log wages among married and non-married wage earners. Both interpretations are equally valid. We often describe $\beta _ {3}$ as measuring the **interaction** between the two dummy variables, or the **interaction effect**, and describe $\beta _ {3}=0$ as the case when the interaction effect is zero.

In this setting we can see that the CEF is linear in the three variables $\left(X _ {1}, X _ {2}, X _ {1} X _ {2}\right)$. To put the model in the framework of Section 2.15 we define the regressor $X _ {3}=X _ {1} X _ {2}$ and the regressor vector as

$$
    X=\left(\begin{array}{c}
    X _ {1} \cr
    X _ {2} \cr
    X _ {3} \cr
    1
    \end{array}\right) .
$$

So while we started with two dummy variables, the number of regressors (including the intercept) is four.

**Note (printed slip).** The sentence after the four-case display prints “a linear function of X, X₂ and their product X₁X₂”. Read X₁, X₂ and their product X₁X₂.

**Note (addendum).** Mathematical completion: Evaluating $\beta _ {4} + \beta _ {1}x _ {1} + \beta _ {2}x _ {2} + \beta _ {3}x _ {1}x _ {2}$ at the four points $(0, 0), (1, 0), (0, 1), (1, 1)$ gives $(\mu _ {00}, \mu _ {10}, \mu _ {01}, \mu _ {11})^{\prime} = 𝑳(\beta _ {4}, \beta _ {1}, \beta _ {2}, \beta _ {3})^{\prime}$ with unit lower-triangular matrix $𝑳$ ($\det 𝑳 = 1$), whose exact inverse yields $\beta _ {4} = \mu _ {00}$, $\beta _ {1} = \mu _ {10} - \mu _ {00}$, $\beta _ {2} = \mu _ {01} - \mu _ {00}$, and the difference-in-differences interaction $\beta _ {3} = (\mu _ {11} - \mu _ {01}) - (\mu _ {10} - \mu _ {00}) = (\mu _ {11} - \mu _ {10}) - (\mu _ {01} - \mu _ {00})$; moreover, $𝔼[XX^{\prime}] \gt 0$ holds (uniquely identifying $\beta _ {1}, \ldots, \beta _ {4}$ under $𝔼\vert Y\vert \lt \infty$) if and only if all four cells have strictly positive probability $ℙ[X _ {1} = j, X _ {2} = \ell] \gt 0$ for $(j, \ell) \in \lbrace0, 1\rbrace^{2}$.

**Note.** Section 2.17 Linear CEF with Dummy Variables. Source passage: Ch_02/Ch_02.md, lines 832-864; manuscript p. 32.
