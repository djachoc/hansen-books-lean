[Econometrics: records](../README.md) / [`ch12`](README.md)

### Definition (12.11 Wald estimator)

**Depends on:** Definition (12.9 instrumental variables and indirect least squares estimators)

**Statement.**
The natural moment estimator replaces the expectations by the averages within the "grouped data" where $Z _ {i}=1$ and $Z _ {i}=0$, respectively. That is, define the group means

$$
    \begin{array}{ll}
    \bar{Y} _ {1}=\frac{\sum _ {i=1}^{n} Z _ {i} Y _ {i}}{\sum _ {i=1}^{n} Z _ {i}}, & \bar{Y} _ {0}=\frac{\sum _ {i=1}^{n}\left(1-Z _ {i}\right) Y _ {i}}{\sum _ {i=1}^{n}\left(1-Z _ {i}\right)} \cr
    \bar{X} _ {1}=\frac{\sum _ {i=1}^{n} Z _ {i} X _ {i}}{\sum _ {i=1}^{n} Z _ {i}}, & \bar{X} _ {0}=\frac{\sum _ {i=1}^{n}\left(1-Z _ {i}\right) X _ {i}}{\sum _ {i=1}^{n}\left(1-Z _ {i}\right)}
    \end{array}
$$

and the moment estimator

$$
    \widehat{\beta}=\frac{\bar{Y} _ {1}-\bar{Y} _ {0}}{\bar{X} _ {1}-\bar{X} _ {0}} . \qquad (12.28)
$$

This is the "Wald estimator" of Wald (1940).

These expressions are rather insightful. (12.27) shows that the structural slope coefficient is the expected change in $Y$ due to changing the instrument divided by the expected change in $X$ due to changing the instrument. Informally, it is the change in $Y$ (due to $Z$ ) over the change in $X$ (due to $Z$ ). Equation (12.28) shows that the slope coefficient can be estimated by the ratio of differences in means.

**Referenced equations:**

$$
    \beta=\frac{𝔼[Y \mid Z=1]-𝔼[Y \mid Z=0]}{𝔼[X \mid Z=1]-𝔼[X \mid Z=0]} . \qquad (12.27)
$$

**Note (addendum).** Mathematical completion: In finite samples of size $n \ge 2$ with $Z _ {i} \in \lbrace0, 1\rbrace$, let $n _ {1} := \sum _ {i=1}^{n}Z _ {i}$ and $n _ {0} := \sum _ {i=1}^{n}(1 - Z _ {i}) = n - n _ {1}$. The group-mean Wald estimator $\widehat{\beta} = (\bar{Y} _ {1} - \bar{Y} _ {0})/(\bar{X} _ {1} - \bar{X} _ {0})$ in (12.28) is well-defined and finite if and only if $1 \le n _ {1} \le n - 1$ (so both subgroups are nonempty) and $\bar{X} _ {1} \neq \bar{X} _ {0}$. On this event, $\widehat{\beta}$ is *identically equal* to the just-identified IV estimator $\widehat{\beta} _ {\mathrm{iv}}$ from `Result (12.10 demeaned representation of the IV estimator)` using instrument $(1, Z _ {i})^{\prime}$: since $\bar{Y} = n^{-1}(n _ {1}\bar{Y} _ {1} + n _ {0}\bar{Y} _ {0})$ and $\sum _ {i=1}^{n}Z _ {i}Y _ {i} = n _ {1}\bar{Y} _ {1}$, we have $\sum _ {i=1}^{n}Z _ {i}(Y _ {i} - \bar{Y}) = n _ {1}\bar{Y} _ {1} - n _ {1}\frac{n _ {1}\bar{Y} _ {1} + n _ {0}\bar{Y} _ {0}}{n} = \frac{n _ {1}n _ {0}}{n}(\bar{Y} _ {1} - \bar{Y} _ {0})$ and likewise $\sum _ {i=1}^{n}Z _ {i}(X _ {i} - \bar{X}) = \frac{n _ {1}n _ {0}}{n}(\bar{X} _ {1} - \bar{X} _ {0}) \neq 0$, so the factor $\frac{n _ {1}n _ {0}}{n} \gt 0$ cancels cleanly in $\widehat{\beta} _ {\mathrm{iv}} = \frac{\sum _ {i=1}^{n}Z _ {i}(Y _ {i} - \bar{Y})}{\sum _ {i=1}^{n}Z _ {i}(X _ {i} - \bar{X})} = \frac{\bar{Y} _ {1} - \bar{Y} _ {0}}{\bar{X} _ {1} - \bar{X} _ {0}}$ (Wald (1940, Section 4)).

**Note.** Defines Wald's (1940) grouped-means estimator $\widehat{\beta} = (\bar{Y} _ 1 - \bar{Y} _ 0)/(\bar{X} _ 1 - \bar{X} _ 0)$ in (12.28). The subsequent passage verifies from the demeaned formula (12.26) and $Z _ i^2 = Z _ i$ that the Wald estimator is algebraically identical to $\widehat{\beta} _ {\mathrm{iv}}$. Section 12.11 Wald Estimator. Source passage: Ch_12/Ch_12.md, lines 588-605; manuscript p. 344.

**Note (references).** (1) Wald, Abraham (1940): “The fitting of straight lines if both variables are subject to error,” *The Annals of Mathematical Statistics*, 11, 284-300. · [DOI 10.1214/aoms/1177731868](https://doi.org/10.1214/aoms/1177731868)
