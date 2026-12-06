[Econometrics: records](../README.md) / [`ch21`](README.md)

### Definition (21.7 partially linear RDD model with covariates)

**Depends on:** Definition (21.2 sharp regression discontinuity design)

**Statement.**
Denote the variables as $(Y, X, Z)$ where $Z$ is a vector of covariates. Again consider the potential outcomes framework where $Y _ {0}$ and $Y _ {1}$ are the outcome with and without treatment. Assume that the CEFs take the partially linear form

$$
    \begin{aligned}
    & 𝔼\left[Y _ {0} \mid X=x, Z=z\right]=m _ {0}(x)+\beta^{\prime} z \cr
    & 𝔼\left[Y _ {1} \mid X=x, Z=z\right]=m _ {1}(x)+\beta^{\prime} z .
    \end{aligned}
$$

For simplicity we assume that the linear coefficients are the same in the two equations. This is not essential but simplifies the estimation strategy. It follows that the CEF for $Y$ equals

$$
    m(x, z)=m _ {0}(x) \mathbb{1}\lbrace x, c\rbrace+m _ {1}(x) \mathbb{1}\lbrace x \geq c\rbrace+\beta^{\prime} z .
$$

**Note (printed slip).** The opening paragraph prints $\text{'}Y _ {0}$ and $Y _ {1}$ are the outcome with and without treatment'; as in Sections 21.2 and 21.10 and the $m(x,z)$ display below, $Y _ {0}$ is the outcome without treatment and $Y _ {1}$ is the outcome with treatment.

**Note (printed slip).** The display for $m(x,z)$ prints $\mathbb{1}\lbrace x, c\rbrace$; read $\mathbb{1}\lbrace x \lt c\rbrace$.

**Note (addendum).** Mathematical completion: Well-posedness requires $𝔼\vert Y _ {0}\vert \lt \infty$, $𝔼\vert Y _ {1}\vert \lt \infty$, and $𝔼\Vert Z\Vert \lt \infty$. Separate identification of $\beta \in ℝ^{k}$ from the nonparametric functions $(m _ {0}, m _ {1})$ requires that $Z$ contain neither a constant nor any deterministic function of $X$ (such as $D = \mathbb{1}\lbrace X \ge c\rbrace$) and that the conditional covariance residual matrix $\boldsymbol{\Phi} := 𝔼[(Z - 𝔼[Z \mid X])(Z - 𝔼[Z \mid X])^{\prime}]$ be symmetric positive definite (Robinson (1988, Eq. 3.5); Li and Racine (2007, Section 7.1.1)). Furthermore, given these partially linear CEFs with $m _ {0}, m _ {1}$ continuous at $c$, $\theta(x) = 𝔼[𝔼[Y _ {1} - Y _ {0} \mid X, Z] \mid X = x] = m _ {1}(x) - m _ {0}(x)$ whatever $Z$ is, so the covariate-adjusted jump $m(c+, z) - m(c-, z) = m _ {1}(c) - m _ {0}(c)$ equals the unconditional cut-off ATE $\bar{\theta} = 𝔼[Y _ {1} - Y _ {0} \mid X = c]$ of `Definition (21.3 cut-off conditional ATE and potential outcome CEFs)`; these CEFs are plausible when $Z$ is a predetermined (pre-treatment) covariate unaffected by treatment $D$ with $g(x) := 𝔼[Z \mid X = x]$ continuous at $x = c$: if instead $Z = (1 - D)Z _ {0} + D Z _ {1}$ is a post-treatment variable shifted by $D$ at $c$ ($𝔼[Z _ {1} - Z _ {0} \mid X = c] \ne 0$), these CEFs with $m _ {0}, m _ {1}$ continuous at $c$ typically fail, and conditioning on $Z$ removes the mediated effect $\beta^{\prime}𝔼[Z _ {1} - Z _ {0} \mid X = c]$ and biases the causal estimand (Calonico, Cattaneo, Farrell, and Titiunik (2019, Section 2); Frölich (2007, Footnote 4)).

**Note.** Section 21.7 RDD with Covariates. Source passage: Ch_21/Ch_21.md, lines 203-216; manuscript p. 753.

**Note (references).** (1) Calonico, Sebastian, Matias D. Cattaneo, Max H. Farrell, and Rocío Titiunik (2019): “Regression discontinuity designs using covariates,” *Review of Economics and Statistics*, 101, 442-451. · [DOI 10.1162/rest_a_00760](https://doi.org/10.1162/rest_a_00760) (2) Frölich, M. (2007), "Nonparametric IV estimation of local average treatment effects with covariates", Journal of Econometrics 139(1), 35-75. · [DOI 10.1016/j.jeconom.2006.06.004](https://doi.org/10.1016/j.jeconom.2006.06.004) (3) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics) (4) Robinson, Peter R. (1988) “Root-n-consistent semiparametric regression,” *Econometrica*, 56, 931-954. · [DOI 10.2307/1912705](https://doi.org/10.2307/1912705)
