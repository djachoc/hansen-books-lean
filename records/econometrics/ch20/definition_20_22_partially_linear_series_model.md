[Econometrics: records](../README.md) / [`ch20`](README.md)

### Definition (20.22 partially linear series model)

**Depends on:** Definition (20.1 linear series regression model and projection approximation)

**Statement.**
A common use of a series regression is to allow $m(x)$ to be nonparametric with respect to one variable yet linear in the other variables. This allows flexibility in a particular variable of interest. A partially linear model with vector-valued regressor $X _ {1}$ and real-valued continuous $X _ {2}$ takes the form

$$
    m\left(x _ {1}, x _ {2}\right)=x _ {1}^{\prime} \beta _ {1}+m _ {2}\left(x _ {2}\right) .
$$

This model is common when $X _ {1}$ are discrete (e.g. binary) and $X _ {2}$ is continuously distributed.

Series methods are convenient for partially linear models as we can replace the unknown function $m _ {2}\left(x _ {2}\right)$ with a series expansion to obtain

$$
    m(X) \simeq m _ {K}(X)=X _ {1}^{\prime} \beta _ {1}+X _ {2 K}\left(X _ {2}\right)^{\prime} \beta _ {2 K}=X _ {K}^{\prime} \beta _ {K}
$$

where $X _ {2 K}=X _ {2 K}\left(x _ {2}\right)$ are basis transformations of $x _ {2}$ (typically polynomials or splines). After transformation the regressors are $X _ {K}=\left(X _ {1}^{\prime}, X _ {2 K}^{\prime}\right)$ with coefficients $\beta _ {K}=\left(\beta _ {1}^{\prime}, \beta _ {2 K}^{\prime}\right)^{\prime}$.

**Note (printed slip).** The regressor vector definition prints $X _ K = (X _ 1^{\prime}, X _ {2 K}^{\prime})$ without an outer transpose; read $X _ K = (X _ 1^{\prime}, X _ {2 K}^{\prime})^{\prime}$ so that $X _ K$ is a column vector conformable with $\beta _ K = (\beta _ 1^{\prime}, \beta _ {2 K}^{\prime})^{\prime}$.

**Note (addendum).** Mathematical completion: Semiparametric identification of $(\beta _ {1}, m)$ in $Y = X _ {1}^{\prime}\beta _ {1} + m(X _ {2}) + e$, $𝔼[e \mid X _ {1}, X _ {2}] = 0$ (assuming $𝔼[Y^{2}] + 𝔼\Vert X _ {1}\Vert _ {2}^{2} \lt \infty$) requires the conditional-variance rank condition $\boldsymbol{\Sigma} _ {\widetilde{X} _ {1}} := 𝔼[(X _ {1} - g _ {0}(X _ {2}))(X _ {1} - g _ {0}(X _ {2}))^{\prime}] \gt 0$ where $g _ {0}(X _ {2}) := 𝔼[X _ {1} \mid X _ {2}]$: indeed, taking conditional expectations given $X _ {2}$ yields $𝔼[Y \mid X _ {2}] = g _ {0}(X _ {2})^{\prime}\beta _ {1} + m(X _ {2})$, so subtracting gives $Y - 𝔼[Y \mid X _ {2}] = (X _ {1} - g _ {0}(X _ {2}))^{\prime}\beta _ {1} + e$, identifying $\beta _ {1} = \boldsymbol{\Sigma} _ {\widetilde{X} _ {1}}^{-1}𝔼[(X _ {1} - g _ {0}(X _ {2}))(Y - 𝔼[Y \mid X _ {2}])]$ uniquely and then $m(X _ {2}) = 𝔼[Y \mid X _ {2}] - g _ {0}(X _ {2})^{\prime}\beta _ {1}$ $P _ {X _ {2}}$-a.s. (if $X _ {1}$ contains an intercept or a deterministic component of $X _ {2}$, $\boldsymbol{\Sigma} _ {\widetilde{X} _ {1}}$ is singular and $X _ {1}$ must exclude any constant). By the Frisch-Waugh-Lovell theorem (`Theorem 3.4`), the series OLS subvector $\widehat{\beta} _ {1}$ equals $(𝑿 _ {1}^{\prime}𝑴 _ {2K}𝑿 _ {1})^{-1}𝑿 _ {1}^{\prime}𝑴 _ {2K}𝒀$ ($𝑴 _ {2K} := 𝑰 _ {n} - 𝑿 _ {2K}(𝑿 _ {2K}^{\prime}𝑿 _ {2K})^{-1}𝑿 _ {2K}^{\prime}$). Under `Assumption 20.1`–`Assumption 20.2` for $X _ {2K}$, if $m$ and the coordinates of $g _ {0}$ have series uniform approximation errors $\delta _ {K}^{\ast}(m)$ and $\delta _ {K}^{\ast}(g _ {0})$ satisfying the product-bias rate $\sqrt{n}\thinspace\delta _ {K}^{\ast}(m)\thinspace\delta _ {K}^{\ast}(g _ {0}) \to 0$ along with $K/\sqrt{n} \to 0$ (so for equal smoothness $K^{-\alpha}$, $nK^{-4\alpha} \to 0$, requiring only $\alpha \gt 1/2$ rather than pointwise undersmoothing $nK^{-2\alpha} \to 0$ thanks to automatic sample Neyman orthogonality of $𝑴 _ {2K}$!), Donald and Newey (1994, Proposition 1) and Li and Racine (2007, Theorem 15.3) (cf. Robinson (1988)) establish $\sqrt{n}(\widehat{\beta} _ {1} - \beta _ {1}) \xrightarrow{d} \mathrm{N}(𝟎, \boldsymbol{\Sigma} _ {\widetilde{X} _ {1}}^{-1}𝔼[\widetilde{X} _ {1}\widetilde{X} _ {1}^{\prime}\sigma^{2}(X _ {1}, X _ {2})]\boldsymbol{\Sigma} _ {\widetilde{X} _ {1}}^{-1})$ ($\widetilde{X} _ {1} := X _ {1} - g _ {0}(X _ {2}){}$), attaining the semiparametric efficiency bound under homoskedasticity, with standard partitioned OLS HC/CR covariance matrices consistent for $\mathop{\mathrm{avar}}\nolimits(\widehat{\beta} _ {1})$.

**Note.** Defines the partially linear CEF $m(x _ 1, x _ 2) = x _ 1^{\prime} \beta _ 1 + m _ 2(x _ 2)$ and its series approximation $m _ K(X) = X _ 1^{\prime} \beta _ 1 + X _ {2 K}(X _ 2)^{\prime} \beta _ {2 K}$. Section 20.22 Partially Linear Model. Source passage: Ch_20/Ch_20.md, lines 768-782; manuscript p. 729.

**Note (references).** (1) Donald, Stephen G. and Whitney K. Newey (1994): “Series estimation of semilinear models,” *Journal of Multivariate Analysis*, 50, 30-40. · [DOI 10.1006/jmva.1994.1032](https://doi.org/10.1006/jmva.1994.1032) (2) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics) (3) Robinson, Peter R. (1988) “Root-n-consistent semiparametric regression,” *Econometrica*, 56, 931-954. · [DOI 10.2307/1912705](https://doi.org/10.2307/1912705)
