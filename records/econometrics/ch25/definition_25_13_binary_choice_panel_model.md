[Econometrics: records](../README.md) / [`ch25`](README.md)

### Definition (25.13 binary choice panel model)

**Depends on:** Definition (25.3 probit model), Definition (25.3 logit model), Definition (25.4 latent variable binary choice model)

**Statement.**
A binary choice panel model is typically written as

$$
    \begin{aligned}
    & Y _ {i t}^{\ast}=X _ {i t}^{\prime} \beta+u _ {i}+e _ {i t} \cr
    & Y _ {i t}=\mathbb{1}\left\lbrace Y _ {i t}^{\ast}\gt0\right\rbrace .
    \end{aligned}
$$

Here, the observations are $\left(Y _ {i t}, X _ {i t}\right)$ for $i=1, \ldots, n$ and $t=1, \ldots, T$ with $Y _ {i t}$ binary. For example, $Y _ {i t}$ could denote the decision of individual $i$ to make a purchase in period $t$. The individual effect $u _ {i}$ is intended to capture the feature that some individuals $i$ make purchases more (or less) frequently than can be explained by the regressors.

As in linear models there is a distinction between treating the individual effect $u _ {i}$ as **random** (meaning that it is independent of the regressors) or **fixed** (meaning that it is correlated with the regressors).

Under the random effects assumption the model can be estimated by maximum likelihood. This is called **random effects probit** or **random effects logit** depending on the error distribution.

**Note (addendum).** Mathematical completion: Random effects maximum likelihood requires i.i.d. sampling across units $i = 1, \dots, n$, strict exogeneity and conditional serial independence of $(e _ {i1}, \dots, e _ {iT})$ given $(X _ {i1}, \dots, X _ {iT}, u _ {i})$ with $e _ {it} \mid (X _ {i}, u _ {i}) \stackrel{\mathrm{i.i.d.}}{\sim} G$ ($G = \Phi$ or $\Lambda$), and a parametric specification $F _ {u}$ for $u _ {i} \mid X _ {i}$ (classically $u _ {i} \perp X _ {i}$ with $u _ {i} \sim \mathrm{N}(0, \sigma _ {u}^{2})$, or Mundlak (1978) / Chamberlain (1980) correlated random effects $u _ {i} = \bar{X} _ {i}^{\prime}\xi + a _ {i}$ with $a _ {i} \mid X _ {i} \sim \mathrm{N}(0, \sigma _ {a}^{2}){}$), producing the marginal unit likelihood $L _ {i}(\beta, \sigma _ {u}^{2}) = \int _ {ℝ}\prod _ {t=1}^{T}G((2Y _ {it} - 1)(X _ {it}^{\prime}\beta + u))\thinspace dF _ {u}(u)$ (note that pooled probit ignoring $u _ {i} \sim \mathrm{N}(0, \sigma _ {u}^{2})$ estimates the attenuated vector $\beta/\sqrt{1 + \sigma _ {u}^{2}}$). In the fixed effects regime where $u _ {i}$ is unrestricted and potentially correlated with $X _ {i}$, joint unconditional MLE of $(\beta, u _ {1}, \dots, u _ {n})$ as $n \to \infty$ with fixed $T$ is inconsistent due to the Neyman and Scott (1948) incidental parameters problem: for $T = 2$ binary logit with $X _ {i1} = 0, X _ {i2} = 1$, unconditional joint MLE converges to $\widehat{\beta} _ {\mathrm{FE}} \xrightarrow{p} 2\beta _ {0} \ne \beta _ {0}$ (Andersen (1970)).

**Note.** Section 25.13 Binary Panel Data. Source passage: Ch_25/Ch_25.md, lines 587-600; manuscript p. 824.

**Note (references).** (1) Andersen, Erling B. (1970): “Asymptotic properties of conditional maximum-likelihood estimators,” *Journal of the Royal Statistical Society, Series B*, 32, 283-301. · [DOI 10.1111/j.2517-6161.1970.tb00842.x](https://doi.org/10.1111/j.2517-6161.1970.tb00842.x) (2) Chamberlain, Gary (1980): “Analysis of covariance with qualitative data,” *Review of Economic Studies*, 47, 225-238. · [DOI 10.2307/2297110](https://doi.org/10.2307/2297110) (3) Mundlak, Y. (1978). "On the Pooling of Time Series and Cross Section Data." Econometrica, 46(1), 69–85. · [DOI 10.2307/1913646](https://doi.org/10.2307/1913646) (4) Neyman, Jerzy and Elizabeth L. Scott (1948): “Consistent estimates based on partially consistent observations,” *Econometrica*, 16, 1-32. · [DOI 10.2307/1914288](https://doi.org/10.2307/1914288)
