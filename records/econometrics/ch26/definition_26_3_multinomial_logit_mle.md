[Econometrics: records](../README.md) / [`ch26`](README.md)

### Definition (26.3 multinomial logit MLE)

**Depends on:** Definition (26.2 multinomial response and response probability), Definition (26.3 simple multinomial logit)

**Statement.**
The likelihood function given a random sample $\left\lbrace Y _ {i}, X _ {i}\right\rbrace$ is straightforward to construct. Write the response probabilities $P _ {j}(X \mid \beta)$ as functions of the parameter vector $\beta=\left(\beta _ {1}, \ldots, \beta _ {J}\right)$. The probability mass function for $Y$ is

$$
    \pi(Y \mid X, \beta)=\prod _ {j=1}^{J} P _ {j}(X \mid \beta)^{\mathbb{1}\lbrace Y=j\rbrace} .
$$

The log-likelihood function is

$$
    \ell _ {n}(\beta)=\sum _ {i=1}^{n} \sum _ {j=1}^{J} \mathbb{1}\left\lbrace Y _ {i}=j\right\rbrace \log P _ {j}\left(X _ {i} \mid \beta\right) .
$$

The maximum likelihood estimator (MLE) is:

$$
    \widehat{\beta}=\underset{\beta}{\mathop{\mathrm{argmax}}\nolimits} \ell _ {n}(\beta) .
$$

There is no algebraic solution so $\widehat{\beta}$ needs to be found numerically. The log-likelihood function is globally concave so maximization is numerically straightforward.

**Note (addendum).** Mathematical completion (omitted proof of global concavity and normalization/existence conditions): Writing $Y _ {ij} := \mathbb{1}\lbrace Y _ {i} = j\rbrace$ and $P _ {ij}(\beta) := P _ {j}(X _ {i} \mid \beta)$, $\ell _ {n}(\beta) = \sum _ {i=1}^{n}\bigl[\sum _ {j=1}^{J} Y _ {ij}X _ {i}'\beta _ {j} - \log\bigl(\sum _ {\ell=1}^{J}\exp(X _ {i}'\beta _ {\ell})\bigr)\bigr]$ has block gradient $\frac{\partial\ell _ {n}(\beta)}{\partial\beta _ {j}} = \sum _ {i=1}^{n}(Y _ {ij} - P _ {ij}(\beta))X _ {i}$ and $Jk \times Jk$ Hessian $\frac{\partial^{2}\ell _ {n}(\beta)}{\partial\beta\partial\beta'} = -\sum _ {i=1}^{n}\bigl(\mathop{\mathrm{diag}}\nolimits(P _ {i}(\beta)) - P _ {i}(\beta)P _ {i}(\beta)'\bigr) \otimes (X _ {i}X _ {i}')$, where $P _ {i}(\beta) = (P _ {i1}(\beta), \dots, P _ {iJ}(\beta))'$. For any $v = (v _ {1}', \dots, v _ {J}')' \in ℝ^{Jk}$, set $u _ {i j} := X _ {i}'v _ {j}$ and $\bar{u} _ {i} := \sum _ {j=1}^{J} P _ {ij}(\beta)u _ {ij}$; by the Cauchy–Schwarz inequality on the probability weights $P _ {ij}(\beta) \gt 0$ ($\sum _ {j=1}^{J} P _ {ij}(\beta) = 1$), $\bar{u} _ {i}^{2} = \bigl(\sum _ {j=1}^{J}\sqrt{P _ {ij}(\beta)}\thinspace\sqrt{P _ {ij}(\beta)}u _ {ij}\bigr)^{2} \le \bigl(\sum _ {j=1}^{J} P _ {ij}(\beta)\bigr)\bigl(\sum _ {j=1}^{J} P _ {ij}(\beta)u _ {ij}^{2}\bigr) = \sum _ {j=1}^{J} P _ {ij}(\beta)u _ {ij}^{2}$, so $v'\bigl(\frac{\partial^{2}\ell _ {n}(\beta)}{\partial\beta\partial\beta'}\bigr)v = -\sum _ {i=1}^{n}\sum _ {j=1}^{J} P _ {ij}(\beta)(u _ {ij} - \bar{u} _ {i})^{2} \le 0$, proving global concavity. However, on unnormalized $\beta \in ℝ^{Jk}$, $\ell _ {n}(\beta)$ is *never* strictly concave because $v = 𝟏 _ {J} \otimes c$ ($c \in ℝ^{k} \setminus \lbrace0\rbrace$) yields $u _ {ij} = X _ {i}'c = \bar{u} _ {i}$ and $\nabla^{2}\ell _ {n}(\beta)v = 0$. Imposing the base normalization $\beta _ {J} = 0$ restricts to $\beta _ {-J} = (\beta _ {1}', \dots, \beta _ {J-1}')' \in ℝ^{(J-1)k}$, where $u _ {i J} = 0$ and the $(J-1)\times(J-1)$ multinomial covariance block $\Lambda _ {-J}(P _ {i}) := \mathop{\mathrm{diag}}\nolimits(P _ {i,-J}) - P _ {i,-J}P _ {i,-J}'$ satisfies $w'\Lambda _ {-J}(P _ {i})w = \sum _ {j=1}^{J-1} P _ {ij}(w _ {j} - \bar{w})^{2} + P _ {iJ}\bar{w}^{2} \gt 0$ for all $w \in ℝ^{J-1} \setminus \lbrace0\rbrace$ (since every $P _ {ij} \gt 0$); hence $\nabla _ {\beta _ {-J}}^{2}\ell _ {n}(\beta _ {-J}) \lt 0$ is strictly negative definite everywhere if and only if $\sum _ {i=1}^{n} X _ {i}X _ {i}' \gt 0$. Strict concavity guarantees uniqueness of any finite MLE, while finite-sample existence additionally requires absence of complete or quasi-complete separation across categories (Albert and Anderson (1984)); asymptotically, under i.i.d. sampling with $𝔼\Vert X\Vert^{2} \lt \infty$ and $𝔼[XX'] \gt 0$, global concavity yields existence w.p.a. 1, consistency, and $\sqrt{n}$-asymptotic normality without parameter-space compactness (Newey and McFadden (1994, Theorem 2.7 for consistency and Theorem 3.3 for asymptotic normality, whose Hessian envelope $𝔼\sup _ {\theta \in 𝒩}\Vert\nabla _ {\theta\theta}\ell\Vert \le 𝔼\Vert X\Vert^{2} \lt \infty$ is met)).

**Note.** Section 26.3 Multinomial Logit. Source passage: Ch_26/Ch_26.md, lines 89-107; manuscript p. 832.

**Note (references).** (1) Albert, A. and J. A. Anderson (1984): “On the existence of maximum likelihood estimates in logistic regression models,” *Biometrika*, 71, 1-10. · [DOI 10.1093/biomet/71.1.1](https://doi.org/10.1093/biomet/71.1.1) (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)
