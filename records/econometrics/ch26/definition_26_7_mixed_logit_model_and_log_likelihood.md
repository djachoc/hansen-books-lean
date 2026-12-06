[Econometrics: records](../README.md) / [`ch26`](README.md)

### Definition (26.7 mixed logit model and log-likelihood)

**Depends on:** Definition (26.4 conditional logit model)

**Statement.**
A generalization of the conditional logit model which allows the coefficients $\gamma$ on the alternative-varying regressors to be random across individuals is known as **mixed logit**. The model is also known as **conditional mixed logit** and **random parameters logit**.

Recall that the conditional logit model is $U _ {j}^{\ast}=W^{\prime} \beta _ {j}+X _ {j}^{\prime} \gamma+\varepsilon _ {j}$ with $\varepsilon _ {j}$ i.i.d. extreme value. Now replace $\gamma$ with an individual-specific random variable $\eta$ with distribution $F(\eta \mid \alpha)$ and parameters $\alpha$. This model is

$$
    \begin{aligned}
    U _ {j}^{\ast} & =W^{\prime} \beta _ {j}+X _ {j}^{\prime} \eta+\varepsilon _ {j} \cr
    \eta & \sim F(\eta \mid \alpha) .
    \end{aligned}
$$

Conditional on $\eta$ the response probabilities follow from (26.8)

$$
    P _ {j}(w, x \mid \eta)=\frac{\exp \left(w^{\prime} \beta _ {j}+x _ {j}^{\prime} \eta\right)}{\sum _ {\ell=1}^{J} \exp \left(w^{\prime} \beta _ {\ell}+x _ {\ell}^{\prime} \eta\right)} .
$$

The unconditional response probabilities are found by integration.

$$
    P _ {j}(w, x)=\int P _ {j}(w, x \mid \eta) d F(\eta \mid \alpha) . \qquad (26.14)
$$

The log-likelihood function is

$$
    \ell _ {n}(\theta)=\sum _ {i=1}^{n} \sum _ {j=1}^{J} \mathbb{1}\left\lbrace Y _ {i}=j\right\rbrace \log P _ {j}\left(W _ {i}, X _ {i} \mid \theta\right) \qquad (26.15)
$$

where $\theta$ is the list of all parameters including $\eta$.

**Referenced equations:**

$$
    P _ {j}(w, x)=\frac{\exp \left(w^{\prime} \beta _ {j}+x _ {j}^{\prime} \gamma\right)}{\sum _ {\ell=1}^{J} \exp \left(w^{\prime} \beta _ {\ell}+x _ {\ell}^{\prime} \gamma\right)} . \qquad (26.8)
$$

**Note (printed slip).** After (26.15), the text prints 'where theta is the list of all parameters including eta'; since eta is the random coefficient vector integrated out in (26.14) under F(eta &#124; alpha), read 'including alpha' (the parameters of the distribution of eta, together with beta_1, ..., beta_J).

**Note (addendum).** Mathematical completion: Assume $(\varepsilon _ {1}, \dots, \varepsilon _ {J}) \mid (\eta, W, X) \stackrel{\mathrm{i.i.d.}}{\sim} \text{Type I EV}$ (`Definition 26.1`) and $\eta \mid (W, X) \sim F(\cdot \mid \alpha)$ (conditionally independent of $(W, X){}$). Because $(w, x, \eta) \mapsto P _ {j}(w, x \mid \eta) \in (0, 1)$ is continuous and uniformly bounded with $\sum _ {j=1}^{J} P _ {j}(w, x \mid \eta) = 1$, Tonelli's theorem guarantees that the unconditional probability $P _ {j}(w, x \mid \theta) = \int _ {ℝ^{k _ {X}}} P _ {j}(w, x \mid \eta)\thinspace dF(\eta \mid \alpha)$ in (26.14) exists, satisfies $0 \lt P _ {j}(w, x \mid \theta) \lt 1$, and obeys $\sum _ {j=1}^{J} P _ {j}(w, x \mid \theta) = 1$ for *every* Borel probability measure $F(\cdot \mid \alpha)$ without requiring finite moments of $\eta$ (covering lognormal or heavy-tailed mixing distributions; here $\theta = (\beta _ {1}', \dots, \beta _ {J-1}', \alpha')'$ under $\beta _ {J} = 0$). For $\eta \sim \mathrm{N}(\gamma, \Sigma)$, positive semidefiniteness ${\Sigma \ge 0}$ is enforced smoothly by parameterizing the lower-triangular Cholesky factor $\Sigma = LL'$; $\ell _ {n}(\theta)$ is non-concave in $\alpha$, and by McFadden and Train (2000, Theorem 1), mixed logit choice probabilities can uniformly approximate any continuous random utility model on compact covariate sets to arbitrary accuracy.

**Note.** Section 26.7 Mixed Logit. Source passage: Ch_26/Ch_26.md, lines 331-340, 363-381; manuscript p. 840-841.

**Note (references).** (1) McFadden, Daniel and Kenneth Train (2000): “Mixed MNL models for discrete response,” *Journal of Applied Econometrics*, 15, 447-470. · [DOI 10.1002/1099-1255(200009/10)15:5<447::aid-jae570>3.0.co;2-1](https://doi.org/10.1002/1099-1255%28200009/10%2915:5%3C447::aid-jae570%3E3.0.co;2-1)
