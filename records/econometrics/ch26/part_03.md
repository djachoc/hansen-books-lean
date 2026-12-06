[Econometrics: records](../README.md) / [`ch26`](../ch26.md) / part 3 of 4

### Theorem 26.2

**Depends on:** Definition 26.1, Definition (26.6 nested logit model), Theorem 26.1

**Regime.** Nested latent utility maximization U\_{jk}^* = mu\_{jk} + varepsilon\_{jk} with error vector following the nested GEV distribution (26.13); no moment condition.

**Delivers.** Factored response probabilities P\_{jk} = P\_{k&#124;j} P_j with within-group conditional logit probabilities P\_{k&#124;j} and group probabilities P_j.

**Statement.**
**Theorem 26.2** Assume the utility of alternative $j k$ is $U _ {j k}^{\ast}=\mu _ {j k}+\varepsilon _ {j k}$ and the error vector has distribution function (26.13). Then the response probabilities equal $P _ {j k}=P _ {k \mid j} P _ {j}$ where

$$
    P _ {k \mid j}=\frac{\exp \left(\mu _ {j k} / \tau _ {j}\right)}{\sum _ {m=1}^{K _ {j}} \exp \left(\mu _ {j m} / \tau _ {j}\right)}
$$

and

$$
    P _ {j}=\frac{\left(\sum _ {m=1}^{K _ {j}} \exp \left(\mu _ {j m} / \tau _ {j}\right)\right)^{\tau _ {j}}}{\sum _ {\ell=1}^{J}\left(\sum _ {m=1}^{K _ {\ell}} \exp \left(\mu _ {\ell m} / \tau _ {\ell}\right)\right)^{\tau _ {\ell}}} .
$$

**Referenced equations:**

$$
    F\left(\varepsilon _ {11}, \ldots, \varepsilon _ {J K _ {J}}\right)=\exp \left(-\sum _ {j=1}^{J}\left[\sum _ {k=1}^{K _ {j}} \exp \left(-\frac{\varepsilon _ {j k}}{\tau _ {j}}\right)\right]^{\tau _ {j}}\right) . \qquad (26.13)
$$

**Proof.**
The proof method is similar to that of Theorem 26.1. The joint distribution of the errors is

$$
    F\left(\varepsilon _ {11}, \ldots, \varepsilon _ {J K _ {J}}\right)=\exp \left(-\sum _ {\ell=1}^{J}\left[\sum _ {m=1}^{K _ {\ell}} \exp \left(-\frac{\varepsilon _ {\ell m}}{\tau _ {\ell}}\right)\right]^{\tau _ {\ell}}\right) .
$$

The derivative with respect to $\varepsilon _ {j k}$ is

$$
    \begin{aligned}
    F _ {j k}\left(\varepsilon _ {11}, \ldots, \varepsilon _ {J K _ {J}}\right) & =\frac{\partial}{\partial \varepsilon _ {j k}} F\left(\varepsilon _ {11}, \ldots, \varepsilon _ {J K _ {J}}\right) \cr
    & =\exp \left(-\sum _ {\ell=1}^{J}\left[\sum _ {m=1}^{K _ {\ell}} \exp \left(-\frac{\varepsilon _ {\ell m}}{\tau _ {\ell}}\right)\right]^{\tau _ {\ell}}\right)\left[\sum _ {m=1}^{K _ {j}} \exp \left(-\frac{\varepsilon _ {j m}}{\tau _ {j}}\right)\right]^{\tau _ {j}-1} \exp \left(-\frac{\varepsilon _ {j k}}{\tau _ {j}}\right) .
    \end{aligned}
$$

The event $Y _ {j k}=1$ occurs if $U _ {j k}^{\ast} \geq U _ {\ell m}^{\ast}$ for all $\ell$ and $m$, which occurs when $\varepsilon _ {\ell m} \leq \varepsilon _ {j k}+\mu _ {j k}-\mu _ {l m}$. Setting $I _ {j}=\sum _ {m=1}^{K _ {j}} \exp \left(\mu _ {j m} / \tau _ {j}\right)$ and $I=\sum _ {\ell=1}^{J} I _ {\ell}^{\tau _ {\ell}}$ we find that

$$
    \begin{aligned}
    ℙ\left[Y _ {j k}=1\right] & =\int _ {-\infty}^{\infty} F _ {j k}\left(v+\mu _ {j k}-\mu _ {11}, \ldots, v+\mu _ {j k}-\mu _ {J K _ {J}}\right) d v \cr
    & =\int _ {-\infty}^{\infty} \exp \left(-\sum _ {\ell=1}^{J}\left[\sum _ {m=1}^{K _ {\ell}} \exp \left(-\frac{v+\mu _ {j k}-\mu _ {\ell m}}{\tau _ {\ell}}\right)\right]^{\tau _ {\ell}}\right)\left[\sum _ {m=1}^{K _ {j}} \exp \left(-\frac{v+\mu _ {j k}-\mu _ {j m}}{\tau _ {j}}\right)\right]^{\tau _ {j}-1} \exp \left(-\frac{v}{\tau _ {j}}\right) d v \cr
    & =I _ {j}^{\tau _ {j}-1}\left(\exp \left(-\mu _ {j k}\right)\right)^{\frac{\tau _ {j}-1}{\tau _ {j}}} \int _ {-\infty}^{\infty} \exp \left(-\exp \left(-v-\mu _ {j k}\right) \sum _ {\ell=1}^{J} \mkern0mu I _ {\ell}^{\tau _ {\ell}}\right) \exp (-v) d v \cr
    & =\frac{\exp \left(\mu _ {j k} / \tau _ {j}\right) I _ {j}^{\tau _ {j}-1}}{I} \int _ {-\infty}^{\infty} \exp \left(-\exp \left(-v-\mu _ {j k}+\log I\right)\right) \exp \left(-v-\mu _ {j k}+\log I\right) d v \cr
    & =\frac{\exp \left(\mu _ {j k} / \tau _ {j}\right) I _ {j}^{\tau _ {j}-1}}{I}=P _ {k \mid j} P _ {j}
    \end{aligned}
$$

as claimed.

**Note (addendum).** Mathematical completion: Assume $(\varepsilon _ {11}, \dots, \varepsilon _ {JK _ {J}}) \mid (W, X)$ follows (26.13) with $0 \lt \tau _ {\ell} \le 1$ for all $\ell = 1, \dots, J$ (so (26.13) has a strictly positive Lebesgue density on $ℝ^{N}$, $N := \sum _ {\ell=1}^{J} K _ {\ell}$, ensuring ties $\lbrace U _ {jk}^{\ast} = U _ {\ell m}^{\ast}\rbrace$ have probability zero and justifying Tonelli's theorem and the $(N-1)$-fold Fundamental Theorem of Calculus step in $ℙ[Y = jk] = \int _ {-\infty}^{\infty} F _ {jk}(v + \mu _ {jk} - \mu _ {11}, \dots, v + \mu _ {jk} - \mu _ {JK _ {J}})\thinspace dv$; in the text, $Y _ {jk} := \mathbb{1}\lbrace Y = jk\rbrace$ and $\mu _ {lm}$ denotes $\mu _ {\ell m}$). Supplying the intermediate exponent algebra in the display: for each $\ell$, $\sum _ {m=1}^{K _ {\ell}}\exp\bigl(-\frac{v + \mu _ {jk} - \mu _ {\ell m}}{\tau _ {\ell}}\bigr) = \exp\bigl(-\frac{v + \mu _ {jk}}{\tau _ {\ell}}\bigr)I _ {\ell}$, so raising to $\tau _ {\ell} \gt 0$ gives $\exp(-v - \mu _ {jk})I _ {\ell}^{\tau _ {\ell}}$ (summing to $\exp(-v - \mu _ {jk})I$), while at $\ell = j$ raising to $\tau _ {j} - 1$ and multiplying by $\exp(-v/\tau _ {j})$ gives $I _ {j}^{\tau _ {j}-1}\exp\bigl(-\frac{(\tau _ {j}-1)(v + \mu _ {jk}) + v}{\tau _ {j}}\bigr) = I _ {j}^{\tau _ {j}-1}\exp(\mu _ {jk}/\tau _ {j})\exp(-v - \mu _ {jk})$. Multiplying and dividing by $I \gt 0$ and changing variables to $u = v + \mu _ {jk} - \log I$ ($d u = d v$) evaluates the standard Gumbel density integral $\int _ {-\infty}^{\infty}\exp(-e^{-u})e^{-u}\thinspace du = 1$, leaving $\frac{\exp(\mu _ {jk}/\tau _ {j})I _ {j}^{\tau _ {j}-1}}{I} = \frac{\exp(\mu _ {jk}/\tau _ {j})}{I _ {j}}\cdot\frac{I _ {j}^{\tau _ {j}}}{I} = P _ {k \mid j}P _ {j}$. Defining the inclusive value $\mathrm{IV} _ {j} := \log I _ {j} = \log\bigl(\sum _ {m=1}^{K _ {j}}\exp(\mu _ {jm}/\tau _ {j})\bigr)$, nest probabilities take the upper-level logit form $P _ {j} = \frac{\exp(\tau _ {j}\mathrm{IV} _ {j})}{\sum _ {\ell=1}^{J}\exp(\tau _ {\ell}\mathrm{IV} _ {\ell})}$, overall expected maximum utility is $𝔼[\max _ {j,k} U _ {jk}^{\ast}] = \log\bigl(\sum _ {\ell=1}^{J}\exp(\tau _ {\ell}\mathrm{IV} _ {\ell})\bigr) + \gamma _ {\mathrm{Euler}}$, and for $\mu _ {jk} = w'\beta _ {jk} + x _ {jk}'\gamma$ the marginal effects are $\frac{\partial P _ {jk}}{\partial x _ {jk}} = \frac{\gamma}{\tau _ {j}}P _ {jk}\bigl(1 - (1 - \tau _ {j})P _ {k \mid j} - \tau _ {j}P _ {jk}\bigr)$, $\frac{\partial P _ {jk}}{\partial x _ {jm}} = -\frac{\gamma}{\tau _ {j}}P _ {jk}P _ {m \mid j}(1 - \tau _ {j} + \tau _ {j}P _ {j})$ ($m \ne k$), and $\frac{\partial P _ {jk}}{\partial x _ {\ell m}} = -\gamma P _ {jk}P _ {\ell m}$ ($\ell \ne j$).

**Note.** Section 26.6 Nested Logit. Source passage: Ch_26/Ch_26.md, lines 295-305; proof lines 742-769; manuscript p. 839.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch26/GeneralizedExtremeValue.lean#L410-L424). Also: [`theorem_26_2`](../../../lean/Hansen_METRICS/Ch26/GeneralizedExtremeValue.lean#L390-L408)

---

### Definition (26.6 nested logit MLE)

**Depends on:** Definition (26.6 nested logit model)

**Statement.**
Let $\theta$ be the parameters. The log-likelihood function is

$$
    \ell _ {n}(\theta)=\sum _ {i=1}^{n} \sum _ {j=1}^{J} \sum _ {k=1}^{K _ {j}} \mathbb{1}\left\lbrace Y _ {i}=j k\right\rbrace\left(\log P _ {k \mid j}\left(W _ {i}, X _ {i} \mid \theta\right)+\log P _ {j}\left(W _ {i}, X _ {i} \mid \theta\right)\right) .
$$

The MLE $\widehat{\theta}$ maximizes $\ell _ {n}(\theta)$. There is no algebraic solution so $\widehat{\theta}$ needs to be found numerically.

**Note (addendum).** Mathematical completion: Unlike conditional logit (`Definition (26.4 conditional logit MLE)`), the full-information nested logit log-likelihood $\ell _ {n}(\theta)$ is *not* globally concave in $\theta = (\beta, \gamma, \tau _ {1}, \dots, \tau _ {J})$ because $\tau _ {j}\log\bigl(\sum _ {m=1}^{K _ {j}}\exp((W _ {i}'\beta _ {jm} + X _ {ijm}'\gamma)/\tau _ {j})\bigr)$ couples $(\beta, \gamma)$ and $\tau _ {j}$ nonlinearly, so multiple local maxima can occur (Brownstone and Small (1989); McFadden (1981)'s two-step sequential estimator decomposes estimation into two globally concave conditional-logit stages at the cost of efficiency loss and two-step covariance correction). Furthermore, because RUM validity restricts $\tau _ {j} \in (0, 1]$, when a true dissimilarity parameter lies on the upper boundary $\tau _ {j,0} = 1$ (conditional logit within nest $j$, as in `Example (26.6 Koppelman transportation nested logit)`), the constrained FIML estimator $\widehat{\tau} _ {j} \in (0, 1]$ has a non-standard half-normal asymptotic distribution with a point mass of ${1}/2$ at $\widehat{\tau} _ {j} = 1$, invalidating standard normal $t$-statistics on the boundary (Self and Liang (1987); Andrews (1999)).

**Note.** Uses the factored response probabilities P\_{jk} = P\_{k&#124;j} P_j established in Theorem 26.2. Section 26.6 Nested Logit. Source passage: Ch_26/Ch_26.md, lines 309-315; manuscript p. 839.

**Note (references).** (1) Andrews, Donald W. K. (1999): “Estimation when a parameter is on a boundary,” *Econometrica*, 67, 1341-1383. · [DOI 10.1111/1468-0262.00082](https://doi.org/10.1111/1468-0262.00082) (2) Brownstone, David and Kenneth A. Small (1989): “Efficient estimation of nested logit models,” *Journal of Business and Economic Statistics*, 7, 67-74. · [DOI 10.1080/07350015.1989.10509714](https://doi.org/10.1080/07350015.1989.10509714) (3) McFadden, Daniel (1981): “Econometric models of probabilistic choice,” in Charles Manski and Daniel McFadden (editors) *Structural Analysis of Discrete Data with Econometric Applications*, 198-272, MIT Press. · [Containing volume ISBN 0-262-13159-5](https://openlibrary.org/isbn/0262131595) (4) Self, Steven G. and Kung-Yee Liang (1987): “Asymptotic properties of maximum likelihood estimators and likelihood ratio tests under nonstandard conditions,” *Journal of the American Statistical Association*, 82, 605-610. · [DOI 10.1080/01621459.1987.10478472](https://doi.org/10.1080/01621459.1987.10478472)

---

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

---

### Result (26.7 mixed logit error correlation across alternatives)

**Depends on:** Definition (26.7 mixed logit model and log-likelihood), Definition (26.5 independence of irrelevant alternatives)

**Regime.** Mixed logit latent utility U_j^* = W'beta_j + X_j'eta + varepsilon_j with finite mean gamma = E[eta] and covariance matrix var[eta], varepsilon_j i.i.d. Type I extreme value independent of eta given X.

**Delivers.** Composite utility errors V_j = X_j'(eta - gamma) + varepsilon_j are conditionally heteroskedastic and correlated across alternatives, partially breaking IIA.

**Statement.**
A useful feature of the mixed logit model is that the random coefficients induce correlation among the alternatives.

This non-zero correlation means that the IIA property is partially broken, giving the mixed logit model more flexibility than the conditional logit model to capture choice behavior.

**Proof.**
To see this, write $\gamma=𝔼[\eta]$ and $V _ {j}=X _ {j}^{\prime}(\eta-\gamma)+\varepsilon _ {j}$. Then the model can be written as

$$
    Y _ {j}^{\ast}=W^{\prime} \beta _ {j}+X _ {j}^{\prime} \gamma+V _ {j}
$$

which is the conventional random utility framework but with errors $V _ {j}$ instead of $\varepsilon _ {j}$. An important difference is that these errors are conditionally heteroskedastic and correlated across alternatives:

$$
    𝔼\left[V _ {j} V _ {\ell} \mid X _ {j}, X _ {\ell}\right]=X _ {j}^{\prime} \mathop{\mathrm{var}}\nolimits[\eta] X _ {\ell} .
$$

**Note (printed slip).** The composite-error latent utility display prints Y_j^* = W'beta_j + X_j'gamma + V_j; read U_j^* on the left-hand side.

**Note (addendum).** The second display prints E[V_j V_ell &#124; X_j, X_ell] = X_j' var[eta] X_ell without restricting j != ell or centering varepsilon_j. Because Type I extreme value errors have nonzero mean (Euler's constant) and variance pi^2 / 6, X_j' var[eta] X_ell is the conditional covariance cov(V_j, V_ell &#124; X_j, X_ell) for j != ell, while var(V_j &#124; X_j) = X_j' var[eta] X_j + pi^2 / 6.

**Note (addendum).** Mathematical completion: Assume $\eta \perp (W, X)$ with $𝔼\Vert\eta\Vert^{2} \lt \infty$ ($\gamma := 𝔼[\eta]$, $\Sigma _ {\eta} := \mathop{\mathrm{var}}\nolimits[\eta]$) and $(\varepsilon _ {1}, \dots, \varepsilon _ {J}) \perp (\eta, W, X)$ i.i.d. Type I extreme value. Centering $\tilde{\varepsilon} _ {j} := \varepsilon _ {j} - \gamma _ {\mathrm{Euler}}$ ($𝔼[\tilde{\varepsilon} _ {j}] = 0$, $\mathop{\mathrm{var}}\nolimits[\tilde{\varepsilon} _ {j}] = \pi^{2}/6$, which shifts every $U _ {j}^{\ast}$ by $-\gamma _ {\mathrm{Euler}}$ without changing $\mathop{\mathrm{argmax}}\nolimits _ {j} U _ {j}^{\ast}$) gives centered composite error $\widetilde{V} _ {j} := X _ {j}'(\eta - \gamma) + \tilde{\varepsilon} _ {j}$ satisfying $𝔼[\widetilde{V} _ {j} \mid W, X] = 0$, $\mathop{\mathrm{var}}\nolimits(\widetilde{V} _ {j} \mid W, X) = X _ {j}'\Sigma _ {\eta}X _ {j} + \frac{\pi^{2}}{6}$, and $𝔼[\widetilde{V} _ {j}\widetilde{V} _ {\ell} \mid W, X] = \mathop{\mathrm{cov}}\nolimits(V _ {j}, V _ {\ell} \mid W, X) = X _ {j}'\Sigma _ {\eta}X _ {\ell}$ for $j \ne \ell$. To see directly why IIA fails whenever $\eta$ is non-degenerate, differentiating (26.14) with respect to $x _ {k}$ ($k \notin \lbrace j, \ell\rbrace$) under the integral sign (justified by Dominated Convergence when $𝔼\Vert\eta\Vert \lt \infty$ since $\Vert\frac{\partial}{\partial x _ {k}}P _ {j}(w, x \mid \eta)\Vert = \Vert\eta P _ {j}(w, x \mid \eta)P _ {k}(w, x \mid \eta)\Vert \le \Vert\eta\Vert$) yields $\frac{\partial}{\partial x _ {k}}\log\frac{P _ {j}(w, x)}{P _ {\ell}(w, x)} = \frac{\int \eta P _ {\ell}(w, x \mid \eta)P _ {k}(w, x \mid \eta)\thinspace dF(\eta)}{P _ {\ell}(w, x)} - \frac{\int \eta P _ {j}(w, x \mid \eta)P _ {k}(w, x \mid \eta)\thinspace dF(\eta)}{P _ {j}(w, x)}$, which is non-zero in general: for $J = 3$, $w = 0$, $ℙ[\eta = 1] = ℙ[\eta = -1] = 1/2$, $x _ {1} = 1$, and $x _ {2} = 0$, the odds ratio $P _ {1}/P _ {2}$ equals ${1}$ when alternative ${3}$ is removed from the choice set and tends to $e$ as $x _ {3} \to -\infty$, yet equals $\frac{4 + e + e^{-1}}{2 + 2(e + e^{-1})} \lt 1$ at $x _ {3} = 1$.

**Note.** Section 26.7 rewrites the latent utility around gamma = E[eta] with composite error V_j = X_j'(eta - gamma) + varepsilon_j between the opening claim and the concluding sentence. Section 26.7 Mixed Logit. Source passage: Ch_26/Ch_26.md, lines 348-348, 361-361; proof lines 349-359; manuscript p. 840-841.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch26/MixedLogit.lean#L11-L46)

---

### Definition (26.7 Monte Carlo integration for mixed logit)

**Depends on:** Definition (26.7 mixed logit model and log-likelihood)

**Statement.**
The integral in (26.14) is not available in closed form. A standard numerical implementation ${ }^{9}$ is Monte Carlo integration (estimation by simulation). This technique works as follows.Let $\left\lbrace\eta _ {1}, \ldots, \eta _ {G}\right\rbrace$ be a set of i.i.d. pseudo-random draws from $F(\eta \mid \alpha)$. The simulation estimator of (26.14) is

$$
    \widetilde{P} _ {j}(w, x)=\frac{1}{G} \sum _ {g=1}^{G} P _ {j}\left(w, x \mid \eta _ {g}\right) .
$$

As $G$ increases this converges in probability to (26.14). Monte Carlo integration is computationally more efficient than numerical integration when the dimension of $\eta$ is three or larger, but is considerably more computationally intensive than non-random conditional logit.

**Referenced equations:**

$$
    P _ {j}(w, x)=\int P _ {j}(w, x \mid \eta) d F(\eta \mid \alpha) . \qquad (26.14)
$$

**Note (addendum).** Mathematical completion (simulation bias and $\sqrt{n}/G \to 0$ rate for Maximum Simulated Likelihood): To ensure $\theta \mapsto \widetilde{\ell} _ {n}(\theta) := \sum _ {i=1}^{n}\sum _ {j=1}^{J}\mathbb{1}\lbrace Y _ {i} = j\rbrace\log\widetilde{P} _ {j}(W _ {i}, X _ {i} \mid \theta)$ is smooth and independent across observations, one draws underlying primitives $u _ {i g}$ ($i = 1, \dots, n$, $g = 1, \dots, G$, held fixed across optimization iterations) independently across both $i$ and $g$ and sets $\eta _ {ig} = h(u _ {ig}; \alpha)$ (e.g., $\eta _ {ig} = \gamma + Lu _ {ig}$ for $u _ {ig} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(0, I){}$). For fixed $(w, x, \theta)$, $𝔼 _ {u}[\widetilde{P} _ {j}(w, x)] = P _ {j}(w, x)$ is unbiased and $\widetilde{P} _ {j}(w, x) \overset{a.s.\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} P _ {j}(w, x)$ as $G \to \infty$ (`hansen_2022_probabilitystatistics :: Theorem 7.12`). However, because $\log$ is strictly concave, Jensen's inequality implies downward bias $𝔼 _ {u}[\log\widetilde{P} _ {j}] \lt \log P _ {j}$: a second-order Taylor expansion around $P _ {j} \gt 0$ gives $𝔼 _ {u}[\log\widetilde{P} _ {j}] - \log P _ {j} = -\frac{\mathop{\mathrm{var}}\nolimits _ {u}(P _ {j}(w, x \mid \eta _ {i1}))}{2GP _ {j}^{2}} + O(G^{-2})$, inducing an $O(G^{-1})$ bias in the simulated score. Summing across $n$ independent individuals decomposes $\frac{1}{\sqrt{n}}\nabla _ {\theta}\widetilde{\ell} _ {n}(\theta _ {0}) = \frac{1}{\sqrt{n}}\nabla _ {\theta}\ell _ {n}(\theta _ {0}) + O _ {p}(G^{-1/2}) + O _ {p}(\sqrt{n}/G)$ (Lee (1995); Hajivassiliou and Ruud (1994); Gouriéroux and Monfort (1996); Train (2009, Section 10.3), writing $R \equiv G$ draws per observation): if $G$ is fixed as $n \to \infty$, the MSL estimator $\widehat{\theta} _ {\mathrm{MSL}}$ is inconsistent; if $G \to \infty$ with $\sqrt{n}/G \to c \in (0, \infty)$, $\widehat{\theta} _ {\mathrm{MSL}}$ is consistent but $\sqrt{n}(\widehat{\theta} _ {\mathrm{MSL}} - \theta _ {0})$ exhibits non-zero asymptotic bias proportional to $c$; and if $G \to \infty$ with $\sqrt{n}/G \to 0$ (equivalently $\sqrt{n}/R \to 0$), $\sqrt{n}(\widehat{\theta} _ {\mathrm{MSL}} - \widehat{\theta} _ {\mathrm{MLE}}) = o _ {p}(1)$, so MSL is asymptotically equivalent to exact MLE (while in dimension $d = \dim(\eta)$, Monte Carlo's $O(G^{-1/2})$ root-MSE beats $G$-node tensor quadrature's $O(G^{-r/d})$ error for $d \ge 3$ when smoothness $r$ is moderate).

**Note.** Footnote 9 notes that when the random coefficient eta is scalar, numerical integration by quadrature is computationally more efficient. Section 26.7 Mixed Logit. Source passage: Ch_26/Ch_26.md, lines 383-389; manuscript p. 841.

**Note (references).** (1) Gouriéroux, Christian and Alain Monfort (1996): *Simulation-Based Econometric Methods*, Oxford University Press. · [DOI 10.1093/0198774753.001.0001](https://doi.org/10.1093/0198774753.001.0001) · [ISBN 0-19-877475-3](https://openlibrary.org/isbn/0198774753) (2) Hajivassiliou, Vassilis A. and Paul A. Ruud (1994): “Classical estimation methods for LDV models using simulation,” in Robert F. Engle and Daniel L. McFadden (editors) *Handbook of Econometrics*, Volume 4, 2383-2441, North Holland. · [DOI 10.1016/s1573-4412(05)80009-1](https://doi.org/10.1016/s1573-4412%2805%2980009-1) (3) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (4) Lee, Lung-Fei (1995): “Asymptotic bias in simulated maximum likelihood estimation of discrete choice models,” *Econometric Theory*, 11, 437-483. · [DOI 10.1017/s0266466600009361](https://doi.org/10.1017/s0266466600009361) (5) Train, Kenneth E. (2009): *Discrete Choice Methods with Simulation*, Second Edition, Cambridge University Press. · [DOI 10.1017/CBO9780511753930](https://doi.org/10.1017/CBO9780511753930)

---

### Definition (26.8 simple multinomial probit and MLE)

**Depends on:** Definition (26.2 latent utility model and base alternative)

**Statement.**
The **simple multinomial probit** and **simple conditional multinomial probit** models combine the latent utility model

$$
    U _ {j}^{\ast}=W^{\prime} \beta _ {j}+\varepsilon _ {j} \qquad (26.16)
$$

or

$$
    U _ {j}^{\ast}=W^{\prime} \beta _ {j}+X _ {j}^{\prime} \gamma+\varepsilon _ {j} \qquad (26.17)
$$

with the assumption that $\varepsilon _ {j}$ is i.i.d. $\mathrm{N}(0,1)$. These are identical to the simple multinomial logit model of Section 26.3 and the conditional logit model of Section 26.4 except that the error distribution is normal instead of extreme value.

Identification is identical to multinomial logit. The coefficients $\beta _ {j}$ and $\gamma$ are only identified up to scale and the coefficients $\beta _ {j}$ are only identified relative to a base alternative.

Let $\theta=\left(\beta _ {1}, \ldots \beta _ {J}, \gamma\right)$ denote the parameters. Given the sample $\left\lbrace Y _ {i}, W _ {i}, X _ {i}\right\rbrace$ the log-likelihood is

$$
    \ell _ {n}(\theta)=\sum _ {i=1}^{n} \sum _ {j=1}^{J} \mathbb{1}\left\lbrace Y _ {i}=j\right\rbrace \log P _ {j}\left(W _ {i}, X _ {i} \mid \theta\right) .
$$

The maximum likelihood estimator (MLE) $\widehat{\theta}$ maximizes $\ell _ {n}(\theta)$.

**Note (addendum).** Mathematical completion: Normalizing $\varepsilon _ {j} \mid (W, X) \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(0, 1)$ fixes $\mathop{\mathrm{var}}\nolimits[\varepsilon _ {j}] = 1$ and $\mathop{\mathrm{var}}\nolimits[\varepsilon _ {j} - \varepsilon _ {\ell}] = 2$ ($j \ne \ell$); hence at $J = 2$ with $\beta _ {2} = 0$, $P _ {1}(W, X) = \Phi\bigl((W'\beta _ {1} + (X _ {1} - X _ {2})'\gamma)/\sqrt{2}\bigr)$, rescaling standard binary probit coefficients (`Definition (25.3 probit model)`) by $1/\sqrt{2}$ (and conditional logit coefficients roughly by $\sqrt{6}/\pi \approx 0.780$). Regarding IIA: for $J \ge 3$, simple multinomial probit violates exact IIA—for $J = 3$ with deterministic utilities $(\mu _ {1}, \mu _ {2}) = (1, 0)$, $P _ {1}/P _ {2}$ increases from $\Phi(1/\sqrt{2})/\Phi(-1/\sqrt{2}) \approx 3.171$ as $\mu _ {3} \to -\infty$ to ${\approx 4.753}$ at $\mu _ {3} = 2$—yet exchangeability of $\varepsilon \sim \mathrm{N}(0, I _ {J})$ still forces $P _ {1} = P _ {2} = P _ {3} = 1/3$ whenever $\mu _ {1} = \mu _ {2} = \mu _ {3}$, failing the red-bus/blue-bus benchmark. Notably, unlike general multinomial probit (`Definition (26.9 GHK simulated maximum likelihood)`), for fixed covariance $\Sigma = I _ {J}$ the log-likelihood $\ell _ {n}(\theta)$ *is* globally concave in $\theta = (\beta _ {1}', \dots, \beta _ {J-1}', \gamma')'$ ($\beta _ {J} = 0$): for each $(i, j)$, the indicator $\mathbb{1}\lbrace\forall \ell \ne j,\thinspace \varepsilon _ {\ell} - \varepsilon _ {j} \le (Z _ {ij} - Z _ {i\ell})'\theta\rbrace$ of a convex half-space intersection in $(\varepsilon, \theta)$ and the Gaussian density $\prod _ {m=1}^{J}\phi(\varepsilon _ {m})$ are jointly log-concave on $ℝ^{J+d}$, so marginalizing over $\varepsilon$ preserves log-concavity of $\theta \mapsto P _ {j}(W _ {i}, X _ {i} \mid \theta)$ by Prékopa's theorem (Prékopa (1973, Theorem 6)).

**Note.** Section 26.8 Simple Multinomial Probit. Source passage: Ch_26/Ch_26.md, lines 397-409, 413-413, 427-433; manuscript p. 841-842.

**Note (references).** (1) Prékopa, András (1973): “On logarithmic concave measures and functions,” *Acta Scientiarum Mathematicarum (Szeged)*, 34, 335-343. · No DOI, ISBN or JSTOR identifier found.

---

### Theorem 26.3

**Depends on:** Definition (26.8 simple multinomial probit and MLE), Theorem 26.1

**Regime.** Simple multinomial probit (26.16) or simple conditional multinomial probit (26.17) with varepsilon_j i.i.d. N(0, 1) given (W, X); no moment condition.

**Delivers.** One-dimensional Gaussian integral representation (26.18) for the response probabilities P_j(W, X).

**Statement.**
**Theorem 26.3** In the simple multinomial probit and simple conditional multinomial probit models the response probabilities equal

$$
    P _ {j}(W, X)=\int _ {-\infty}^{\infty} \prod _ {\ell \neq j} \Phi\left(W^{\prime}\left(\beta _ {j}-\beta _ {\ell}\right)+\left(X _ {j}-X _ {\ell}\right)^{\prime} \gamma+v\right) \phi(v) d v \qquad (26.18)
$$

where $\Phi(v)$ and $\phi(v)$ are the normal distribution and density functions.

**Referenced equations:**

$$
    U _ {j}^{\ast}=W^{\prime} \beta _ {j}+\varepsilon _ {j} \qquad (26.16)
$$

$$
    U _ {j}^{\ast}=W^{\prime} \beta _ {j}+X _ {j}^{\prime} \gamma+\varepsilon _ {j} \qquad (26.17)
$$

$$
    ℙ[Y=j]=\int _ {-\infty}^{\infty} F _ {j}\left(\varepsilon _ {j}+\mu _ {j 1}, \ldots, \varepsilon _ {j}+\mu _ {j J}\right) d \varepsilon _ {j} . \qquad (26.27)
$$

**Proof.**
We follow the proof of Theorem 26.1 through (26.27), where in this case $\mu _ {j \ell}=$ $X^{\prime}\left(\beta _ {j}-\beta _ {\ell}\right)+\left(Z _ {j}-Z _ {\ell}\right)^{\prime} \gamma$ and

$$
    F _ {j}\left(\varepsilon _ {1}, \ldots, \varepsilon _ {J}\right)=\frac{\partial}{\partial \varepsilon _ {j}} F\left(\varepsilon _ {1}, \ldots, \varepsilon _ {J}\right)=\prod _ {\ell \neq j} \Phi\left(\mu _ {j \ell}+\varepsilon _ {j}\right) \phi\left(\varepsilon _ {j}\right)
$$

Thus

$$
    ℙ[Y=j]=\int _ {-\infty}^{\infty} \prod _ {\ell \neq j} \Phi\left(\mu _ {j \ell}+v\right) \phi(v) d v
$$

as claimed.

**Note (printed slip).** The proof defines mu\_{j ell} = X'(beta_j - beta_ell) + (Z_j - Z_ell)'gamma; in the notation of Section 26.8 and Theorem 26.3, read W'(beta_j - beta_ell) + (X_j - X_ell)'gamma.

**Note (printed slip).** The first display of the proof prints (partial / partial varepsilon_j) F(varepsilon_1, ..., varepsilon_J) = prod\_{ell != j} Phi(mu\_{j ell} + varepsilon_j) phi(varepsilon_j); at (varepsilon_1, ..., varepsilon_J) the partial derivative is prod\_{ell != j} Phi(varepsilon_ell) phi(varepsilon_j), which becomes prod\_{ell != j} Phi(mu\_{j ell} + varepsilon_j) phi(varepsilon_j) after evaluating at varepsilon_ell = varepsilon_j + mu\_{j ell} in (26.27).

**Note (addendum).** Mathematical completion: Assume $(\varepsilon _ {1}, \dots, \varepsilon _ {J}) \mid (W, X) \sim \mathrm{N}(0, I _ {J})$ and define $\mu _ {j\ell} := W'(\beta _ {j} - \beta _ {\ell}) + (X _ {j} - X _ {\ell})'\gamma$ ($\ell \ne j$; set $X _ {\ell} = 0$ for (26.16)). Because $(\varepsilon _ {1}, \dots, \varepsilon _ {J}) \mid (W, X)$ has a Lebesgue density on $ℝ^{J}$, ties $\lbrace U _ {j}^{\ast} = U _ {\ell}^{\ast}\rbrace = \lbrace\varepsilon _ {\ell} - \varepsilon _ {j} = \mu _ {j\ell}\rbrace$ ($\ell \ne j$) have conditional probability zero, so $ℙ[Y = j \mid W, X] = ℙ[\bigcap _ {\ell \ne j}\lbrace\varepsilon _ {\ell} \le \mu _ {j\ell} + \varepsilon _ {j}\rbrace \mid W, X]$. Conditioning further on $\varepsilon _ {j} = v$ and applying the Law of Iterated Expectations (`Theorem 2.1`) / Fubini's theorem directly—without requiring $J$-dimensional differentiation of $F$—mutual conditional independence of $\varepsilon _ {1}, \dots, \varepsilon _ {J}$ given $(W, X)$ implies $(\varepsilon _ {\ell}) _ {\ell \ne j} \mid (W, X, \varepsilon _ {j} = v) \sim \prod _ {\ell \ne j}\mathrm{N}(0, 1)$, hence $ℙ[\bigcap _ {\ell \ne j}\lbrace\varepsilon _ {\ell} \le \mu _ {j\ell} + \varepsilon _ {j}\rbrace \mid W, X, \varepsilon _ {j} = v] = \prod _ {\ell \ne j}\Phi(\mu _ {j\ell} + v)$, and integrating against $\varepsilon _ {j} \mid (W, X) \sim \mathrm{N}(0, 1)$ gives (26.18). Since $0 \lt \prod _ {\ell \ne j}\Phi(\mu _ {j\ell} + v) \lt 1$ for all $v \in ℝ$ and all derivatives of $\Phi$ are uniformly bounded on $ℝ$, $P _ {j}(W, X) \in (0, 1)$ is $C^{\infty}$ in $(\beta, \gamma)$ by Dominated Convergence, and substituting $v = \sqrt{2}\thinspace t$ ($\phi(v)\thinspace dv = \pi^{-1/2}e^{-t^{2}}\thinspace dt$) puts (26.18) directly in Gauss–Hermite quadrature form.

**Note.** Section 26.8 Simple Multinomial Probit. Source passage: Ch_26/Ch_26.md, lines 417-423; proof lines 771-783; manuscript p. 842.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch26/MultinomialProbit.lean#L75-L82)

---

### Definition (26.9 general multinomial probit and differenced utility)

**Depends on:** Definition (26.8 simple multinomial probit and MLE)

**Statement.**
A model which avoids the correlation constraints of multinomial and nested logit is **general multinomial probit**, which is (26.17) with the error vector $\varepsilon \sim \mathrm{N}(0, \Sigma)$ and unconstrained $\Sigma$.

Identification of the coefficients is the same as multinomial logit. The coefficients $\beta _ {j}$ and $\gamma$ are only identified up to scale, and the coefficients $\beta _ {j}$ are only identified relative to a base alternative $J$.

Identification of the covariance matrix $\Sigma$ requires more attention. It turns out to be useful to rewrite the model in terms of differenced utility, where differences are taken with respect to the base alternative $J$. The differenced utilities are

$$
    U _ {j}^{\ast}-U _ {J}^{\ast}=W^{\prime}\left(\beta _ {j}-\beta _ {J}\right)+\left(X _ {j}-X _ {J}\right)^{\prime} \gamma+\varepsilon _ {j J} \qquad (26.19)
$$

where $\varepsilon _ {j J}=\varepsilon _ {j}-\varepsilon _ {J}$. Let $\Sigma _ {J}$ be the covariance matrix of $\varepsilon _ {j J}$ for $j=1, \ldots, J-1$. For example, suppose that the errors $\varepsilon _ {j}$ are i.i.d. $\mathrm{N}(0,1)$. In this case $\Sigma _ {J}$ equals

$$
    \Sigma _ {J}=\left[\begin{array}{cccc}
    2 & 1 & \cdots & 1 \cr
    1 & 2 & \cdots & 1 \cr
    \vdots & \vdots & \ddots & \vdots \cr
    1 & 1 & \cdots & 2
    \end{array}\right] . \qquad (26.20)
$$

The scale of (26.19) is not identified so $\Sigma _ {J}$ is normalizing by fixing one diagonal element of $\Sigma _ {J}$. In Stata, for example, `cmmprobit` normalizes the variance of one element - the "scale alternative" - to 2, in order to match the case (26.20). Consequently, $\Sigma _ {J}$ has $(J-1) J / 2-1$ free covariance parameters.

**Referenced equations:**

$$
    U _ {j}^{\ast}=W^{\prime} \beta _ {j}+X _ {j}^{\prime} \gamma+\varepsilon _ {j} \qquad (26.17)
$$

**Note (addendum).** Mathematical completion (proof of covariance identification and $\frac{J(J-1)}{2} - 1$ parameter count): Let $M _ {J} := [I _ {J-1},\thinspace -𝟏 _ {J-1}] \in ℝ^{(J-1) \times J}$ be the differencing matrix with respect to base alternative $J$, so $\varepsilon^{(J)} := (\varepsilon _ {1J}, \dots, \varepsilon _ {J-1,J})' = M _ {J}\varepsilon \sim \mathrm{N}(0, \Sigma _ {J})$ where $\Sigma _ {J} = M _ {J}\Sigma M _ {J}'$ has entries $(\Sigma _ {J}) _ {j\ell} = \Sigma _ {j\ell} + \Sigma _ {JJ} - \Sigma _ {jJ} - \Sigma _ {\ell J}$ (at $\Sigma = I _ {J}$, $\Sigma _ {J} = I _ {J-1} + 𝟏 _ {J-1}𝟏 _ {J-1}'$, giving diagonal ${2}$ and off-diagonal ${1}$ in (26.20)). Non-degeneracy of the $(J-1)$-dimensional Gaussian orthant probabilities requires $\Sigma _ {J} \gt 0$ (positive definite). Because $M _ {J}𝟏 _ {J} = 0$, replacing $\Sigma$ by $\widetilde{\Sigma} = \Sigma + 𝟏 _ {J}a' + a𝟏 _ {J}' + c𝟏 _ {J}𝟏 _ {J}' \ge 0$ ($a \in ℝ^{J}, c \in ℝ$) satisfies $M _ {J}\widetilde{\Sigma}M _ {J}' = \Sigma _ {J}$ and leaves the joint law of utility differences (26.19)—hence all choice probabilities—identical; thus $J$ of the $\frac{J(J+1)}{2}$ entries of $\Sigma$ are non-identified, leaving only the $\frac{J(J-1)}{2}$ distinct entries of symmetric $\Sigma _ {J}$ ($\frac{J(J+1)}{2} - J = \frac{J(J-1)}{2}$). Finally, multiplying $(\beta _ {j} - \beta _ {J}, \gamma, \varepsilon^{(J)})$ by $s \gt 0$ rescales $\Sigma _ {J} \mapsto s^{2}\Sigma _ {J}$ without changing $\mathop{\mathrm{argmax}}\nolimits _ {j} U _ {j}^{\ast}$; fixing one positive diagonal entry $(\Sigma _ {J}) _ {11} = 2$ reduces the free covariance parameters to $\frac{J(J-1)}{2} - 1$ (${0}$ for $J = 2$, ${2}$ for $J = 3$, ${5}$ for $J = 4$; Dansie (1985); Bunch (1991, Theorem 1)). Point identification of $(\beta _ {1}, \dots, \beta _ {J-1}, \gamma, \Sigma _ {J})$ holds when an alternative-varying regressor $X _ {j}$ with ${\gamma \ne 0}$ has full-dimensional support on $ℝ^{J-1}$ given $W$, whereas with only alternative-invariant regressors $W$ identification relies thinly on Gaussian tail nonlinearity (Bunch (1991, Theorem 1); Keane (1992)).

**Note.** Section 26.9 General Multinomial Probit. Source passage: Ch_26/Ch_26.md, lines 441-462; manuscript p. 842-843.

**Note (references).** (1) Bunch, David S. (1991): “Estimability in the multinomial probit model,” *Transportation Research Part B: Methodological*, 25, 1-12. · [DOI 10.1016/0191-2615(91)90009-8](https://doi.org/10.1016/0191-2615%2891%2990009-8) (2) Dansie, B. R. (1985): “Parameter estimability in the multinomial probit model,” *Transportation Research Part B: Methodological*, 19, 526-528. · [DOI 10.1016/0191-2615(85)90047-5](https://doi.org/10.1016/0191-2615%2885%2990047-5) (3) Keane, Michael P. (1992): “A note on identification in the multinomial probit model,” *Journal of Business and Economic Statistics*, 10, 193-200. · [DOI 10.1080/07350015.1992.10509898](https://doi.org/10.1080/07350015.1992.10509898)

---

[Previous part](part_02.md) · [Next part](part_04.md)
