[Econometrics: records](../README.md) / [`ch26`](README.md)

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
