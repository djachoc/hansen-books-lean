[Econometrics: records](../README.md) / [`ch13`](README.md)

### Definition (13.25 nonlinear GMM estimator and efficient weight matrix)

**Depends on:** Definition 13.1, Definition (13.2 moment equation model), Definition (13.4 GMM criterion function), Definition (13.11 iterated GMM estimator)

**Statement.**
GMM applies whenever an economic or statistical model implies the ${\ell \times 1}$ moment condition

$$
    𝔼\left[g _ {i}(\beta)\right]=0 .
$$

where $g _ {i}(\beta)$ is a possibly nonlinear function of the parameters $\beta$. Often, this is all that is known. Identification requires $\ell \geq k=\mathop{\mathrm{dim}}\nolimits(\beta)$. The GMM estimator minimizes

$$
    J(\beta)=n \bar{g} _ {n}(\beta)^{\prime} \widehat{𝑾} \bar{g} _ {n}(\beta)
$$

for some weight matrix $\widehat{𝑾}$ where

$$
    \bar{g} _ {n}(\beta)=\frac{1}{n} \sum _ {i=1}^{n} g _ {i}(\beta) .
$$

The efficient GMM estimator can be constructed by setting

$$
    \widehat{𝑾}=\left(\frac{1}{n} \sum _ {i=1}^{n} \widehat{g} _ {i} \widehat{g} _ {i}^{\prime}-\bar{g} _ {n} \bar{g} _ {n}^{\prime}\right)^{-1},
$$

with $\widehat{g} _ {i}=g _ {i}(\widetilde{\beta})$ constructed using a preliminary consistent estimator $\widetilde{\beta}$, perhaps obtained with $\widehat{𝑾}=𝑰 _ {\ell}$. As in the case of the linear model the weight matrix can be iterated until convergence to obtain the iterated GMM estimator.

**Note (addendum).** Mathematical completion: In the displayed two-step efficient weight matrix $\widehat{𝑾} = (\frac{1}{n}\sum _ {i=1}^{n}\widehat{g} _ {i}\widehat{g} _ {i}^{\prime} - \bar{g} _ {n}\bar{g} _ {n}^{\prime})^{-1}$, $\bar{g} _ {n}$ denotes $\bar{g} _ {n}(\widetilde{\beta}) = n^{-1}\sum _ {i=1}^{n}\widehat{g} _ {i}$ evaluated at the *same* preliminary estimator $\widetilde{\beta}$ as $\widehat{g} _ {i} = g _ {i}(\widetilde{\beta})$, so the inverted matrix equals the centered sample covariance $n^{-1}\sum _ {i=1}^{n}(\widehat{g} _ {i} - \bar{g} _ {n}(\widetilde{\beta}))(\widehat{g} _ {i} - \bar{g} _ {n}(\widetilde{\beta}))^{\prime} \ge 0$ (subtracting $\bar{g} _ {n}(\beta)$ at a different $\beta$ could destroy positive semidefiniteness), requiring $n \ge \ell + 1$ and $\Omega = 𝔼[g _ {i}(\beta _ {0})g _ {i}(\beta _ {0})^{\prime}] \gt 0$ for invertibility w.p.a. 1. For a nonlinear one-step estimator with $\widehat{𝑾} = 𝑰 _ {\ell}$ to be consistent for $\beta _ {0}$, global identification $𝔼[g _ {i}(\beta)] = 0 \iff \beta = \beta _ {0}$ on a compact parameter space $B \subset ℝ^{k}$ is required alongside uniform convergence of $\bar{g} _ {n}(\beta)$ (`Proposition 13.1`).

**Note.** Section 13.25 Nonlinear GMM. Source passage: Ch_13/Ch_13.md, lines 708-732; manuscript p. 432.
