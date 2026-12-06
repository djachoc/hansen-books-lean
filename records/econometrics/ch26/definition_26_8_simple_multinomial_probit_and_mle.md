[Econometrics: records](../README.md) / [`ch26`](README.md)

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
