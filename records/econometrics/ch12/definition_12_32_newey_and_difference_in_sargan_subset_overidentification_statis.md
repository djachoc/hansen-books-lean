[Econometrics: records](../README.md) / [`ch12`](README.md)

### Definition (12.32 Newey and difference-in-Sargan subset overidentification statistics)

**Depends on:** Definition (12.31 Sargan and Basmann overidentification test statistics)

**Statement.**
Partition $Z=\left(Z _ {a}, Z _ {b}\right)$ with dimensions $\ell _ {a}$ and $\ell _ {b}$, respectively, where $Z _ {a}$ contains the instruments which are believed to be uncorrelated with $e$ and $Z _ {b}$ contains the instruments which may be correlated with $e$. It is necessary to select this partition so that $\ell _ {a}\gt k$, or equivalently $\ell _ {b}\lt\ell-k$. This means that the model with just the instruments $Z _ {a}$ is over-identified, or that $\ell _ {b}$ is smaller than the number of overidentifying restrictions. (If $\ell _ {a}=k$ then the tests described here exist but reduce to the Sargan test so are not interesting.) Hence the tests require that $\ell-k\gt1$, that the number of overidentifying restrictions exceeds one.

Given this partition the maintained hypothesis is $𝔼\left[Z _ {a} e\right]=0$. The null and alternative hypotheses are $ℍ _ {0}: 𝔼\left[Z _ {b} e\right]=0$ against $ℍ _ {1}: 𝔼\left[Z _ {b} e\right] \neq 0$. That is, the null hypothesis is that the full set of moment conditions are valid while the alternative hypothesis is that the instrument subset $Z _ {b}$ is correlated with $e$ and thus an invalid instrument. Rejection of $ℍ _ {0}$ in favor of $ℍ _ {1}$ is then interpreted as evidence that $Z _ {b}$ is misspecified as an instrument.

Based on the same reasoning as described in the previous section, to test $ℍ _ {0}$ against $ℍ _ {1}$ we consider a partitioned version of the regression (12.66)

$$
    e=Z _ {a}^{\prime} \alpha _ {a}+Z _ {b}^{\prime} \alpha _ {b}+\nu
$$

but now focus on the coefficient $\alpha _ {b}$. Given $𝔼\left[Z _ {a} e\right]=0, ℍ _ {0}$ is equivalent to $\alpha _ {b}=0$. The equation is estimated by least squares replacing the unobserved $e _ {i}$ with the 2SLS residual $\widehat{e} _ {i}$. The estimate of $\alpha _ {b}$ is

$$
    \widehat{\alpha} _ {b}=\left(𝒁 _ {b}^{\prime} 𝑴 _ {a} 𝒁 _ {b}\right)^{-1} 𝒁 _ {b}^{\prime} 𝑴 _ {a} \widehat{𝒆}
$$

where $𝑴 _ {a}=𝑰 _ {n}-𝒁 _ {a}\left(𝒁 _ {a}^{\prime} 𝒁 _ {a}\right)^{-1} 𝒁 _ {a}^{\prime}$. Newey (1985) showed that an optimal (asymptotically most powerful) test of $ℍ _ {0}$ against $ℍ _ {1}$ is to reject for large values of the score statistic

$$
    N=\widehat{\alpha} _ {b}^{\prime}\left(\widehat{\mathop{\mathrm{var}}\nolimits}\left[\widehat{\alpha} _ {b}\right]\right)^{-} \widehat{\alpha} _ {b}=\frac{\widehat{𝒆}^{\prime} 𝑹\left(𝑹^{\prime} 𝑹-𝑹^{\prime} \widehat{𝑿}\left(\widehat{𝑿}^{\prime} \widehat{𝑿}\right)^{-1} \widehat{𝑿}^{\prime} 𝑹\right)^{-1} 𝑹^{\prime} \widehat{𝒆}}{\widehat{\sigma}^{2}}
$$

where $\widehat{𝑿}=𝑷 𝑿, 𝑷=𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime}, 𝑹=𝑴 _ {a} 𝒁 _ {b}$, and $\widehat{\sigma}^{2}=\frac{1}{n} \widehat{𝒆}^{\prime} \widehat{𝒆}$.

Independently from Newey (1985), Eichenbaum, L. Hansen, and Singleton (1988) proposed a test based on the difference of Sargan statistics. Let $S$ be the Sargan test statistic (12.67) based on the full instrument set and $S _ {a}$ be the Sargan statistic based on the instrument set $Z _ {a}$. The Sargan difference statistic is $C=S-S _ {a}$. Specifically, let $\widetilde{\beta} _ {2 \text { sls }}$ be the 2SLS estimator using the instruments $Z _ {a}$ only, set $\widetilde{e} _ {i}=Y _ {i}-X _ {i}^{\prime} \widetilde{\beta} _ {2 \text { sls }}$, and set $\widetilde{\sigma}^{2}=\frac{1}{n} \widetilde{𝒆}^{\prime} \widetilde{𝒆}$. Then

$$
    S _ {a}=\frac{\widetilde{𝒆}^{\prime} 𝒁 _ {a}\left(𝒁 _ {a}^{\prime} 𝒁 _ {a}\right)^{-1} 𝒁 _ {a}^{\prime} \widetilde{𝒆}}{\widetilde{\sigma}^{2}} .
$$

An advantage of the $C$ statistic is that it is quite simple to calculate from the standard regression output.

At this point it is useful to reflect on our stated requirement that $\ell _ {a}\gt k$. Indeed, if $\ell _ {a}\lt k$ then $Z _ {a}$ fails the order condition for identification and $\widetilde{\beta} _ {2 \text { sls }}$ cannot be calculated. Thus $\ell _ {a} \geq k$ is necessary to compute $S _ {a}$ and hence $S$. Furthermore, if $\ell _ {a}=k$ then model $a$ is just identified so while $\widetilde{\beta} _ {2 \text { sls }}$ can be calculated, the statistic $S _ {a}=0$ so $C=S$. Thus when $\ell _ {a}=k$ the subset test equals the full overidentification test so there is no gain from considering subset tests.

The $C$ statistic $S _ {a}$ is asymptotically equivalent to replacing $\widetilde{\sigma}^{2}$ in $S _ {a}$ with $\widehat{\sigma}^{2}$, yielding the statistic

$$
    C^{\ast}=\frac{\widehat{𝒆}^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} \widehat{𝒆}}{\widehat{\sigma}^{2}}-\frac{\widetilde{𝒆}^{\prime} 𝒁 _ {a}\left(𝒁 _ {a}^{\prime} 𝒁 _ {a}\right)^{-1} 𝒁 _ {a}^{\prime} \tilde{𝒆}}{\widehat{\sigma}^{2}} .
$$

It turns out that this is Newey's statistic $N$. These tests have chi-square asymptotic distributions.

Let $c$ satisfy $\alpha=1-G _ {\ell _ {b}}(c)$.

**Referenced equations:**

$$
    e=Z^{\prime} \alpha+\nu \qquad (12.66)
$$

$$
    S=\widehat{\alpha}^{\prime}(\widehat{\mathop{\mathrm{var}}\nolimits}[\widehat{\alpha}])^{-} \widehat{\alpha}=\frac{\widehat{𝒆}^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} \widehat{𝒆}}{\widehat{\sigma}^{2}} . \qquad (12.67)
$$

**Note (printed slip).** In the order-condition discussion, the text prints 'Thus $\ell _ a \geq k$ is necessary to compute $S _ a$ and hence $S$'; read 'and hence $C$' (since $C = S - S _ a$, whereas $S$ uses the full instrument vector $Z$).

**Note (printed slip).** In the discussion of $C^\ast$, the text prints 'The $C$ statistic $S _ a$ is asymptotically equivalent to replacing $\widetilde{\sigma}^2$ in $S _ a$ with $\widehat{\sigma}^2$'; delete the extraneous $\text{'}S _ a$' after 'The $C$ statistic'.

**Note (addendum).** Mathematical completion: In Newey's (1985) subset score statistic $N$, observe that although the first expression writes a generalized inverse $(\widehat{\mathop{\mathrm{var}}\nolimits}[\widehat{\alpha} _ {b}])^{-}$, the second expression uses an *ordinary* $\ell _ {b} \times \ell _ {b}$ matrix inverse $(𝑹^{\prime}𝑹 - 𝑹^{\prime}\widehat{𝑿}(\widehat{𝑿}^{\prime}\widehat{𝑿})^{-1}\widehat{𝑿}^{\prime}𝑹)^{-1}$! Let us prove that this $\ell _ {b} \times \ell _ {b}$ matrix is indeed **strictly positive definite** whenever $𝒁^{\prime}𝒁 \gt 0$ and the subset-instrument 2SLS matrix $𝑿^{\prime}𝑷 _ {a}𝑿 \gt 0$ ($\ell _ {a} \ge k$ and $\mathop{\mathrm{rank}}\nolimits(𝑷 _ {a}𝑿) = k$): Form the $(\ell _ {b} + k) \times (\ell _ {b} + k)$ symmetric block matrix $𝑩 := \bigl[\substack{𝑹^{\prime}𝑹\cr \widehat{𝑿}^{\prime}𝑹}\mkern4mu \substack{𝑹^{\prime}\widehat{𝑿}\cr \widehat{𝑿}^{\prime}\widehat{𝑿}}\bigr]$. Since $𝒁^{\prime}𝒁 \gt 0$, $𝑹^{\prime}𝑹 = 𝒁 _ {b}^{\prime}𝑴 _ {a}𝒁 _ {b} \gt 0$, and the Schur complement of $𝑹^{\prime}𝑹$ in $𝑩$ is $\widehat{𝑿}^{\prime}\widehat{𝑿} - \widehat{𝑿}^{\prime}𝑷 _ {𝑹}\widehat{𝑿} = 𝑿^{\prime}(𝑷 - 𝑷 _ {𝑹})𝑿 = 𝑿^{\prime}𝑷 _ {a}𝑿 \gt 0$ (`Result (A.6 partitioned matrix inverse)`; Horn and Johnson (2012, Section 0.8.5))! Therefore $𝑩 \gt 0$, which forces the *opposite* Schur complement $𝑹^{\prime}𝑹 - 𝑹^{\prime}\widehat{𝑿}(\widehat{𝑿}^{\prime}\widehat{𝑿})^{-1}\widehat{𝑿}^{\prime}𝑹 \gt 0$ to be strictly positive definite as well! This immediately proves $C^{\ast} = N \ge 0$ in every finite sample. By contrast, in $C = S - S _ {a}$ with separate variance denominators $\widehat{\sigma}^{2}$ and $\widetilde{\sigma}^{2}$, because neither 2SLS estimator minimizes the residual sum of squares, $\widetilde{\sigma}^{2} \lt \widehat{\sigma}^{2}$ can occur in finite samples and make $C \lt 0$ unless the common denominator $\widehat{\sigma}^{2}$ ($C^{\ast} = N$) is used (Hayashi (2000, Section 3.6); Eichenbaum, Hansen, and Singleton (1988, Appendix C) gives the heteroskedasticity-robust $\text{difference-in-}J$ GMM counterpart).

**Note.** Section 12.32 Subset OverIdentification Tests. Source passage: Ch_12/Ch_12.md, lines 2285-2327; manuscript p. 379-380.

**Note (references).** (1) Eichenbaum, Martin S., Lars Peter Hansen, and Kenneth J. Singleton (1988): “A time series analysis of representative agent models of consumption and leisure choice under uncertainty,” *The Quarterly Journal of Economics*, 103, 51-78. · [DOI 10.2307/1882642](https://doi.org/10.2307/1882642) (2) Eichenbaum, Martin S., Lars Peter Hansen, and Kenneth J. Singleton (1988): “A time series analysis of representative agent models of consumption and leisure choice,” *The Quarterly Journal of Economics*, 103, 51-78. · [DOI 10.2307/1882642](https://doi.org/10.2307/1882642) (3) Hayashi, Fumio (2000): *Econometrics*, Princeton University Press. · [ISBN 0-691-01018-8](https://press.princeton.edu/books/hardcover/9780691010182/econometrics) (4) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (5) Newey, Whitney K. (1985): “Generalized method of moments specification testing,” *Journal of Econometrics*, 29, 229-256. · [DOI 10.1016/0304-4076(85)90154-x](https://doi.org/10.1016/0304-4076%2885%2990154-x)
