[Econometrics: records](../README.md) / [`ch13`](README.md)

### Definition (13.12 GMM covariance matrix estimators and standard errors)

**Depends on:** Definition 13.1, Definition (13.6 one-step GMM estimator), Definition (13.10 two-step GMM and weight matrix estimators), Definition (13.11 iterated GMM estimator)

**Statement.**
An estimator of the asymptotic variance of $\widehat{\beta} _ {\text {gmm }}$ can be obtained by replacing the matrices in the asymptotic variance formula by consistent estimators.

For the one-step or two-step GMM estimator the covariance matrix estimator is

$$
    \widehat{𝑽} _ {\beta}=\left(\widehat{𝑸}^{\prime} \widehat{𝑾} \widehat{𝑸}\right)^{-1}\left(\widehat{𝑸}^{\prime} \widehat{𝑾} \widehat{\Omega} \widehat{𝑾} \widehat{𝑸}\right)\left(\widehat{𝑸}^{\prime} \widehat{𝑾} \widehat{𝑸}\right)^{-1} \qquad (13.10)
$$

where $\widehat{𝑸}=\frac{1}{n} \sum _ {i=1}^{n} Z _ {i} X _ {i}^{\prime}$. The weight matrix is constructed using either the uncentered estimator (13.8) or centered estimator (13.9) with the residuals $\widehat{e} _ {i}=Y _ {i}-X _ {i}^{\prime} \widehat{\beta} _ {\mathrm{gmm}}$.

For the efficient iterated GMM estimator the covariance matrix estimator is

$$
    \widehat{𝑽} _ {\beta}=\left(\widehat{𝑸}^{\prime} \widehat{\Omega}^{-1} \widehat{𝑸}\right)^{-1}=\left(\left(\frac{1}{n} 𝑿^{\prime} 𝒁\right) \widehat{\Omega}^{-1}\left(\frac{1}{n} 𝒁^{\prime} 𝑿\right)\right)^{-1} . \qquad (13.11)
$$

$\widehat{\Omega}$ can be computed using either the uncentered estimator (13.8) or centered estimator (13.9). Based on the asymptotic approximation the estimator (13.11) can be used as well for the two-step estimator but should use the final residuals $\widehat{e} _ {i}=Y _ {i}-X _ {i}^{\prime} \widehat{\beta} _ {\mathrm{gmm}}$.

Asymptotic standard errors are given by the square roots of the diagonal elements of $n^{-1} \widehat{𝑽} _ {\beta}$.

**Referenced equations:**

$$
    \widehat{\Omega}=\frac{1}{n} \sum _ {i=1}^{n} \tilde{g} _ {i} \tilde{g} _ {i}^{\prime} \qquad (13.8)
$$

$$
    \widehat{\Omega}^{\ast}=\frac{1}{n} \sum _ {i=1}^{n}\left(\widetilde{g} _ {i}-\bar{g} _ {n}\right)\left(\widetilde{g} _ {i}-\bar{g} _ {n}\right)^{\prime} . \qquad (13.9)
$$

**Note (printed slip).** After (13.10), the text states that 'The weight matrix is constructed using either the uncentered estimator (13.8) or centered estimator (13.9) with the residuals $\widehat{e} _ {i}=Y _ {i}-X _ {i}^{\prime}\widehat{\beta} _ {\mathrm{gmm}}$'; in (13.10) this describes the moment covariance estimator $\widehat{\Omega}$, whereas $\widehat{𝑾}$ is the estimation weight matrix.

**Note (addendum).** Mathematical completion: Both (13.10) and (13.11) are symmetric positive semidefinite whenever $\widehat{\Omega} \ge 0$ (or $\widehat{\Omega}^{\ast} \gt 0$ in (13.11)) and $\mathop{\mathrm{rank}}\nolimits(\widehat{𝑸}) = k$ with $\widehat{𝑾} \gt 0$ (and (13.10) is invariant to positive scalar rescaling of $\widehat{𝑾}$). Under `Assumption 12.2` and $c _ {n}\widehat{𝑾} \xrightarrow{p} 𝑾 \gt 0$, the `Theorem 13.7` bound applied to $\widehat{e} _ {i} = Y _ {i} - X _ {i}^{\prime}\widehat{\beta} _ {\mathrm{gmm}}$ gives $\widehat{\Omega} \xrightarrow{p} \Omega$ and $\widehat{\Omega}^{\ast} \xrightarrow{p} \Omega$, so (13.10) gives $\widehat{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$ by `Theorem 6.6`, while (13.11) converges to $(𝑸^{\prime}\Omega^{-1}𝑸)^{-1}$, which equals $𝑽 _ {\beta}$ only for efficient or iterated GMM ($𝑾 \propto \Omega^{-1}$) or when $\ell = k$. Moreover, the finite-sample ordering $0 \lt \widehat{\Omega}^{\ast} \le \widehat{\Omega}$ (`Definition (13.10 two-step GMM and weight matrix estimators)`) rigorously justifies the text's comparison of standard errors: in (13.10) for fixed $\widehat{𝑾}$, congruence preserves Loewner order so $\widehat{𝑽} _ {\beta}(\widehat{\Omega}^{\ast}) \le \widehat{𝑽} _ {\beta}(\widehat{\Omega})$; in (13.11), double Loewner inversion (`Theorem A.4`; Horn and Johnson (2012, Corollary 7.7.4)) gives $(\widehat{\Omega}^{\ast})^{-1} \ge \widehat{\Omega}^{-1} \gt 0 \implies \widehat{𝑸}^{\prime}(\widehat{\Omega}^{\ast})^{-1}\widehat{𝑸} \ge \widehat{𝑸}^{\prime}\widehat{\Omega}^{-1}\widehat{𝑸} \gt 0 \implies (\widehat{𝑸}^{\prime}(\widehat{\Omega}^{\ast})^{-1}\widehat{𝑸})^{-1} \le (\widehat{𝑸}^{\prime}\widehat{\Omega}^{-1}\widehat{𝑸})^{-1}$, whence every diagonal standard error is weakly smaller under centering (and $J^{\ast} = \frac{J}{1 - J/n} \ge J$).

**Note.** Section 13.12 Covariance Matrix Estimation. Source passage: Ch_13/Ch_13.md, lines 303-321; manuscript p. 421-422.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2
