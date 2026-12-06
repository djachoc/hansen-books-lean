[Econometrics: records](../README.md) / [`ch13`](README.md)

### Definition (13.8 efficient GMM estimator)

**Depends on:** Definition 13.1, Definition (13.5 overidentified linear IV moment model), Definition (13.7 linear GMM population matrices)

**Statement.**
When the GMM estimator $\widehat{\beta}$ is constructed with $𝑾=𝑾 _ {0}=\Omega^{-1}$ (or a weight matrix which is a consistent estimator of $𝑾 _ {0}$ ) we call it the **Efficient GMM** estimator:

$$
    \widehat{\beta} _ {\mathrm{gmm}}=\left(𝑿^{\prime} 𝒁 \Omega^{-1} 𝒁^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝒁 \Omega^{-1} 𝒁^{\prime} 𝒀\right) .
$$

**Note (addendum).** Mathematical completion: Existence of the population efficient weight matrix $𝑾 _ {0} = \Omega^{-1}$ requires strict positive definiteness $\Omega = 𝔼[ZZ^{\prime}e^{2}] \gt 0$ (`Assumption 12.2`, item 4), which rules out both collinear instruments and a.s. vanishing moment combinations $v^{\prime}Ze = 0$ ($v \ne 0$). By positive scale invariance of (13.6), any sequence of symmetric weight matrices $\widehat{𝑾}$ satisfying $c _ {n}\widehat{𝑾} \xrightarrow{p} c\Omega^{-1}$ for scalars $c _ {n} \gt 0$ and constant $c \gt 0$ (including $(n^{-1}𝒁^{\prime}𝒁)^{-1} \xrightarrow{p} \sigma^{2}\Omega^{-1}$ under conditional homoskedasticity in `Theorem 13.6`) defines an asymptotically equivalent efficient GMM estimator.

**Note.** Section 13.6 gives the general linear GMM formula (13.6) into which $𝑾 _ {0} = \Omega^{-1}$ (or a consistent estimator $\widehat{𝑾} \xrightarrow{p} \Omega^{-1}$) is substituted. Section 13.8 Efficient GMM. Source passage: Ch_13/Ch_13.md, lines 215-219; manuscript p. 419.
