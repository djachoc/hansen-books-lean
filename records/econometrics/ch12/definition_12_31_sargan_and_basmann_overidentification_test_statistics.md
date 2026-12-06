[Econometrics: records](../README.md) / [`ch12`](README.md)

### Definition (12.31 Sargan and Basmann overidentification test statistics)

**Depends on:** Definition (12.12 projection-matrix and fitted-value representations of 2SLS), Definition (12.31 overidentification restriction)

**Statement.**
For a general overidentification test the null and alternative hypotheses are $ℍ _ {0}: 𝔼[Z e]=0$ against $ℍ _ {1}: 𝔼[Z e] \neq 0$. We will also add the conditional homoskedasticity assumption

$$
    𝔼\left[e^{2} \mid Z\right]=\sigma^{2} . \qquad (12.65)
$$

To avoid (12.65) it is best to take a GMM approach which we defer until Chapter 13.

To implement a test of $ℍ _ {0}$ consider a linear regression of the error $e$ on the instruments $Z$

$$
    e=Z^{\prime} \alpha+\nu \qquad (12.66)
$$

with $\alpha=\left(𝔼\left[Z Z^{\prime}\right]\right)^{-1} 𝔼[Z e]$. We can rewrite $ℍ _ {0}$ as $\alpha=0$. While $e$ is not observed we can replace it with the 2SLS residual $\widehat{e} _ {i}$ and estimate $\alpha$ by least squares regression, e.g. $\widehat{\alpha}=\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} \widehat{𝒆}$. Sargan (1958) proposed testing $ℍ _ {0}$ via a score test, which equals

$$
    S=\widehat{\alpha}^{\prime}(\widehat{\mathop{\mathrm{var}}\nolimits}[\widehat{\alpha}])^{-} \widehat{\alpha}=\frac{\widehat{𝒆}^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} \widehat{𝒆}}{\widehat{\sigma}^{2}} . \qquad (12.67)
$$

where $\widehat{\sigma}^{2}=\frac{1}{n} \widehat{𝒆}^{\prime} \widehat{𝒆}$. Basmann (1960) independently proposed a Wald statistic for $ℍ _ {0}$, which is $S$ with $\widehat{\sigma}^{2}$ replaced with $\widetilde{\sigma}^{2}=n^{-1} \widehat{\boldsymbol{\nu}}^{\prime} \widehat{\boldsymbol{\nu}}$ where $\widehat{\boldsymbol{\nu}}=\widehat{𝒆}-𝒁 \widehat{\alpha}$. By the equivalence of homoskedastic score and Wald tests (see Section 9.16) Basmann's statistic is a monotonic function of Sargan's statistic and hence they yield equivalent tests. Sargan's version is more typically reported.

The Sargan test rejects $ℍ _ {0}$ in favor of $ℍ _ {1}$ if $S\gt c$ for some critical value $c$. An asymptotic test sets $c$ as the $1-\alpha$ quantile of the $\chi _ {\ell-k}^{2}$ distribution. This is justified by the asymptotic null distribution of $S$ which we now derive.

**Note (addendum).** Mathematical completion: Two algebraic identities clarify (12.67) and the exact monotonic equivalence with Basmann's (1960) statistic: (1) *Why* $(\widehat{\mathop{\mathrm{var}}\nolimits}[\widehat{\alpha}])^{-}$ *requires a generalized inverse*: Because the 2SLS normal equations enforce $\widehat{𝑿}^{\prime}\widehat{𝒆} = 𝑿^{\prime}𝑷 _ {𝒁}𝒁\widehat{\alpha} = 𝑿^{\prime}𝒁\widehat{\alpha} = 0$, $\widehat{\alpha} = (𝒁^{\prime}𝒁)^{-1}𝒁^{\prime}(𝑰 _ {n} - 𝑿(𝑿^{\prime}𝑷 _ {𝒁}𝑿)^{-1}𝑿^{\prime}𝑷 _ {𝒁})𝒆$ has conditional homoskedastic asymptotic variance estimator $\widehat{𝑽} _ {\widehat{\alpha}} := \widehat{\sigma}^{2}(𝒁^{\prime}𝒁)^{-1}𝒁^{\prime}(𝑰 _ {n} - 𝑷 _ {\widehat{𝑿}})𝒁(𝒁^{\prime}𝒁)^{-1}$ (where $𝑷 _ {\widehat{𝑿}} := \widehat{𝑿}(\widehat{𝑿}^{\prime}\widehat{𝑿})^{-1}\widehat{𝑿}^{\prime} \le 𝑷 _ {𝒁}$), which has *deficient rank* $\ell - k \lt \ell$! Choosing the reflexive generalized inverse $\widehat{𝑽} _ {\widehat{\alpha}}^{-} := \widehat{\sigma}^{-2}(𝒁^{\prime}𝒁)$ (verify $\widehat{𝑽} _ {\widehat{\alpha}}\widehat{𝑽} _ {\widehat{\alpha}}^{-}\widehat{𝑽} _ {\widehat{\alpha}} = \widehat{𝑽} _ {\widehat{\alpha}}$ since $(𝑰 _ {n} - 𝑷 _ {\widehat{𝑿}})𝑷 _ {𝒁}(𝑰 _ {n} - 𝑷 _ {\widehat{𝑿}}) = 𝑷 _ {𝒁} - 𝑷 _ {\widehat{𝑿}}$!) or the Moore–Penrose pseudoinverse (`Definition (A.6 Moore-Penrose generalized inverse)`) evaluates $\widehat{\alpha}^{\prime}\widehat{𝑽} _ {\widehat{\alpha}}^{-}\widehat{\alpha} = \widehat{𝒆}^{\prime}𝑷 _ {𝒁}\widehat{𝒆}/\widehat{\sigma}^{2} = S$ in (12.67) (which also equals $n R _ {\widehat{e} \mid Z}^{2}$, $n$ times the uncentered $R^{2}$ from regressing $\widehat{𝒆}$ on $𝒁$, Sargan (1958, Section 5)). (2) *Exact monotonic formula for Basmann's statistic*: Since $\widehat{\boldsymbol{\nu}} = (𝑰 _ {n} - 𝑷 _ {𝒁})\widehat{𝒆}$, orthogonality gives $\widehat{\boldsymbol{\nu}}^{\prime}\widehat{\boldsymbol{\nu}} = \widehat{𝒆}^{\prime}\widehat{𝒆} - \widehat{𝒆}^{\prime}𝑷 _ {𝒁}\widehat{𝒆} = n\widehat{\sigma}^{2}(1 - S/n)$, so on $\lbrace\widehat{\boldsymbol{\nu}} \neq 0\rbrace$ ($0 \le S \lt n$) we have $\widetilde{\sigma}^{2} = \widehat{\sigma}^{2}(1 - S/n)$ and Basmann's statistic is $B := \frac{\widehat{𝒆}^{\prime}𝑷 _ {𝒁}\widehat{𝒆}}{\widetilde{\sigma}^{2}} = \frac{S}{1 - S/n}$ (or Basmann's degrees-of-freedom-adjusted version $B _ {\mathrm{df}} := \frac{(n - \ell)S}{n - S}$), where $s \mapsto \frac{s}{1 - s/n}$ is strictly increasing on $[0, n)$.

**Note.** Defines Sargan's (1958) homoskedastic score statistic $S = \widehat{𝒆}'𝒁(𝒁'𝒁)^{-1}𝒁'\widehat{𝒆} / \widehat{\sigma}^2$ in (12.67) and Basmann's (1960) monotonically equivalent Wald version. Section 12.31 OverIdentification Tests. Source passage: Ch_12/Ch_12.md, lines 2219-2241; manuscript p. 377.

**Note (references).** (1) Basmann, Robert L. (1960): “On finite sample distributions of generalized classical linear identifiability test statistics,” *Journal of the American Statistical Association*, 55, 650-659. · [DOI 10.1080/01621459.1960.10483365](https://doi.org/10.1080/01621459.1960.10483365) (2) Sargan, J. Dennis (1958): “The estimation of economic relationships using instrumental variables,” *Econometrica, 2*6, 393-415. · [DOI 10.2307/1907619](https://doi.org/10.2307/1907619)
