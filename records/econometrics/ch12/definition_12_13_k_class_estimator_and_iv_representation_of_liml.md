[Econometrics: records](../README.md) / [`ch12`](README.md)

### Definition (12.13 k-class estimator and IV representation of LIML)

**Depends on:** Definition (12.12 projection-matrix and fitted-value representations of 2SLS), Definition (12.13 limited information maximum likelihood estimator)

**Statement.**
The estimator (12.37) with arbitrary $\kappa$ is known as a **k-class estimator** of $\beta$. While the LIML estimator obtains by setting $\kappa=\widehat{\kappa}$, the least squares estimator is obtained by setting $\kappa=0$ and 2SLS is obtained by setting $\kappa=1$. It is worth observing that the LIML solution satisfies $\widehat{\kappa} \geq 1$.

When the model is just-identified the LIML estimator is identical to the IV and 2SLS estimators. They are only different in the over-identified setting. (One corollary is that under just-identification and normal errors the IV estimator is MLE.)

For inference it is useful to observe that (12.37) shows that $\widehat{\beta} _ {\text {liml }}$ can be written as an IV estimator

$$
    \widehat{\beta} _ {\mathrm{liml}}=\left(\widetilde{𝑿}^{\prime} 𝑿\right)^{-1}\left(\widetilde{𝑿}^{\prime} 𝒀 _ {1}\right)
$$

using the instrument

$$
    \widetilde{𝑿}=\left(𝑰 _ {n}-\widehat{\kappa} 𝑴 _ {𝒁}\right) 𝑿=\binom{𝑿 _ {1}}{𝑿 _ {2}-\widehat{\kappa} \widehat{𝑼} _ {2}}
$$

where $\widehat{𝑼} _ {2}=𝑴 _ {𝒁} 𝑿 _ {2}$ are the reduced-form residuals from the multivariate regression of the endogenous regressors $Y _ {2}$ on the instruments $Z$. Expressing LIML using this IV formula is useful for variance estimation.

**Referenced equations:**

$$
    \widehat{\beta} _ {\text {liml }}=\left(𝑿^{\prime}\left(𝑰 _ {n}-\widehat{\kappa} 𝑴 _ {𝒁}\right) 𝑿\right)^{-1}\left(𝑿^{\prime}\left(𝑰 _ {n}-\widehat{\kappa} 𝑴 _ {𝒁}\right) 𝒀 _ {1}\right) . \qquad (12.37)
$$

**Note (addendum).** Mathematical completion: Four algebraic facts asserted in this definition admit short, exact proofs under $𝒁^{\prime}𝒁 \gt 0$ and $\overrightarrow{𝒀}^{\prime}𝑴 _ {𝒁}\overrightarrow{𝒀} \gt 0$ (Theil (1958, Section 6.2); Nagar (1959, Section 2)): (1) *Special cases*: Since $𝑰 _ {n} - \kappa 𝑴 _ {𝒁} = 𝑷 _ {𝒁} + (1 - \kappa)𝑴 _ {𝒁}$, setting $\kappa = 0$ gives $𝑰 _ {n}$ (OLS) and setting $\kappa = 1$ gives $𝑷 _ {𝒁}$ (2SLS in (12.31)). (2) *Proof that* $\widehat{\kappa} \ge 1$: Because $\mathop{\mathrm{col}}\nolimits(𝒁 _ {1}) \subseteq \mathop{\mathrm{col}}\nolimits(𝒁)$, we have $𝑴 _ {1} - 𝑴 _ {𝒁} = 𝑷 _ {𝒁} - 𝑷 _ {1} = 𝑷 _ {2} \ge 0$ (symmetric idempotent, hence positive semidefinite); thus for every ${\gamma \neq 0}$, $\gamma^{\prime}\overrightarrow{𝒀}^{\prime}𝑴 _ {1}\overrightarrow{𝒀}\gamma - \gamma^{\prime}\overrightarrow{𝒀}^{\prime}𝑴 _ {𝒁}\overrightarrow{𝒀}\gamma = \Vert 𝑷 _ {2}\overrightarrow{𝒀}\gamma\Vert^{2} \ge 0$, dividing by $\gamma^{\prime}\overrightarrow{𝒀}^{\prime}𝑴 _ {𝒁}\overrightarrow{𝒀}\gamma \gt 0$ gives $\widehat{\kappa} \ge 1$. (3) *Proof that* $\widehat{\kappa} = 1$ *and* $\widehat{\beta} _ {\mathrm{liml}} = \widehat{\beta} _ {2\mathrm{sls}} = \widehat{\beta} _ {\mathrm{iv}}$ *under just-identification* $\ell _ {2} = k _ {2}$: Let $\widetilde{𝒁} _ {2} := 𝑴 _ {1}𝒁 _ {2} \in ℝ^{n \times \ell _ {2}}$. The matrix $\widetilde{𝒁} _ {2}^{\prime}\overrightarrow{𝒀} \in ℝ^{\ell _ {2} \times (k _ {2} + 1)}$ maps $ℝ^{k _ {2} + 1} \to ℝ^{k _ {2}}$ when $\ell _ {2} = k _ {2}$, so by rank-nullity $\dim\ker(\widetilde{𝒁} _ {2}^{\prime}\overrightarrow{𝒀}) \ge (k _ {2} + 1) - k _ {2} = 1$; any non-zero $\widehat{\gamma} \in \ker(\widetilde{𝒁} _ {2}^{\prime}\overrightarrow{𝒀})$ satisfies $𝑷 _ {2}\overrightarrow{𝒀}\widehat{\gamma} = \widetilde{𝒁} _ {2}(\widetilde{𝒁} _ {2}^{\prime}\widetilde{𝒁} _ {2})^{-1}\widetilde{𝒁} _ {2}^{\prime}\overrightarrow{𝒀}\widehat{\gamma} = 0$, attaining the lower bound $\widehat{\kappa} = 1$ and reducing (12.37) to 2SLS/IV! (4) *Conformability of* $\widetilde{𝑿}$: In the stacked $n \times k$ design-matrix notation $𝑿 = [𝑿 _ {1}, 𝑿 _ {2}]$, read the column-block display horizontally as $\widetilde{𝑿} = (𝑰 _ {n} - \widehat{\kappa}𝑴 _ {𝒁})[𝑿 _ {1}, 𝑿 _ {2}] = [𝑿 _ {1}, 𝑿 _ {2} - \widehat{\kappa}\widehat{𝑼} _ {2}]$ (using $𝑴 _ {𝒁}𝑿 _ {1} = 𝑴 _ {𝒁}𝒁 _ {1} = 0$), while per observation $i$ the $k \times 1$ column vector is $\widetilde{X} _ {i} = (X _ {1i}^{\prime}, (X _ {2i} - \widehat{\kappa}\widehat{u} _ {2i})^{\prime})^{\prime}$; symmetry of $𝑰 _ {n} - \widehat{\kappa}𝑴 _ {𝒁}$ ensures $\widetilde{𝑿}^{\prime}𝑿 = 𝑿^{\prime}\widetilde{𝑿}$.

**Note.** Defines the k-class estimator family (nesting OLS at $\kappa = 0$, 2SLS at $\kappa = 1$, and LIML at $\kappa = \widehat{\kappa} \geq 1$) and rewrites LIML as an IV estimator with instrument $\widetilde{𝑿} = (𝑰 _ n - \widehat{\kappa}𝑴 _ {𝒁})𝑿$. Section 12.13 Limited Information Maximum Likelihood. Source passage: Ch_12/Ch_12.md, lines 847-863; manuscript p. 348-349.

**Note (references).** (1) Nagar, A. L. (1959): “The bias and moment matrix of the general k-class estimators of the parameters in simultaneous equations,” *Econometrica*, 27, 575-595. · [DOI 10.2307/1909352](https://doi.org/10.2307/1909352) (2) Theil, Henri (1958): *Economic Forecasts and Policy*, North-Holland. · No DOI, ISBN or JSTOR identifier found.
