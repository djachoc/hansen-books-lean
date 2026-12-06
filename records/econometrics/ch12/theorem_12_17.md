[Econometrics: records](../README.md) / [`ch12`](README.md)

### Theorem 12.17

**Depends on:** Assumption 12.2, Definition (12.31 Sargan and Basmann overidentification test statistics), Theorem 12.16, Definition (12.32 Newey and difference-in-Sargan subset overidentification statistics)

**Regime.** deterministic algebra for N = C*; i.i.d. with conditional homoskedasticity E[e^2 &#124; Z] = sigma^2 under H_0: E[Ze] = 0 (with ell_a >= k) for chi^2\_{ell_b} limits; inherited: Assumption 12.2

**Delivers.** exact algebraic identity N = C* and asymptotic null convergence N ->\_d chi^2\_{ell_b} and C ->\_d chi^2\_{ell_b}

**Statement.**
**Theorem 12.17** Algebraically, $N=C^{\ast}$. Under Assumption 12.2 and $𝔼\left[e^{2} \mid Z\right]=$ $\sigma^{2}$, as $n \rightarrow \infty, N \xrightarrow[d]{ } \chi _ {\ell _ {b}}^{2}$ and $C \xrightarrow[d]{ } \chi _ {\ell _ {b}}^{2}$. Thus the tests "Reject $ℍ _ {0}$ if $N\gt c$ " and "Reject $ℍ _ {0}$ if $C\gt c$ " are asymptotically equivalent and have asymptotic size $\alpha$.

**Proof.**
We now prove the results in Theorem 12.17.

We first show that $N=C^{\ast}$. Define $𝑷 _ {a}=𝒁 _ {a}\left(𝒁 _ {a}^{\prime} 𝒁 _ {a}\right)^{-1} 𝒁 _ {a}^{\prime}$ and $𝑷 _ {𝑹}=𝑹\left(𝑹^{\prime} 𝑹\right)^{-1} 𝑹^{\prime}$. Since $\left[𝒁 _ {a}, 𝑹\right]$ span $𝒁$ we find $𝑷=𝑷 _ {𝑹}+𝑷 _ {a}$ and $𝑷 _ {𝑹} 𝑷 _ {a}=0$. It will be useful to note that

$$
    \begin{gathered}
    𝑷 _ {𝑹} \widehat{𝑿}=𝑷 _ {𝑹} 𝑷 𝑿=𝑷 _ {𝑹} 𝑿 \cr
    \widehat{𝑿}^{\prime} \widehat{𝑿}-\widehat{𝑿}^{\prime} 𝑷 _ {𝑹} \widehat{𝑿}=𝑿^{\prime}\left(𝑷-𝑷 _ {𝑹}\right) 𝑿=𝑿^{\prime} 𝑷 _ {a} 𝑿 .
    \end{gathered}
$$

The fact that $𝑿^{\prime} 𝑷 \widehat{𝒆}=\widehat{𝑿}^{\prime} \widehat{𝒆}=0$ implies $𝑿^{\prime} 𝑷 _ {𝑹} \widehat{𝒆}=-𝑿^{\prime} 𝑷 _ {a} \widehat{𝒆}$. Finally, since $𝒀=𝑿 \widehat{\beta}+\widehat{𝒆}$,

$$
    \widetilde{𝒆}=\left(𝑰 _ {n}-𝑿\left(𝑿^{\prime} 𝑷 _ {a} 𝑿\right)^{-1} 𝑿^{\prime} 𝑷 _ {a}\right) \widehat{𝒆}
$$

so

$$
    \widetilde{𝒆}^{\prime} 𝑷 _ {a} \widetilde{𝒆}=\widehat{𝒆}^{\prime}\left(𝑷 _ {a}-𝑷 _ {a} 𝑿\left(𝑿^{\prime} 𝑷 _ {a} 𝑿\right)^{-1} 𝑿^{\prime} 𝑷 _ {a}\right) \widehat{𝒆} .
$$

Applying the Woodbury matrix equality to the definition of $N$ and the above algebraic relationships,

$$
    \begin{aligned}
    N & =\frac{\widehat{𝒆}^{\prime} 𝑷 _ {𝑹} \widehat{𝒆}+\widehat{𝒆}^{\prime} 𝑷 _ {𝑹} \widehat{𝑿}\left(\widehat{𝑿}^{\prime} \widehat{𝑿}-\widehat{𝑿}^{\prime} 𝑷 _ {𝑹} \widehat{𝑿}\right)^{-1} \widehat{𝑿}^{\prime} 𝑷 _ {𝑹} \widehat{𝒆}}{\widehat{\sigma}^{2}} \cr
    & =\frac{\widehat{𝒆}^{\prime} 𝑷 \widehat{𝒆}-\widehat{𝒆}^{\prime} 𝑷 _ {a} \widehat{𝒆}+\widehat{𝒆}^{\prime} 𝑷 _ {a} 𝑿\left(𝑿^{\prime} 𝑷 _ {a} 𝑿\right)^{-1} 𝑿^{\prime} 𝑷 _ {a} \widehat{𝒆}}{\widehat{\sigma}^{2}} \cr
    & =\frac{\widehat{𝒆}^{\prime} 𝑷 \widehat{𝒆}-\widetilde{𝒆}^{\prime} 𝑷 _ {a} \widetilde{𝒆}}{\widehat{\sigma}^{2}} \cr
    & =C^{\ast}
    \end{aligned}
$$

as claimed.

We next establish the asymptotic distribution. Since $𝒁 _ {a}$ is a subset of $𝒁, 𝑷 𝑴 _ {a}=𝑴 _ {a} 𝑷$, thus $𝑷 𝑹=𝑹$ and $𝑹^{\prime} 𝑿=𝑹^{\prime} \widehat{𝑿}$. Consequently

$$
    \begin{aligned}
    \frac{1}{\sqrt{n}} 𝑹^{\prime} \widehat{𝒆} & =\frac{1}{\sqrt{n}} 𝑹^{\prime}(𝒀-𝑿 \widehat{\boldsymbol{\beta}}) \cr
    & =\frac{1}{\sqrt{n}} 𝑹^{\prime}\left(𝑰 _ {n}-𝑿\left(\widehat{𝑿}^{\prime} \widehat{𝑿}\right)^{-1} \widehat{𝑿}^{\prime}\right) 𝒆 \cr
    & =\frac{1}{\sqrt{n}} 𝑹^{\prime}\left(𝑰 _ {n}-\widehat{𝑿}\left(\widehat{𝑿}^{\prime} \widehat{𝑿}\right)^{-1} \widehat{𝑿}^{\prime}\right) 𝒆 \cr
    & \xrightarrow[d]{ } \mathrm{N}\left(0, 𝑽 _ {2}\right)
    \end{aligned}
$$

where

$$
    𝑽 _ {2}=\mathop{\mathrm{plim}}\nolimits _ {n \rightarrow \infty}\left(\frac{1}{n} 𝑹^{\prime} 𝑹-\frac{1}{n} 𝑹^{\prime} \widehat{𝑿}\left(\frac{1}{n} \widehat{𝑿}^{\prime} \widehat{𝑿}\right)^{-1} \frac{1}{n} \widehat{𝑿}^{\prime} 𝑹\right) .
$$

It follows that $N=C^{\ast} \xrightarrow[d]{ } \chi _ {\ell _ {b}}^{2}$ as claimed. Since $C=C^{\ast}+o _ {p}(1)$ it has the same limiting distribution.

**Note (printed slip).** In the second part of the proof, the display for $n^{-1/2}𝑹'\widehat{𝒆}$ prints $\mathrm{N}(0, 𝑽 _ 2)$ without the variance factor $\sigma^2$; read $\mathrm{N}(0, \sigma^2 𝑽 _ 2)$ (the factor $\sigma^2$ cancels with $\widehat{\sigma}^2$ in the denominator of $N$).

**Note (addendum).** Mathematical completion: **Critical omitted subset-identification hypothesis**: In addition to `Assumption 12.2` and $𝔼[e^{2} \mid Z] = \sigma^{2}$, `Theorem 12.17` requires **full-rank relevance of the maintained instrument subset $Z _ {a}$**, namely $\mathop{\mathrm{rank}}\nolimits(𝔼[Z _ {a}X^{\prime}]) = k$ (requiring $\ell _ {a} \ge k$; `Assumption 12.2` only assumes $\mathop{\mathrm{rank}}\nolimits(𝔼[ZX^{\prime}]) = k$ for the full vector $Z$)! Counterexample if $\mathop{\mathrm{rank}}\nolimits(𝔼[Z _ {a}X^{\prime}]) = k$ is omitted: take $k = 1, \ell _ {a} = 2, \ell _ {b} = 1$, orthonormal $Z = (Z _ {a1}, Z _ {a2}, Z _ {b})^{\prime}$ with $𝔼[ZZ^{\prime}] = 𝑰 _ {3}$, $𝔼[Z _ {a}X] = (0, 0)^{\prime}$, and $𝔼[Z _ {b}X] = 1$; then `Assumption 12.2` holds ($\mathop{\mathrm{rank}}\nolimits(𝔼[ZX]) = 1$), yet $𝑹 = 𝒁 _ {b}$, $\mathop{\mathrm{plim}}\nolimits n^{-1}𝑹^{\prime}𝑹 = 1$, $\mathop{\mathrm{plim}}\nolimits n^{-1}𝑹^{\prime}\widehat{𝑿} = 1$, and $\mathop{\mathrm{plim}}\nolimits n^{-1}\widehat{𝑿}^{\prime}\widehat{𝑿} = 1$, making $𝑽 _ {2} = 1 - 1\cdot 1^{-1}\cdot 1 = 0$ identically singular and $\widetilde{\beta} _ {2\mathrm{sls}}$ unidentified! Complete verification under $\mathop{\mathrm{rank}}\nolimits(𝔼[Z _ {a}X^{\prime}]) = k$ and $\ell _ {b} \ge 1$: (1) *Exact algebraic steps for* $N = C^{\ast}$ (requiring sample $𝒁^{\prime}𝒁 \gt 0$, $𝑿^{\prime}𝑷 _ {a}𝑿 \gt 0$, and $\widehat{\sigma}^{2} \gt 0$): Applying `Result (A.6 Woodbury matrix identity)` $(𝑨 - 𝑼𝑫^{-1}𝑽)^{-1} = 𝑨^{-1} + 𝑨^{-1}𝑼(𝑫 - 𝑽𝑨^{-1}𝑼)^{-1}𝑽𝑨^{-1}$ to $𝑨 = 𝑹^{\prime}𝑹$, $𝑼 = 𝑹^{\prime}\widehat{𝑿}$, $𝑫 = \widehat{𝑿}^{\prime}\widehat{𝑿}$, $𝑽 = \widehat{𝑿}^{\prime}𝑹$ yields the first line of the display for $N$. Next, using $𝑷 _ {𝑹}\widehat{𝑿} = 𝑷 _ {𝑹}𝑿$ and $𝑿^{\prime}(𝑷 _ {a} + 𝑷 _ {𝑹})\widehat{𝒆} = 𝑿^{\prime}𝑷\widehat{𝒆} = 0 \implies 𝑿^{\prime}𝑷 _ {𝑹}\widehat{𝒆} = -𝑿^{\prime}𝑷 _ {a}\widehat{𝒆}$, together with $\widetilde{𝒆} = 𝒀 - 𝑿(𝑿^{\prime}𝑷 _ {a}𝑿)^{-1}𝑿^{\prime}𝑷 _ {a}(𝑿\widehat{\beta} + \widehat{𝒆}) = (𝑰 _ {n} - 𝑿(𝑿^{\prime}𝑷 _ {a}𝑿)^{-1}𝑿^{\prime}𝑷 _ {a})\widehat{𝒆}$, every step of $N = C^{\ast}$ holds identically. (2) *Proof that* $𝑽 _ {2} \gt 0$, $N \xrightarrow{d} \chi _ {\ell _ {b}}^{2}$*, and* $C = C^{\ast} + o _ {p}(1)$: Orthonormalize without loss of generality so $𝔼[Z _ {a}Z _ {a}^{\prime}] = 𝑰 _ {\ell _ {a}}$, $𝔼[\widetilde{Z} _ {b}\widetilde{Z} _ {b}^{\prime}] = 𝑰 _ {\ell _ {b}}$, and $𝔼[Z _ {a}\widetilde{Z} _ {b}^{\prime}] = 0$, with $𝑸 _ {a} := 𝔼[Z _ {a}X^{\prime}]$ ($\mathop{\mathrm{rank}}\nolimits(𝑸 _ {a}) = k \implies 𝑸 _ {a}^{\prime}𝑸 _ {a} \gt 0$) and $𝑸 _ {b} := 𝔼[\widetilde{Z} _ {b}X^{\prime}]$. By `Result (A.6 Woodbury matrix identity)`, $𝑽 _ {2} = 𝑰 _ {\ell _ {b}} - 𝑸 _ {b}(𝑸 _ {a}^{\prime}𝑸 _ {a} + 𝑸 _ {b}^{\prime}𝑸 _ {b})^{-1}𝑸 _ {b}^{\prime} = \big(𝑰 _ {\ell _ {b}} + 𝑸 _ {b}(𝑸 _ {a}^{\prime}𝑸 _ {a})^{-1}𝑸 _ {b}^{\prime}\big)^{-1} \gt 0$! Under $ℍ _ {0}$ and $𝔼[e^{2} \mid Z] = \sigma^{2} \gt 0$, $n^{-1/2}𝑹^{\prime}\widehat{𝒆} = (𝑰 _ {\ell _ {b}}, -𝑸 _ {b}(𝑸^{\prime}𝑸)^{-1}𝑸^{\prime})n^{-1/2}(\widetilde{𝒁} _ {b}, 𝒁)^{\prime}𝒆 + o _ {p}(1) \xrightarrow{d} \mathrm{N}(0, \sigma^{2}𝑽 _ {2})$ (Newey (1985, Proposition 2)), so $N = C^{\ast} \xrightarrow{d} \chi _ {\ell _ {b}}^{2}$ (`Theorem 5.3`). Finally, under $\mathop{\mathrm{rank}}\nolimits(𝑸 _ {a}) = k$ and $ℍ _ {0}$, `Theorem 12.1` and `Theorem 12.3` applied to $Z _ {a}$ give $\widetilde{\beta} _ {2\mathrm{sls}} \xrightarrow{p} \beta$ and $\widetilde{\sigma}^{2} \xrightarrow{p} \sigma^{2}$, while $S _ {a} = O _ {p}(1)$ (`Theorem 12.16` if $\ell _ {a} \gt k$, or $S _ {a} \equiv 0$ if $\ell _ {a} = k$), so $C - C^{\ast} = S _ {a}(\widetilde{\sigma}^{2}/\widehat{\sigma}^{2} - 1) = O _ {p}(1)\cdot o _ {p}(1) = o _ {p}(1)$.

**Note.** The two-part proof (Woodbury matrix identity for $N = C^\ast$ followed by the asymptotic distribution) appears at the end of Section 12.32. Section 12.32 Subset OverIdentification Tests. Source passage: Ch_12/Ch_12.md, lines 2329-2329; proof lines 2337-2390; manuscript p. 380.

**Note (references).** (1) Newey, Whitney K. (1985): “Generalized method of moments specification testing,” *Journal of Econometrics*, 29, 229-256. · [DOI 10.1016/0304-4076(85)90154-x](https://doi.org/10.1016/0304-4076%2885%2990154-x)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/EndogeneityAndOveridentification.lean#L3562-L5063)
