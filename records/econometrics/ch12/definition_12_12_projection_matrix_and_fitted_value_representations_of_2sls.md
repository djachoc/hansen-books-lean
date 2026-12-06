[Econometrics: records](../README.md) / [`ch12`](README.md)

### Definition (12.12 projection-matrix and fitted-value representations of 2SLS)

**Depends on:** Definition (12.12 two-stage least squares estimator)

**Statement.**
There are several alternative representations of the 2SLS estimator which we now describe. First, defining the projection matrix

$$
    𝑷 _ {𝒁}=𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} \qquad (12.30)
$$

we can write the 2SLS estimator more compactly as

$$
    \widehat{\beta} _ {2 \mathrm{sls}}=\left(𝑿^{\prime} 𝑷 _ {𝒁} 𝑿\right)^{-1} 𝑿^{\prime} 𝑷 _ {𝒁} 𝒀 _ {1} . \qquad (12.31)
$$

This is useful for representation and derivations but is not useful for computation as the $n \times n$ matrix $𝑷 _ {𝒁}$ is too large to compute when $n$ is large.

Second, define the fitted values for $𝑿$ from the reduced form $\widehat{𝑿}=𝑷 _ {𝒁} 𝑿=𝒁 \widehat{\Gamma}$. Then the 2SLS estimator can be written as

$$
    \widehat{\beta} _ {2 \mathrm{sls}}=\left(\widehat{𝑿}^{\prime} 𝑿\right)^{-1} \widehat{𝑿}^{\prime} 𝒀 _ {1} .
$$

This is an IV estimator as defined in the previous section using $\widehat{X}$ as an instrument for $X$.

Third, because $𝑷 _ {𝒁}$ is idempotent we can also write the 2SLS estimator as

$$
    \widehat{\beta} _ {2 \mathrm{sls}}=\left(𝑿^{\prime} 𝑷 _ {𝒁} 𝑷 _ {𝒁} 𝑿\right)^{-1} 𝑿^{\prime} 𝑷 _ {𝒁} 𝒀 _ {1}=\left(\widehat{𝑿}^{\prime} \widehat{𝑿}\right)^{-1} \widehat{𝑿}^{\prime} 𝒀 _ {1}
$$

which is the least squares estimator obtained by regressing $Y _ {1}$ on the fitted values $\widehat{X}$.

This is the source of the "two-stage" name as it can be computed as follows.

- Regress $X$ on $Z$ to obtain the fitted $\widehat{X}: \widehat{\Gamma}=\left(𝒁^{\prime} 𝒁\right)^{-1}\left(𝒁^{\prime} 𝑿\right)$ and $\widehat{𝑿}=𝒁 \widehat{\Gamma}=𝑷 _ {𝒁} 𝑿$.
- Regress $Y _ {1}$ on $\widehat{X}: \widehat{\beta} _ {2 \text { sls }}=\left(\widehat{𝑿}^{\prime} \widehat{𝑿}\right)^{-1} \widehat{𝑿}^{\prime} 𝒀 _ {1}$.

It is useful to scrutinize the projection $\widehat{𝑿}$. Recall, $𝑿=\left[𝒁 _ {1}, 𝒀 _ {2}\right]$ and $𝒁=\left[𝒁 _ {1}, 𝒁 _ {2}\right]$. Notice $\widehat{𝑿} _ {1}=𝑷 _ {𝒁} 𝒁 _ {1}=$ $𝒁 _ {1}$ because $𝒁 _ {1}$ lies in the span of $𝒁$. Then $\widehat{𝑿}=\left[\widehat{𝑿} _ {1}, \widehat{𝒀} _ {2}\right]=\left[𝒁 _ {1}, \widehat{𝒀} _ {2}\right]$. This shows that in the second stage we regress $Y _ {1}$ on $Z _ {1}$ and $\widehat{Y} _ {2}$. This means that only the endogenous variables $Y _ {2}$ are replaced by their fitted values, $\widehat{Y} _ {2}=\widehat{\Gamma} _ {12}^{\prime} Z _ {1}+\widehat{\Gamma} _ {22}^{\prime} Z _ {2}$.

A fourth representation of 2SLS can be obtained using the FWL Theorem. The third representation and following discussion showed that 2SLS is obtained as least squares of $Y _ {1}$ on the fitted values $\left(Z _ {1}, \widehat{Y} _ {2}\right)$. Hence the coefficient $\widehat{\beta} _ {2}$ on the endogenous variables can be found by residual regression. Set $𝑷 _ {1}=$ $𝒁 _ {1}\left(𝒁 _ {1}^{\prime} 𝒁 _ {1}\right)^{-1} 𝒁 _ {1}^{\prime}$. Applying the FWL theorem we obtain

$$
    \begin{aligned}
    \widehat{\beta} _ {2} & =\left(\widehat{𝒀} _ {2}^{\prime}\left(𝑰 _ {n}-𝑷 _ {1}\right) \widehat{𝒀} _ {2}\right)^{-1}\left(\widehat{𝒀} _ {2}^{\prime}\left(𝑰 _ {n}-𝑷 _ {1}\right) 𝒀 _ {1}\right) \cr
    & =\left(𝒀 _ {2}^{\prime} 𝑷 _ {𝒁}\left(𝑰 _ {n}-𝑷 _ {1}\right) 𝑷 _ {𝒁} 𝒀 _ {2}\right)^{-1}\left(𝒀 _ {2}^{\prime} 𝑷 _ {𝒁}\left(𝑰 _ {n}-𝑷 _ {1}\right) 𝒀 _ {1}\right) \cr
    & =\left(𝒀 _ {2}^{\prime}\left(𝑷 _ {𝒁}-𝑷 _ {1}\right) 𝒀 _ {2}\right)^{-1}\left(𝒀 _ {2}^{\prime}\left(𝑷 _ {𝒁}-𝑷 _ {1}\right) 𝒀 _ {1}\right)
    \end{aligned}
$$

because $𝑷 _ {𝒁} 𝑷 _ {1}=𝑷 _ {1}$.

A fifth representation can be obtained by a further projection. The projection matrix $𝑷 _ {𝒁}$ can be replaced by the projection onto the pair $\left[𝒁 _ {1}, \widetilde{𝒁} _ {2}\right]$ where $\widetilde{𝒁} _ {2}=\left(𝑰 _ {n}-𝑷 _ {1}\right) 𝒁 _ {2}$ is $𝒁 _ {2}$ projected orthogonal to $𝒁 _ {1}$. Since $𝒁 _ {1}$ and $\widetilde{𝒁} _ {2}$ are orthogonal, $𝑷 _ {𝒁}=𝑷 _ {1}+𝑷 _ {2}$ where $𝑷 _ {2}=\widetilde{𝒁} _ {2}\left(\widetilde{𝒁} _ {2}^{\prime} \widetilde{𝒁} _ {2}\right)^{-1} \widetilde{𝒁} _ {2}^{\prime}$. Thus $𝑷 _ {𝒁}-𝑷 _ {1}=𝑷 _ {2}$ and

$$
    \begin{aligned}
    \widehat{\beta} _ {2} & =\left(𝒀 _ {2}^{\prime} 𝑷 _ {2} 𝒀 _ {2}\right)^{-1}\left(𝒀 _ {2}^{\prime} 𝑷 _ {2} 𝒀 _ {1}\right) \cr
    & =\left(𝒀 _ {2}^{\prime} \widetilde{𝒁} _ {2}\left(\widetilde{𝒁} _ {2}^{\prime} \widetilde{𝒁} _ {2}\right)^{-1} \widetilde{𝒁} _ {2}^{\prime} 𝒀 _ {2}\right)^{-1}\left(𝒀 _ {2}^{\prime} \widetilde{𝒁} _ {2}\left(\widetilde{𝒁} _ {2}^{\prime} \widetilde{𝒁} _ {2}\right)^{-1} \widetilde{𝒁} _ {2}^{\prime} 𝒀 _ {1}\right) . \qquad (12.32)
    \end{aligned}
$$

Given the 2SLS estimator we define the residual $\widehat{e} _ {i}=Y _ {1 i}-X _ {i}^{\prime} \widehat{\beta} _ {2 \text { sls }}$. When the model is overidentified the instruments and residuals are not orthogonal. That is, $𝒁^{\prime} \widehat{𝒆} \neq 0$. It does, however, satisfy

$$
    \begin{aligned}
    \widehat{𝑿}^{\prime} \widehat{𝒆} & =\widehat{\boldsymbol{\Gamma}}^{\prime} 𝒁^{\prime} \widehat{𝒆} \cr
    & =𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} \widehat{𝒆} \cr
    & =𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝒀 _ {1}-𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝑿 \widehat{\beta} _ {2 \mathrm{sls}}=0 .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Under $𝒁^{\prime}𝒁 \gt 0$ and $\mathop{\mathrm{rank}}\nolimits(𝒁^{\prime}𝑿) = k$, all four algebraic representations of $\widehat{\beta} _ {2\mathrm{sls}}$ follow rigorously from orthogonal projection geometry (`Theorem A.2`, `Theorem 3.2`): (1) $𝑷 _ {𝒁} = 𝒁(𝒁^{\prime}𝒁)^{-1}𝒁^{\prime}$ is symmetric ($𝑷 _ {𝒁}^{\prime} = 𝑷 _ {𝒁}$) and idempotent ($𝑷 _ {𝒁}^{2} = 𝑷 _ {𝒁}$) of rank $\mathop{\mathrm{tr}}\nolimits(𝑷 _ {𝒁}) = \ell$, so $\widehat{𝑿} := 𝑷 _ {𝒁}𝑿$ satisfies $\widehat{𝑿}^{\prime}\widehat{𝑿} = 𝑿^{\prime}𝑷 _ {𝒁}^{\prime}𝑷 _ {𝒁}𝑿 = 𝑿^{\prime}𝑷 _ {𝒁}𝑿 = \widehat{𝑿}^{\prime}𝑿 \gt 0$ and $\widehat{𝑿}^{\prime}𝒀 _ {1} = 𝑿^{\prime}𝑷 _ {𝒁}𝒀 _ {1}$, proving exact equality of (12.31), the fitted-instrument IV estimator $(\widehat{𝑿}^{\prime}𝑿)^{-1}\widehat{𝑿}^{\prime}𝒀 _ {1}$, and two-stage OLS $(\widehat{𝑿}^{\prime}\widehat{𝑿})^{-1}\widehat{𝑿}^{\prime}𝒀 _ {1}$. (2) Because $𝒁 = [𝒁 _ {1}, 𝒁 _ {2}]$, $𝑷 _ {𝒁}𝒁 = 𝒁$ implies $𝑷 _ {𝒁}𝒁 _ {1} = 𝒁 _ {1}$ and $𝑷 _ {𝒁}𝑷 _ {1} = 𝑷 _ {1}𝑷 _ {𝒁} = 𝑷 _ {1}$ where $𝑷 _ {1} := 𝒁 _ {1}(𝒁 _ {1}^{\prime}𝒁 _ {1})^{-1}𝒁 _ {1}^{\prime}$ and $𝑴 _ {1} := 𝑰 _ {n} - 𝑷 _ {1}$. By orthogonal subspace decomposition $\mathop{\mathrm{col}}\nolimits(𝒁) = \mathop{\mathrm{col}}\nolimits(𝒁 _ {1}) \oplus^{\perp} \mathop{\mathrm{col}}\nolimits(\widetilde{𝒁} _ {2})$ with $\widetilde{𝒁} _ {2} := 𝑴 _ {1}𝒁 _ {2}$ (where $\widetilde{𝒁} _ {2}^{\prime}\widetilde{𝒁} _ {2} = 𝒁 _ {2}^{\prime}𝑴 _ {1}𝒁 _ {2} \gt 0$ is the Schur complement of $𝒁 _ {1}^{\prime}𝒁 _ {1}$ in $𝒁^{\prime}𝒁 \gt 0$, `Result (A.6 partitioned matrix inverse)`), we have $𝑷 _ {𝒁} - 𝑷 _ {1} = \widetilde{𝒁} _ {2}(\widetilde{𝒁} _ {2}^{\prime}\widetilde{𝒁} _ {2})^{-1}\widetilde{𝒁} _ {2}^{\prime} =: 𝑷 _ {2}$ and $𝑷 _ {𝒁}𝑴 _ {1}𝑷 _ {𝒁} = 𝑷 _ {𝒁} - 𝑷 _ {1} = 𝑷 _ {2}$, which proves the FWL formula (12.32): $\widehat{\beta} _ {2} = (\widehat{𝒀} _ {2}^{\prime}𝑴 _ {1}\widehat{𝒀} _ {2})^{-1}\widehat{𝒀} _ {2}^{\prime}𝑴 _ {1}𝒀 _ {1} = (𝒀 _ {2}^{\prime}𝑷 _ {2}𝒀 _ {2})^{-1}𝒀 _ {2}^{\prime}𝑷 _ {2}𝒀 _ {1}$. (3) Warning on 2SLS residuals $\widehat{𝒆} := 𝒀 _ {1} - 𝑿\widehat{\beta} _ {2\mathrm{sls}}$: the 2SLS normal equations state $\widehat{𝑿}^{\prime}\widehat{𝒆} = 𝑿^{\prime}𝑷 _ {𝒁}\widehat{𝒆} = 0$ (which implies $𝒁 _ {1}^{\prime}\widehat{𝒆} = 0$ since $\widehat{𝑿} _ {1} = 𝒁 _ {1}$, so $\sum _ {i=1}^{n}\widehat{e} _ {i} = 0$ if $Z _ {1}$ includes a constant), whereas in overidentified models ($\ell _ {2} \gt k _ {2}$) the excluded-instrument residual moment $𝒁 _ {2}^{\prime}\widehat{𝒆}$ is generally *non-zero*!

**Note.** Defines the instrument projection matrix $𝑷 _ {𝒁}$ in (12.30), the compact 2SLS representation $(𝑿'𝑷 _ {𝒁}𝑿)^{-1}𝑿'𝑷 _ {𝒁}𝒀 _ 1$ in (12.31), first-stage fitted values $\widehat{𝑿} = 𝑷 _ {𝒁}𝑿$, the FWL subvector formula for $\widehat{\beta} _ 2$ in (12.32), and 2SLS residuals $\widehat{e} _ i = Y _ {1i} - X _ i'\widehat{\beta} _ {2\mathrm{sls}}$. Section 12.12 Two-Stage Least Squares. Source passage: Ch_12/Ch_12.md, lines 705-771; manuscript p. 346-347.
