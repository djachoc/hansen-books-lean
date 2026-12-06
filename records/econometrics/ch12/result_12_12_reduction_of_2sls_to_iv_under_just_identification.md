[Econometrics: records](../README.md) / [`ch12`](README.md)

### Result (12.12 reduction of 2SLS to IV under just-identification)

**Depends on:** Definition (12.9 instrumental variables and indirect least squares estimators), Definition (12.12 two-stage least squares estimator)

**Regime.** deterministic sample algebra; just-identified case k = ell with invertible Z'X and Z'Z

**Delivers.** exact algebraic equality beta_hat_2sls = beta_hat_iv

**Statement.**
If the model is just-identified, so that $k=\ell$, then 2SLS simplifies to the IV estimator of the previous section. Since the matrices $𝑿^{\prime} 𝒁$ and $𝒁^{\prime} 𝑿$ are square we can factor

**Referenced equations:**

$$
    \begin{aligned}
    \widehat{\beta} _ {2 \mathrm{sls}} & =\left(\widehat{\Gamma}^{\prime} 𝒁^{\prime} 𝒁 \widehat{\Gamma}\right)^{-1}\left(\widehat{\Gamma}^{\prime} 𝒁^{\prime} 𝒀 _ {1}\right) \cr
    & =\left(𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝒀 _ {1} \cr
    & =\left(𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝒀 _ {1} . \qquad (12.29)
    \end{aligned}
$$

$$
    \begin{aligned}
    \widehat{\beta} _ {\mathrm{iv}} & =\left(\frac{1}{n} \sum _ {i=1}^{n} Z _ {i} X _ {i}^{\prime}\right)^{-1}\left(\frac{1}{n} \sum _ {i=1}^{n} Z _ {i} Y _ {1 i}\right) \cr
    & =\left(\sum _ {i=1}^{n} Z _ {i} X _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} Z _ {i} Y _ {1 i}\right) . \qquad (12.24)
    \end{aligned}
$$

**Proof.**

$$
    \begin{aligned}
    \left(𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝑿\right)^{-1} & =\left(𝒁^{\prime} 𝑿\right)^{-1}\left(\left(𝒁^{\prime} 𝒁\right)^{-1}\right)^{-1}\left(𝑿^{\prime} 𝒁\right)^{-1} \cr
    & =\left(𝒁^{\prime} 𝑿\right)^{-1}\left(𝒁^{\prime} 𝒁\right)\left(𝑿^{\prime} 𝒁\right)^{-1} .
    \end{aligned}
$$

(Once again, this only works when $k=\ell$.) Then

$$
    \begin{aligned}
    \widehat{\beta} _ {2 \mathrm{sls}} & =\left(𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝒀 _ {1} \cr
    & =\left(𝒁^{\prime} 𝑿\right)^{-1}\left(𝒁^{\prime} 𝒁\right)\left(𝑿^{\prime} 𝒁\right)^{-1} 𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝒀 _ {1} \cr
    & =\left(𝒁^{\prime} 𝑿\right)^{-1}\left(𝒁^{\prime} 𝒁\right)\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝒀 _ {1} \cr
    & =\left(𝒁^{\prime} 𝑿\right)^{-1} 𝒁^{\prime} 𝒀 _ {1}=\widehat{\beta} _ {\mathrm{iv}}
    \end{aligned}
$$

as claimed. This shows that the 2SLS estimator as defined in (12.29) is a generalization of the IV estimator defined in (12.24).

**Note (addendum).** Mathematical completion: Exact finite-sample hypotheses for the algebraic reduction $\widehat{\beta} _ {2\mathrm{sls}} = \widehat{\beta} _ {\mathrm{iv}}$ under $k = \ell$ are $\det(𝒁^{\prime}𝒁) \neq 0$ and $\det(𝒁^{\prime}𝑿) \neq 0$ (as noted under `Definition (12.9 instrumental variables and indirect least squares estimators)`, when $k = \ell$, $\det(𝒁^{\prime}𝑿) \neq 0$ already implies $\mathop{\mathrm{rank}}\nolimits(𝒁) = k = \ell$ and hence $\det(𝒁^{\prime}𝒁) \neq 0$ via `Theorem A.4`!). On this event, all three factors $𝑿^{\prime}𝒁$, $(𝒁^{\prime}𝒁)^{-1}$, and $𝒁^{\prime}𝑿$ belong to $\mathrm{GL} _ {k}(ℝ)$, so applying the reverse-order product inversion rule $(𝑨𝑩𝑪)^{-1} = 𝑪^{-1}𝑩^{-1}𝑨^{-1}$ (`Result (A.6 basic properties of matrix inverses)`) is fully justified. When $\ell \gt k$, $𝒁^{\prime}𝑿 \in ℝ^{\ell \times k}$ is rectangular and has no two-sided matrix inverse (for example, with $n = \ell = 2, k = 1$, $𝒁 = 𝑰 _ {2}$, $𝑿 = (1, 1)^{\prime}$, and $𝒀 _ {1} = (2, 0)^{\prime}$, $𝒁^{\prime}𝑿 = (1, 1)^{\prime}$ is non-square while $\widehat{\beta} _ {2\mathrm{sls}} = ((1, 1)(1, 1)^{\prime})^{-1}(1, 1)(2, 0)^{\prime} = 1$ uniquely projects onto $\mathop{\mathrm{col}}\nolimits(𝒁^{\prime}𝑿){}$).

**Note.** The matrix algebra expanding $(𝑿'𝒁(𝒁'𝒁)^{-1}𝒁'𝑿)^{-1}$ immediately follows the claim. Section 12.12 Two-Stage Least Squares. Source passage: Ch_12/Ch_12.md, lines 683-683; proof lines 685-703; manuscript p. 345.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/TwoSLSAndAsymptotics.lean#L995-L1052)
