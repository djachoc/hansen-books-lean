[Econometrics: records](../README.md) / [`ch12`](README.md)

### Result (12.28 algebraic equivalence of control function OLS and 2SLS)

**Depends on:** Definition (12.12 projection-matrix and fitted-value representations of 2SLS), Definition (12.28 control function regression)

**Regime.** deterministic sample algebra; full-rank design matrices in (12.60) and (12.31)

**Delivers.** exact algebraic identity beta_hat = beta_hat_2sls between the control function OLS slope estimator and 2SLS

**Statement.**
Again, what we have found is that OLS estimation of equation (12.60) yields algebraically the 2SLS estimator $\widehat{\beta} _ {2 \mathrm{sls}}$.

**Referenced equations:**

$$
    Y _ {i}=X _ {i}^{\prime} \widehat{\beta}+\widehat{u} _ {2 i}^{\prime} \widehat{\alpha}+\widehat{\nu} _ {i} \qquad (12.60)
$$

$$
    𝑷 _ {𝒁}=𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} \qquad (12.30)
$$

$$
    \widehat{\beta} _ {2 \mathrm{sls}}=\left(𝑿^{\prime} 𝑷 _ {𝒁} 𝑿\right)^{-1} 𝑿^{\prime} 𝑷 _ {𝒁} 𝒀 _ {1} . \qquad (12.31)
$$

**Proof.**
Indeed, we now show that $\widehat{\beta}=\widehat{\beta} _ {2 \text { sls }}$. First, note that the reduced form residual can be written as

$$
    \widehat{𝑼} _ {2}=\left(𝑰 _ {n}-𝑷 _ {𝒁}\right) 𝑿 _ {2}
$$

where $𝑷 _ {𝒁}$ is defined in (12.30). By the FWL representation

$$
    \widehat{\beta}=\left(\widetilde{𝑿}^{\prime} \widetilde{𝑿}\right)^{-1}\left(\widetilde{𝑿}^{\prime} 𝒀\right) \qquad (12.61)
$$

where $\widetilde{𝑿}=\left[\widetilde{𝑿} _ {1}, \widetilde{𝑿} _ {2}\right]$ with

$$
    \widetilde{𝑿} _ {1}=𝑿 _ {1}-\widehat{𝑼} _ {2}\left(\widehat{𝑼} _ {2}^{\prime} \widehat{𝑼} _ {2}\right)^{-1} \widehat{𝑼} _ {2}^{\prime} 𝑿 _ {1}=𝑿 _ {1}
$$

(since $\widehat{𝑼} _ {2}^{\prime} 𝑿 _ {1}=0$ ) and

$$
    \begin{aligned}
    \widetilde{𝑿} _ {2} & =𝑿 _ {2}-\widehat{𝑼} _ {2}\left(\widehat{𝑼} _ {2}^{\prime} \widehat{𝑼} _ {2}\right)^{-1} \widehat{𝑼} _ {2}^{\prime} 𝑿 _ {2} \cr
    & =𝑿 _ {2}-\widehat{𝑼} _ {2}\left(𝑿 _ {2}^{\prime}\left(𝑰 _ {n}-𝑷 _ {𝒁}\right) 𝑿 _ {2}\right)^{-1} 𝑿 _ {2}^{\prime}\left(𝑰 _ {n}-𝑷 _ {𝒁}\right) 𝑿 _ {2} \cr
    & =𝑿 _ {2}-\widehat{𝑼} _ {2} \cr
    & =𝑷 _ {𝒁} 𝑿 _ {2} .
    \end{aligned}
$$

Thus $\widetilde{𝑿}=\left[𝑿 _ {1}, 𝑷 _ {𝒁} 𝑿 _ {2}\right]=𝑷 _ {𝒁} 𝑿$. Substituted into (12.61) we find

$$
    \widehat{\beta}=\left(𝑿^{\prime} 𝑷 _ {𝒁} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝑷 _ {𝒁} 𝒀\right)=\widehat{\beta} _ {2 \mathrm{sls}}
$$

which is (12.31) as claimed.

**Note (addendum).** Mathematical completion: Exact finite-sample rank hypotheses for the algebraic identity $\widehat{\beta} = \widehat{\beta} _ {2\mathrm{sls}}$ between control-function OLS (12.60) and 2SLS (12.31) are $𝒁^{\prime}𝒁 \gt 0$ ($\mathop{\mathrm{rank}}\nolimits(𝒁) = \ell$), $\mathop{\mathrm{rank}}\nolimits(𝑷 _ {𝒁}𝑿) = k$ (so $𝑿^{\prime}𝑷 _ {𝒁}𝑿 \gt 0$), *and* nonsingularity of the reduced-form residual cross-product $\widehat{𝑼} _ {2}^{\prime}\widehat{𝑼} _ {2} = 𝑿 _ {2}^{\prime}(𝑰 _ {n} - 𝑷 _ {𝒁})𝑿 _ {2} \gt 0$ (which requires $n \ge \ell + k _ {2}$ and $\mathop{\mathrm{col}}\nolimits(𝑿 _ {2}) \cap \mathop{\mathrm{col}}\nolimits(𝒁) = \lbrace0\rbrace$; counterexample if $\widehat{𝑼} _ {2}^{\prime}\widehat{𝑼} _ {2} \gt 0$ fails: when $n = \ell = k$ with invertible $𝒁$ and $𝒁^{\prime}𝑿$, $𝑷 _ {𝒁} = 𝑰 _ {n}$ so $\widehat{\beta} _ {2\mathrm{sls}} = (𝑿^{\prime}𝑿)^{-1}𝑿^{\prime}𝒀$ is uniquely defined, whereas $\widehat{𝑼} _ {2} = 0$ makes the $(k + k _ {2})$-column control-function design $[𝑿, \widehat{𝑼} _ {2}]$ singular!). On the domain where all three matrices are positive definite, note that $𝑿 _ {1} = 𝒁 _ {1}$ gives $\widehat{𝑼} _ {2}^{\prime}𝑿 _ {1} = 𝑿 _ {2}^{\prime}(𝑰 _ {n} - 𝑷 _ {𝒁})𝒁 _ {1} = 0$, and idempotence $(𝑰 _ {n} - 𝑷 _ {𝒁})^{2} = 𝑰 _ {n} - 𝑷 _ {𝒁}$ gives $\widehat{𝑼} _ {2}^{\prime}𝑿 _ {2} = \widehat{𝑼} _ {2}^{\prime}\widehat{𝑼} _ {2}$, making every step of the FWL calculation (`Theorem 3.5`) exact. Warning on standard errors: although the *point estimate* $\widehat{\beta}$ from OLS of (12.60) equals $\widehat{\beta} _ {2\mathrm{sls}}$, the control-function OLS residual $\widehat{\nu} _ {i} = Y _ {i} - X _ {i}^{\prime}\widehat{\beta} _ {2\mathrm{sls}} - \widehat{u} _ {2i}^{\prime}\widehat{\alpha} = \widehat{e} _ {i} - \widehat{u} _ {2i}^{\prime}\widehat{\alpha}$ differs from the 2SLS structural residual $\widehat{e} _ {i}$ whenever $\widehat{\alpha} \neq 0$ (converging in second moment to $\sigma _ {\nu}^{2} = \sigma _ {e}^{2} - \alpha^{\prime}\Sigma _ {22}\alpha \lt \sigma _ {e}^{2}$ when ${\alpha \neq 0}$), so unadjusted OLS standard errors on $\widehat{\beta}$ from (12.60) are *inconsistent* when endogeneity is present (${\alpha \neq 0}$).

**Note.** The FWL proof partitioning out $\widehat{𝑼} _ 2$ precedes the summary statement. Section 12.28 Control Function Regression. Source passage: Ch_12/Ch_12.md, lines 1938-1938; proof lines 1901-1936; manuscript p. 371.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/EndogeneityAndOveridentification.lean#L517-L546)
