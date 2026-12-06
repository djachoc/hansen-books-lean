[Econometrics: records](../README.md) / [`ch08`](README.md)

### Theorem 8.9

**Depends on:** Definition (8.8 efficient minimum distance estimator), Assumption 8.1, Theorem 8.7, Exercise 8.14, Exercise 8.15, Assumption 7.2

**Regime.** i.i.d. observations, finite fourth moments of the outcome and regressors, positive definite regressor second moment, valid full-rank restrictions and consistent inverse covariance weight, inherited: Assumptions 7.2, 8.1

**Delivers.** Asymptotic normality and minimum covariance among minimum distance estimators, with a covariance no larger than that of unrestricted least squares.

**Statement.**
**Theorem 8.9 Efficient Minimum Distance Estimator**
Under Assumptions 7.2 and 8.1,

$$
    \sqrt{n}\left(\widetilde{\beta} _ {\mathrm{emd}}-\beta\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑽 _ {\beta, \text { emd }}\right)
$$

as $n \rightarrow \infty$, where

$$
    𝑽 _ {\beta, \mathrm{emd}}=𝑽 _ {\beta}-𝑽 _ {\beta} 𝑹\left(𝑹^{\prime} 𝑽 _ {\beta} 𝑹\right)^{-1} 𝑹^{\prime} 𝑽 _ {\beta} . \qquad (8.26)
$$

Since

$$
    𝑽 _ {\beta, \mathrm{emd}} \leq 𝑽 _ {\beta} \qquad (8.27)
$$

the estimator (8.25) has lower asymptotic variance than the unrestricted estimator. Furthermore, for any $𝑾$,

$$
    𝑽 _ {\beta, \mathrm{emd}} \leq 𝑽 _ {\beta}(𝑾) \qquad (8.28)
$$

so (8.25) is asymptotically efficient in the class of minimum distance estimators.

**Referenced equations:**

$$
    \widetilde{\beta} _ {\mathrm{emd}}=\widehat{\beta}-\widehat{𝑽} _ {\beta} 𝑹\left(𝑹^{\prime} \widehat{𝑽} _ {\beta} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta}-𝒄\right) . \qquad (8.25)
$$

**Proof.**
**Proof of Theorem 8.9, equation (8.28)** Let $𝑹 _ {\perp}$ be a full rank $k \times(k-q)$ matrix satisfying $𝑹 _ {\perp}^{\prime} 𝑽 _ {\beta} 𝑹=0$ and then set $𝑪=\left[𝑹, 𝑹 _ {\perp}\right]$ which is full rank and invertible. Then we can calculate that

$$
    𝑪^{\prime} 𝑽 _ {\beta}^{\ast} 𝑪=\left[\begin{array}{cc}
    𝑹^{\prime} 𝑽 _ {\beta}^{\ast} 𝑹 & 𝑹^{\prime} 𝑽 _ {\beta}^{\ast} 𝑹 _ {\perp} \cr
    𝑹 _ {\perp}^{\prime} \mkern0mu 𝑽 _ {\beta}^{\ast} 𝑹 & 𝑹 _ {\perp}^{\prime} \mkern0mu 𝑽 _ {\beta}^{\ast} 𝑹 _ {\perp}
    \end{array}\right]=\left[\begin{array}{cc}
    0 & 0 \cr
    0 & 𝑹 _ {\perp}^{\prime} 𝑽 _ {\beta} 𝑹 _ {\perp}
    \end{array}\right]
$$

and

$$
    \begin{aligned}
    & 𝑪^{\prime} 𝑽 _ {\beta}(𝑾) 𝑪 \cr
    & =\left[\begin{array}{cc}
    𝑹^{\prime} 𝑽 _ {\beta}^{\ast}(𝑾) 𝑹 & 𝑹^{\prime} 𝑽 _ {\beta}^{\ast}(𝑾) 𝑹 _ {\perp} \cr
    𝑹 _ {\perp}^{\prime} \mkern0mu 𝑽 _ {\beta}^{\ast}(𝑾) 𝑹 & 𝑹 _ {\perp}^{\prime} \mkern0mu 𝑽 _ {\beta}^{\ast}(𝑾) 𝑹 _ {\perp}
    \end{array}\right] \cr
    & =\left[\begin{array}{cc}
    0 & 0 \cr
    0 & 𝑹 _ {\perp}^{\prime} 𝑽 _ {\beta} 𝑹 _ {\perp}+𝑹 _ {\perp}^{\prime} 𝑾 𝑹\left(𝑹^{\prime} 𝑾 𝑹\right)^{-1} 𝑹^{\prime} 𝑽 _ {\beta} 𝑹\left(𝑹^{\prime} 𝑾 𝑹\right)^{-1} 𝑹^{\prime} 𝑾 𝑹 _ {\perp}
    \end{array}\right] .
    \end{aligned}
$$

Thus

$$
    \begin{aligned}
    & 𝑪^{\prime}\left(𝑽 _ {\beta}(𝑾)-𝑽 _ {\beta}^{\ast}\right) 𝑪 \cr
    & =𝑪^{\prime} 𝑽 _ {\beta}(𝑾) 𝑪-𝑪^{\prime} 𝑽 _ {\beta}^{\ast} 𝑪 \cr
    & =\left[\begin{array}{lc}
    0 & 0 \cr
    0 & 𝑹 _ {\perp}^{\prime} 𝑾 𝑹\left(𝑹^{\prime} 𝑾 𝑹\right)^{-1} 𝑹^{\prime} 𝑽 _ {\beta} 𝑹\left(𝑹^{\prime} 𝑾 𝑹\right)^{-1} 𝑹^{\prime} 𝑾 𝑹 _ {\perp}
    \end{array}\right] \cr
    & \geq 0
    \end{aligned}
$$

Since $𝑪$ is invertible it follows that $𝑽 _ {\beta}(𝑾)-𝑽 _ {\beta}^{\ast} \geq 0$ which is (8.28).

**Note (printed slip).** The four blocks in the general-weight expansion carry a star on the covariance, though the left side has none.

**Note (printed slip).** The two lower-right block expansions print the weight matrix at the positions occupied by its inverse in (8.24).

**Note (addendum).** Mathematical completion (missing ${\Omega \gt 0}$ hypothesis, omitted proofs of (8.26)–(8.27), Gauss–Markov matrix Cauchy–Schwarz, and overidentification $J$-test): Two implicit hypotheses must be added to `Assumption 7.2` and `Assumption 8.1`: (i) strict positive definiteness $\Omega = 𝔼[XX^{\prime}e^{2}] \gt 0$ so $𝑽 _ {\beta} = 𝑸 _ {XX}^{-1}\Omega 𝑸 _ {XX}^{-1} \gt 0$ and $𝑹^{\prime}𝑽 _ {\beta}𝑹 \gt 0$ (counterexample: if $e = 0$ a.s., `Assumption 7.2` and `Assumption 8.1` hold yet $𝑽 _ {\beta} = 0$, leaving $𝑽 _ {\beta}^{-1}$ and $(𝑹^{\prime}\widehat{𝑽} _ {\beta}𝑹)^{-1}$ undefined), and (ii) consistency $\widehat{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$ (e.g. $\widehat{𝑽} _ {\beta}^{\mathrm{HC0}}$ via `Theorem 7.6`), alongside $𝑾 \gt 0$ in (8.28). *Proof of limit and (8.26)–(8.27)*: Since $\widehat{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta} \gt 0$, `Theorem 6.6` gives $\widehat{𝑾} := \widehat{𝑽} _ {\beta}^{-1} \xrightarrow{p} 𝑽 _ {\beta}^{-1} \gt 0$, verifying `Assumption 8.2` with $𝑾 = 𝑽 _ {\beta}^{-1}$. Substituting $𝑾^{-1} = 𝑽 _ {\beta}$ into (8.24) of `Theorem 8.7` cancels two copies of $-𝑽 _ {\beta}𝑹(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1}𝑹^{\prime}𝑽 _ {\beta}$ against $+𝑽 _ {\beta}𝑹(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1}(𝑹^{\prime}𝑽 _ {\beta}𝑹)(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1}𝑹^{\prime}𝑽 _ {\beta}$ to yield (8.26), and $(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1} \gt 0$ gives $𝑽 _ {\beta} - 𝑽 _ {\beta,\mathrm{emd}} = 𝑽 _ {\beta}𝑹(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1}𝑹^{\prime}𝑽 _ {\beta} \ge 0$ (`Theorem A.4`), proving (8.27). *Completion of printed proof of (8.28) and matrix Cauchy–Schwarz equivalence*: When $q = k$, $𝑽 _ {\beta}(𝑾) = 𝑽 _ {\beta,\mathrm{emd}} = 0$; when $1 \le q \lt k$, $\mathop{\mathrm{rank}}\nolimits(𝑹^{\prime}𝑽 _ {\beta}) = q$ implies $\dim\ker(𝑹^{\prime}𝑽 _ {\beta}) = k - q$, so choosing a basis $𝑹 _ {\perp} \in ℝ^{k \times (k-q)}$ of $\ker(𝑹^{\prime}𝑽 _ {\beta})$ makes $𝑪 = [𝑹, 𝑹 _ {\perp}]$ nonsingular ($𝑹\alpha + 𝑹 _ {\perp}\gamma = 0 \implies 𝑹^{\prime}𝑽 _ {\beta}𝑹\alpha = 0 \implies \alpha = 0, \gamma = 0$), and replacing the misprinted $𝑾$ by $𝑾^{-1}$ in the $(2,2)$ block of $𝑪^{\prime}𝑽 _ {\beta}(𝑾)𝑪$ yields (8.28) by congruence invariance of the Loewner order (Horn and Johnson (2012, Theorem 7.7.2)). Equivalently, parameterizing $B = \lbrace\beta _ {0} + 𝑮\theta : \theta \in ℝ^{p}\rbrace$ ($p = k - q$, $\mathop{\mathrm{rank}}\nolimits(𝑮) = p$, $𝑹^{\prime}𝑮 = 0$) as in Newey and McFadden (1994, Theorem 3.2) and Newey and McFadden (1994, Theorem 5.2), $\widetilde{\theta}(\widehat{𝑾}) = (𝑮^{\prime}\widehat{𝑾}𝑮)^{-1}𝑮^{\prime}\widehat{𝑾}(\widehat{\beta} - \beta _ {0})$ has asymptotic variance $\boldsymbol{\Sigma}(𝑾) = (𝑮^{\prime}𝑾𝑮)^{-1}𝑮^{\prime}𝑾𝑽 _ {\beta}𝑾𝑮(𝑮^{\prime}𝑾𝑮)^{-1}$; setting $𝑨 _ {1} := (𝑮^{\prime}𝑾𝑮)^{-1}𝑮^{\prime}𝑾𝑽 _ {\beta}^{1/2}$ and $𝑨 _ {2} := (𝑮^{\prime}𝑽 _ {\beta}^{-1}𝑮)^{-1}𝑮^{\prime}𝑽 _ {\beta}^{-1/2}$ gives $𝑨 _ {1}𝑨 _ {2}^{\prime} = (𝑮^{\prime}𝑽 _ {\beta}^{-1}𝑮)^{-1} = \boldsymbol{\Sigma}(𝑽 _ {\beta}^{-1})$ and $\boldsymbol{\Sigma}(𝑾) - (𝑮^{\prime}𝑽 _ {\beta}^{-1}𝑮)^{-1} = (𝑨 _ {1} - 𝑨 _ {2})(𝑨 _ {1} - 𝑨 _ {2})^{\prime} \ge 0$ (pushing forward via $𝑮\boldsymbol{\Sigma}(𝑽 _ {\beta}^{-1})𝑮^{\prime} = 𝑽 _ {\beta,\mathrm{emd}}$). Finally, under `Assumption 8.1` with $\widehat{𝑾} = \widehat{𝑽} _ {\beta}^{-1}$, the minimized overidentification $J$-statistic satisfies $J(\widetilde{\beta} _ {\mathrm{emd}}) = \Vert\widehat{𝑽} _ {\beta}^{-1/2}\sqrt{n}(\widehat{\beta} - \widetilde{\beta} _ {\mathrm{emd}})\Vert^{2} \xrightarrow{d} U^{\prime}𝑴 _ {G}U \sim \chi _ {k-p}^{2} = \chi _ {q}^{2}$ ($U \sim \mathrm{N}(0, 𝑰 _ {k}){}$) because $𝑴 _ {G} := 𝑰 _ {k} - 𝑽 _ {\beta}^{-1/2}𝑮(𝑮^{\prime}𝑽 _ {\beta}^{-1}𝑮)^{-1}𝑮^{\prime}𝑽 _ {\beta}^{-1/2} = 𝑽 _ {\beta}^{1/2}𝑹(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1}𝑹^{\prime}𝑽 _ {\beta}^{1/2}$ is symmetric and idempotent of trace $k - p = q$ (Newey and McFadden (1994, Theorem 9.2); Antoine and Renault (2012, Theorem 4.4)).

**Note.** Section 8.16 proves (8.28). The paragraph preceding the statement invokes Theorem 8.7 and assigns the covariance formula and the comparison with unrestricted least squares to Exercises 8.14 and 8.15, both marked UNVERIFIED. The technical proof writes the efficient covariance in (8.26) as V with subscript β and superscript *. The general covariance function is defined in (8.24). Section 8.8 Efficient Minimum Distance Estimator. Source passage: Ch_08/Ch_08.md, lines 494-519; proof lines 1028-1070; manuscript p. 206.

**Note (references).** (1) Antoine, B. and Renault, E. (2012), "Efficient minimum distance estimation with multiple rates of convergence", Journal of Econometrics 170(2), 350-367. · [DOI 10.1016/j.jeconom.2012.05.010](https://doi.org/10.1016/j.jeconom.2012.05.010) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (3) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch08/AsymptoticMDAndNonlinear.lean#L760-L922)
