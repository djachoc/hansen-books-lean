[Econometrics: records](../README.md) / [`ch13`](../ch13.md) / part 6 of 6

### Definition (13.25 nonlinear GMM estimator and efficient weight matrix)

**Depends on:** Definition 13.1, Definition (13.2 moment equation model), Definition (13.4 GMM criterion function), Definition (13.11 iterated GMM estimator)

**Statement.**
GMM applies whenever an economic or statistical model implies the ${\ell \times 1}$ moment condition

$$
    𝔼\left[g _ {i}(\beta)\right]=0 .
$$

where $g _ {i}(\beta)$ is a possibly nonlinear function of the parameters $\beta$. Often, this is all that is known. Identification requires $\ell \geq k=\mathop{\mathrm{dim}}\nolimits(\beta)$. The GMM estimator minimizes

$$
    J(\beta)=n \bar{g} _ {n}(\beta)^{\prime} \widehat{𝑾} \bar{g} _ {n}(\beta)
$$

for some weight matrix $\widehat{𝑾}$ where

$$
    \bar{g} _ {n}(\beta)=\frac{1}{n} \sum _ {i=1}^{n} g _ {i}(\beta) .
$$

The efficient GMM estimator can be constructed by setting

$$
    \widehat{𝑾}=\left(\frac{1}{n} \sum _ {i=1}^{n} \widehat{g} _ {i} \widehat{g} _ {i}^{\prime}-\bar{g} _ {n} \bar{g} _ {n}^{\prime}\right)^{-1},
$$

with $\widehat{g} _ {i}=g _ {i}(\widetilde{\beta})$ constructed using a preliminary consistent estimator $\widetilde{\beta}$, perhaps obtained with $\widehat{𝑾}=𝑰 _ {\ell}$. As in the case of the linear model the weight matrix can be iterated until convergence to obtain the iterated GMM estimator.

**Note (addendum).** Mathematical completion: In the displayed two-step efficient weight matrix $\widehat{𝑾} = (\frac{1}{n}\sum _ {i=1}^{n}\widehat{g} _ {i}\widehat{g} _ {i}^{\prime} - \bar{g} _ {n}\bar{g} _ {n}^{\prime})^{-1}$, $\bar{g} _ {n}$ denotes $\bar{g} _ {n}(\widetilde{\beta}) = n^{-1}\sum _ {i=1}^{n}\widehat{g} _ {i}$ evaluated at the *same* preliminary estimator $\widetilde{\beta}$ as $\widehat{g} _ {i} = g _ {i}(\widetilde{\beta})$, so the inverted matrix equals the centered sample covariance $n^{-1}\sum _ {i=1}^{n}(\widehat{g} _ {i} - \bar{g} _ {n}(\widetilde{\beta}))(\widehat{g} _ {i} - \bar{g} _ {n}(\widetilde{\beta}))^{\prime} \ge 0$ (subtracting $\bar{g} _ {n}(\beta)$ at a different $\beta$ could destroy positive semidefiniteness), requiring $n \ge \ell + 1$ and $\Omega = 𝔼[g _ {i}(\beta _ {0})g _ {i}(\beta _ {0})^{\prime}] \gt 0$ for invertibility w.p.a. 1. For a nonlinear one-step estimator with $\widehat{𝑾} = 𝑰 _ {\ell}$ to be consistent for $\beta _ {0}$, global identification $𝔼[g _ {i}(\beta)] = 0 \iff \beta = \beta _ {0}$ on a compact parameter space $B \subset ℝ^{k}$ is required alongside uniform convergence of $\bar{g} _ {n}(\beta)$ (`Proposition 13.1`).

**Note.** Section 13.25 Nonlinear GMM. Source passage: Ch_13/Ch_13.md, lines 708-732; manuscript p. 432.

---

### Proposition 13.1

**Depends on:** Definition (13.25 nonlinear GMM estimator and efficient weight matrix)

**Regime.** General nonlinear moment equation model E[g_i(beta)] = 0 with l >= k under unstated regularity conditions, with limiting positive definite weight matrix W or efficient weight matrix W = Omega^{-1}

**Delivers.** Asymptotic normality of the nonlinear GMM estimator with sandwich covariance matrix (Q'WQ)^{-1}(Q'W Omega WQ)(Q'WQ)^{-1} and efficient covariance matrix (Q' Omega^{-1} Q)^{-1}.

**Statement.**
**Proposition 13.1 Distribution of Nonlinear GMM Estimator**
Under general regularity conditions, $\sqrt{n}\left(\widehat{\beta} _ {\text {gmm }}-\beta\right) \xrightarrow[d]{ } \mathrm{N}\left(0, 𝑽 _ {\beta}\right)$ where

$$
    𝑽 _ {\beta}=\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1}\left(𝑸^{\prime} 𝑾 \Omega 𝑾 𝑸\right)\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1}
$$

with $\Omega=𝔼\left[g _ {i} g _ {i}^{\prime}\right]$ and

$$
    𝑸=𝔼\left[\frac{\partial}{\partial \beta^{\prime}} g _ {i}(\beta)\right] .
$$

If the efficient weight matrix is used then $𝑽 _ {\beta}=\left(𝑸^{\prime} \Omega^{-1} 𝑸\right)^{-1}$.

**Proof.** Not proved in source. The book says: "The proof of this result is omitted as it uses more advanced techniques."

**Note (addendum).** Mathematical completion (exact `Mathlib` hypotheses and omitted proof of nonlinear GMM consistency, asymptotic normality, and weak-moment robustness): Let $W _ {1}, \dots, W _ {n}$ be i.i.d. observations with $g _ {i}(\beta) = g(W _ {i}, \beta) \in ℝ^{\ell}$ on $B \subset ℝ^{k}$ ($\ell \ge k \ge 1$), and assume: (A1) $\beta _ {0} \in \mathop{\mathrm{int}}\nolimits(B)$ with $B$ compact, $\widehat{𝑾} \xrightarrow{p} 𝑾$ where $𝑾 \in ℝ^{\ell \times \ell}$ is symmetric positive semidefinite, $𝔼[g _ {i}(\beta _ {0})] = 0$, and $𝑾𝔼[g _ {i}(\beta)] = 0 \iff \beta = \beta _ {0}$ on $B$ (without compactness, $g _ {i}(\beta) = (Y _ {i} - \beta)/(1 + \beta^{2})$ on $B = ℝ$ has $\lim _ {\vert\beta\vert\to\infty}𝔼[g _ {i}(\beta)] = 0$ and admits inconsistent near-minimizers: $\bar{g} _ {n}(\beta) = (\bar{Y} - \beta)/(1 + \beta^{2})$ vanishes only at the consistent exact minimizer $\bar{Y}$, but $n\bar{g} _ {n}(n)^{2} \to 0$ a.s., so $\widehat{\beta} _ {n} = n$ attains the infimum ${0}$ of the criterion up to $o(1){}$); (A2) $w \mapsto g(w, \beta)$ is Borel measurable, $\beta \mapsto g(W _ {i}, \beta)$ is continuous on $B$ a.s., $𝔼[\sup _ {\beta \in B}\Vert g _ {i}(\beta)\Vert] \lt \infty$, and $𝔼\Vert g _ {i}(\beta _ {0})\Vert^{2} = \mathop{\mathrm{tr}}\nolimits(\Omega) \lt \infty$ ($\Omega := 𝔼[g _ {i}(\beta _ {0})g _ {i}(\beta _ {0})^{\prime}]$); (A3) on a convex open ball $B(\beta _ {0}, r _ {0}) \subset \mathop{\mathrm{int}}\nolimits(B)$, $g _ {i}(\cdot)$ is $C^{1}$ a.s. with $𝔼[\sup _ {\beta \in \overline{B}(\beta _ {0}, r _ {0})}\Vert\frac{\partial}{\partial\beta^{\prime}}g _ {i}(\beta)\Vert] \lt \infty$, and $𝑸^{\prime}𝑾𝑸$ is nonsingular for $𝑸 := 𝔼[\frac{\partial}{\partial\beta^{\prime}}g _ {i}(\beta _ {0})] \in ℝ^{\ell \times k}$ (for $𝑾 \gt 0$, equivalent to $\mathop{\mathrm{rank}}\nolimits(𝑸) = k$). *Complete proof* (Hansen (1982, Theorem 2.1); Hansen (1982, Theorem 3.1); Newey and McFadden (1994, Theorem 2.6); Newey and McFadden (1994, Theorem 3.4)): (1) *Consistency*: By (A2) and `Theorem 22.2` (Newey and McFadden (1994, Lemma 2.4)), $\sup _ {\beta \in B}\Vert\bar{g} _ {n}(\beta) - m(\beta)\Vert \xrightarrow{p} 0$ and $m(\beta) := 𝔼[g _ {i}(\beta)]$ is continuous on compact $B$ ($\bar{M} := \sup _ {\beta \in B}\Vert m(\beta)\Vert \lt \infty$). For $S _ {n}(\beta) := n^{-1}J(\beta) = \bar{g} _ {n}(\beta)^{\prime}\widehat{𝑾}\bar{g} _ {n}(\beta)$ and $S(\beta) := m(\beta)^{\prime}𝑾m(\beta)$, Cauchy–Schwarz gives $\sup _ {\beta \in B}\vert S _ {n}(\beta) - S(\beta)\vert \le \Vert\widehat{𝑾}\Vert\sup _ {\beta \in B}\Vert\bar{g} _ {n}(\beta) - m(\beta)\Vert^{2} + 2\bar{M}\Vert\widehat{𝑾}\Vert\sup _ {\beta \in B}\Vert\bar{g} _ {n}(\beta) - m(\beta)\Vert + \bar{M}^{2}\Vert\widehat{𝑾} - 𝑾\Vert \xrightarrow{p} 0$; since $S(\beta) = \Vert 𝑾^{1/2}m(\beta)\Vert^{2} \gt 0 = S(\beta _ {0})$ for $\beta \in B \setminus \lbrace\beta _ {0}\rbrace$ by (A1), `Theorem 22.1` yields $\widehat{\beta} _ {\mathrm{gmm}} \xrightarrow{p} \beta _ {0}$. (2) *Asymptotic normality*: On $\lbrace\widehat{\beta} _ {\mathrm{gmm}} \in B(\beta _ {0}, r _ {0})\rbrace$ (probability ${\to 1}$), the FOC is $\widehat{𝑸} _ {n}(\widehat{\beta} _ {\mathrm{gmm}})^{\prime}\widehat{𝑾} _ {s}\bar{g} _ {n}(\widehat{\beta} _ {\mathrm{gmm}}) = 0$ ($\widehat{𝑸} _ {n}(\beta) := \frac{\partial}{\partial\beta^{\prime}}\bar{g} _ {n}(\beta)$, $\widehat{𝑾} _ {s} := \frac{1}{2}(\widehat{𝑾} + \widehat{𝑾}^{\prime}) \xrightarrow{p} 𝑾$). Applying the scalar Mean Value Theorem to each coordinate $\bar{g} _ {n,a}(\widehat{\beta} _ {\mathrm{gmm}}) - \bar{g} _ {n,a}(\beta _ {0}) = \nabla _ {\beta}\bar{g} _ {n,a}(\beta _ {n,a}^{\ast})^{\prime}(\widehat{\beta} _ {\mathrm{gmm}} - \beta _ {0})$ ($a = 1, \dots, \ell$, $\Vert\beta _ {n,a}^{\ast} - \beta _ {0}\Vert \le \Vert\widehat{\beta} _ {\mathrm{gmm}} - \beta _ {0}\Vert \xrightarrow{p} 0$) stacks to $\bar{g} _ {n}(\widehat{\beta} _ {\mathrm{gmm}}) = \bar{g} _ {n}(\beta _ {0}) + \widetilde{𝑸} _ {n}(\widehat{\beta} _ {\mathrm{gmm}} - \beta _ {0})$. By (A3) and `Theorem 22.2` on $\overline{B}(\beta _ {0}, r _ {0})$, $\sup _ {\beta \in \overline{B}(\beta _ {0}, r _ {0})}\Vert\widehat{𝑸} _ {n}(\beta) - 𝑸(\beta)\Vert \xrightarrow{p} 0$ with $𝑸(\beta) := 𝔼[\frac{\partial}{\partial\beta^{\prime}}g _ {i}(\beta)]$ continuous at $\beta _ {0}$, so both $\widehat{𝑸} _ {n}(\widehat{\beta} _ {\mathrm{gmm}}) \xrightarrow{p} 𝑸$ and $\widetilde{𝑸} _ {n} \xrightarrow{p} 𝑸$. Thus $\widehat{𝑨} _ {n} := \widehat{𝑸} _ {n}(\widehat{\beta} _ {\mathrm{gmm}})^{\prime}\widehat{𝑾} _ {s}\widetilde{𝑸} _ {n} \xrightarrow{p} 𝑸^{\prime}𝑾𝑸$ is nonsingular w.p.a. 1, giving $\sqrt{n}(\widehat{\beta} _ {\mathrm{gmm}} - \beta _ {0}) = -\widehat{𝑨} _ {n}^{-1}\widehat{𝑸} _ {n}(\widehat{\beta} _ {\mathrm{gmm}})^{\prime}\widehat{𝑾} _ {s}\sqrt{n}\bar{g} _ {n}(\beta _ {0}) + o _ {p}(1) \xrightarrow{d} \mathrm{N}(0, 𝑽 _ {\beta})$ via `Theorem 6.3`, `Theorem 6.7`, and `Theorem 5.2` (for stationary ergodic martingale-difference moments, apply Hall and Heyde (1980, Theorem 3.2)). (3) *Efficiency and weak/many-moment regimes*: When ${\Omega \gt 0}$, $𝔼[\sup _ {\beta \in \overline{B}(\beta _ {0}, r _ {0})}\Vert g _ {i}(\beta)\Vert^{2}] \lt \infty$, and $\widetilde{\beta} \xrightarrow{p} \beta _ {0}$, ULLN gives $\widehat{𝑾} \xrightarrow{p} \Omega^{-1}$ and $𝑽 _ {\beta} = (𝑸^{\prime}\Omega^{-1}𝑸)^{-1}$, minimal by `Theorem 13.5` (Newey and McFadden (1994, Theorem 5.2)). If local rank $\mathop{\mathrm{rank}}\nolimits(𝑸) = k$ fails (weak or partial identification), $\widehat{\beta} _ {\mathrm{gmm}}$ is non-Gaussian, whereas the Stock and Wright (2000, Theorem 2) statistic $S(\beta _ {0}) := n\bar{g} _ {n}(\beta _ {0})^{\prime}\widehat{\Omega}(\beta _ {0})^{-1}\bar{g} _ {n}(\beta _ {0}) \xrightarrow{d} \chi _ {\ell}^{2}$ holds under $\sqrt{n}\bar{g} _ {n}(\beta _ {0}) \xrightarrow{d} \mathrm{N}(0, \Omega)$ and $\widehat{\Omega}(\beta _ {0}) \xrightarrow{p} \Omega \gt 0$ *without* any identification condition; if $\ell = \ell _ {n}$ grows with $n$, two-step GMM incurs an $O(\ell _ {n}/n)$ bias analyzed in Han and Phillips (2006, Theorem 3) and Newey and Windmeijer (2009, Theorem 3).

**Note.** Section 13.25 Nonlinear GMM. Source passage: Ch_13/Ch_13.md, lines 734-747; manuscript p. 432.

**Note (references).** (1) Hall, Peter, and C. C. Heyde (1980): *Martingale Limit Theory and Its Application*, Academic Press. · [DOI 10.1016/C2013-0-10818-5](https://doi.org/10.1016/C2013-0-10818-5) (2) Han, Chirok and Peter C. B. Phillips (2006): “GMM with many moment conditions,” *Econometrica*, 74, 147-192. · [DOI 10.1111/j.1468-0262.2006.00652.x](https://doi.org/10.1111/j.1468-0262.2006.00652.x) (3) Hansen, Lars Peter (1982): “Large sample properties of generalized method of moments estimators,” *Econometrica*, 50, 1029-1054. · [DOI 10.2307/1912775](https://doi.org/10.2307/1912775) (4) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (5) Newey, Whitney K. and Frank Windmeijer (2009): “Generalized method of moments with many weak moment conditions,” *Econometrica*, 77, 687-719. · [DOI 10.3982/ecta6224](https://doi.org/10.3982/ecta6224) (6) Stock, James H. and Jonathan H. Wright (2000): “GMM with weak identification,” *Econometrica,* 68, 1055-1096. · [DOI 10.1111/1468-0262.00151](https://doi.org/10.1111/1468-0262.00151)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch13/OveridTestsAndNonlinearGMM.lean#L3627-L4001)

---

### Definition (13.25 nonlinear GMM covariance matrix estimators)

**Depends on:** Definition (13.25 nonlinear GMM estimator and efficient weight matrix)

**Statement.**
The asymptotic covariance matrices can be estimated by sample counterparts of the population matrices. For the case of a general weight matrix,

$$
    \widehat{𝑽} _ {\beta}=\left(\widehat{𝑸}^{\prime} \widehat{𝑾} \widehat{𝑸}\right)^{-1}\left(\widehat{𝑸}^{\prime} \widehat{𝑾} \widehat{\Omega} \widehat{𝑾} \widehat{𝑸}\right)\left(\widehat{𝑸}^{\prime} \widehat{𝑾} \widehat{𝑸}\right)^{-1}
$$

where

$$
    \begin{gathered}
    \widehat{\Omega}=\frac{1}{n} \sum _ {i=1}^{n}\left(g _ {i}(\widehat{\beta})-\bar{g}\right)\left(g _ {i}(\widehat{\beta})-\bar{g}\right)^{\prime} \cr
    \bar{g}=n^{-1} \sum _ {i=1}^{n} g _ {i}(\widehat{\beta})
    \end{gathered}
$$

and

$$
    \widehat{𝑸}=\frac{1}{n} \sum _ {i=1}^{n} \frac{\partial}{\partial \beta^{\prime}} g _ {i}(\widehat{\beta}) .
$$

For the case of the iterated efficient weight matrix,

$$
    \widehat{𝑽} _ {\beta}=\left(\widehat{𝑸}^{\prime} \widehat{\Omega}^{-1} \widehat{𝑸}\right)^{-1} .
$$

**Note (addendum).** Mathematical completion: Under the regularity conditions of `Proposition 13.1` strengthened by the local quadratic envelope $𝔼[\sup _ {\beta \in \overline{B}(\beta _ {0}, r _ {0})}\Vert g _ {i}(\beta)\Vert^{2}] \lt \infty$, `Theorem 22.2` (ULLN) applied on $\overline{B}(\beta _ {0}, r _ {0})$ to $g _ {i}(\beta)g _ {i}(\beta)^{\prime}$, $g _ {i}(\beta)$, and $\frac{\partial}{\partial\beta^{\prime}}g _ {i}(\beta)$ together with $\widehat{\beta} \xrightarrow{p} \beta _ {0}$ yields $\widehat{\Omega} \xrightarrow{p} \Omega$ and $\widehat{𝑸} \xrightarrow{p} 𝑸$ (Newey and McFadden (1994, Theorem 4.5)). Whenever $𝑸^{\prime}𝑾𝑸$ is nonsingular (and ${\Omega \gt 0}$ for the efficient covariance $(\widehat{𝑸}^{\prime}\widehat{\Omega}^{-1}\widehat{𝑸})^{-1}$, which is valid for both two-step efficient and iterated GMM), $\widehat{𝑽} _ {\beta}$ is symmetric positive semidefinite and consistent for $𝑽 _ {\beta}$ w.p.a. 1.

**Note.** Section 13.25 Nonlinear GMM. Source passage: Ch_13/Ch_13.md, lines 751-776; manuscript p. 432-433.

**Note (references).** (1) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

---

### Procedure (13.26 standard GMM bootstrap)

**Depends on:** Definition 13.1

**Statement.**
The bootstrap for 2SLS (Section 12.23) can be used for GMM estimation. The standard bootstrap algorithm generates bootstrap samples by sampling the triplets ( $Y _ {i}^{\ast}, X _ {i}^{\ast}, Z _ {i}^{\ast}$ ) independently and with replacement from the original sample. The GMM estimator is applied to the bootstrap sample to obtain the bootstrap estimates $\widehat{\beta} _ {\mathrm{gmm}}^{\ast}$. This is repeated $B$ times to create a sample of $B$ bootstrap draws. Given these draws, bootstrap confidence intervals, including percentile, BC percentile, $\mathrm{BC} _ {a}$ and percentile-t, are calculated conventionally.

For variance and standard error estimation the same cautions apply as for 2SLS. It is difficult to know if the GMM estimator has a finite variance in a given application. It is best to avoid using the bootstrap to calculate standard errors. Instead, use the bootstrap for percentile and percentile-t confidence intervals.

**Note (addendum).** Mathematical completion: Two distinct mathematical pitfalls affect the naive pairs bootstrap in GMM: (1) *Infinite finite-sample moments*: Even under joint normality, just-identified IV ($\ell = k$) has Cauchy-like tails with $𝔼\Vert\widehat{\beta} _ {\mathrm{iv}}\Vert = \infty$ (`hansen_2022_probabilitystatistics :: Theorem 5.24`) and overidentified 2SLS lacks a finite variance when $\ell - k \lt 2$, while discrete bootstrap resampling with replacement assigns positive probability $\ge n^{1-n}$ to repeated-observation designs where $𝒁^{\ast\prime}𝑿^{\ast}$ or $\widehat{\Omega}^{\ast}$ is singular—explaining why quantile-based intervals outperform bootstrap moment/variance estimates. (2) *Failure of naive bootstrap orthogonality when* $\ell \gt k$: Conditional on the sample $𝒳 _ {n} = \lbrace(Y _ {i}, X _ {i}, Z _ {i})\rbrace _ {i=1}^{n}$, $𝔼^{\ast}[g _ {i}^{\ast}(\widehat{\beta} _ {\mathrm{gmm}})] = n^{-1}\sum _ {i=1}^{n}g _ {i}(\widehat{\beta} _ {\mathrm{gmm}}) = \bar{g} _ {n}(\widehat{\beta} _ {\mathrm{gmm}})$. When $\ell \gt k$, $\bar{g} _ {n}(\widehat{\beta} _ {\mathrm{gmm}}) = O _ {p}(n^{-1/2}) \ne 0$, so the naive empirical distribution $ℙ _ {n}^{\ast}$ violates the moment condition at $\widehat{\beta} _ {\mathrm{gmm}}$: naive studentized $\text{percentile-}t$ intervals lose their $O(n^{-1})$ Edgeworth refinement (Hall and Horowitz (1996, Section 2)), and the uncentered bootstrap $J$-statistic $n\bar{g} _ {n}^{\ast}(\widehat{\beta} _ {\mathrm{gmm}}^{\ast})^{\prime}\widehat{\Omega}^{\ast-1}\bar{g} _ {n}^{\ast}(\widehat{\beta} _ {\mathrm{gmm}}^{\ast})$ fails even at first order, converging conditionally to a noncentral $\chi _ {\ell - k}^{2}(J)$ law rather than $\chi _ {\ell - k}^{2}$!

**Note.** Section 13.26 Bootstrap for GMM. Source passage: Ch_13/Ch_13.md, lines 782-784; manuscript p. 433.

**Note (references).** (1) Hall, Peter and Joel L. Horowitz (1996): “Bootstrap critical values for tests based on generalized-method-of-moments estimation,” *Econometrica*, 64, 891-916. · [DOI 10.2307/2171849](https://doi.org/10.2307/2171849) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Definition (13.26 recentered GMM bootstrap)

**Depends on:** Procedure (13.26 standard GMM bootstrap), Definition 13.1, Definition (13.8 efficient GMM estimator), Definition (13.25 nonlinear GMM estimator and efficient weight matrix)

**Statement.**
When the model is overidentified, as discussed for 2SLS, bootstrap GMM inference will not achieve an asymptotic refinement unless the bootstrap estimator is recentered to satisfy the orthogonality condition. We now describe the recentering recommended by Hall and Horowitz (1996).

For linear GMM wth weight matrix $𝑾$ the recentered GMM bootstrap estimator is

$$
    \widehat{\beta} _ {\mathrm{gmm}}^{\ast \ast}=\left(𝑿^{\ast \prime} 𝒁^{\ast} 𝑾^{\ast} 𝒁^{\ast \prime} 𝑿^{\ast}\right)^{-1}\left(𝑿^{\ast \prime} 𝒁^{\ast} 𝑾^{\ast}\left(𝒁^{\ast \prime} 𝒀^{\ast}-𝒁^{\prime} \widehat{𝒆}\right)\right)
$$

where $𝑾^{\ast}$ is the bootstrap version of $𝑾$ and $\widehat{𝒆}=𝒀-𝑿 \widehat{\beta} _ {\mathrm{gmm}}$. For efficient GMM,

$$
    𝑾^{\ast}=\left(\frac{1}{n} \sum _ {i=1}^{n} \mkern0mu Z _ {i}^{\ast} \mkern0mu Z _ {i}^{\ast \prime}\left(Y _ {i}^{\ast}-X _ {i}^{\ast \prime} \widetilde{\beta}^{\ast}\right)^{2}\right)^{-1}
$$

for preliminary estimator $\widetilde{\beta}^{\ast}$.

For nonlinear GMM (Section 13.25) the bootstrap criterion function is modified. The recentered bootstrap criterion is

$$
    \begin{aligned}
    J^{\ast \ast}(\beta) & =n\left(\bar{g} _ {n}^{\ast}(\beta)-\bar{g} _ {n}\left(\widehat{\beta} _ {\mathrm{gmm}}\right)\right)^{\prime} 𝑾^{\ast}\left(\bar{g} _ {n}^{\ast}(\beta)-\bar{g} _ {n}\left(\widehat{\beta} _ {\mathrm{gmm}}\right)\right) \cr
    \bar{g} _ {n}^{\ast}(\beta) & =\frac{1}{n} \sum _ {i=1}^{n} g _ {i}^{\ast}(\beta)
    \end{aligned}
$$

where $\bar{g} _ {n}\left(\widehat{\beta} _ {\text {gmm }}\right)$ is from the sample not from the bootstrap data. The bootstrap estimator is

$$
    \widehat{\beta} _ {\mathrm{gmm}}^{\ast \ast}=\mathop{\mathrm{argmin}}\nolimits J^{\ast \ast}(\beta) .
$$

**Note (addendum).** Mathematical completion: Defining the recentered bootstrap moment vector $\widetilde{g} _ {i}^{\ast}(\beta) := g _ {i}^{\ast}(\beta) - \bar{g} _ {n}(\widehat{\beta} _ {\mathrm{gmm}})$ enforces exact conditional orthogonality $𝔼^{\ast}[\widetilde{g} _ {i}^{\ast}(\widehat{\beta} _ {\mathrm{gmm}}) \mid 𝒳 _ {n}] = n^{-1}\sum _ {i=1}^{n}g _ {i}(\widehat{\beta} _ {\mathrm{gmm}}) - \bar{g} _ {n}(\widehat{\beta} _ {\mathrm{gmm}}) = 0$ in every sample (Hall and Horowitz (1996, Section 2); an alternative is tilting empirical weights via empirical likelihood so $\sum _ {i=1}^{n}\widehat{p} _ {i}g _ {i}(\widehat{\beta} _ {\mathrm{gmm}}) = 0$, Brown and Newey (2002)). In linear IV, $\bar{g} _ {n}^{\ast}(\beta) - \bar{g} _ {n}(\widehat{\beta} _ {\mathrm{gmm}}) = n^{-1}(𝒁^{\ast\prime}𝒀^{\ast} - 𝒁^{\ast\prime}𝑿^{\ast}\beta - 𝒁^{\prime}\widehat{𝒆})$ since $n\bar{g} _ {n}(\widehat{\beta} _ {\mathrm{gmm}}) = 𝒁^{\prime}\widehat{𝒆}$, yielding the displayed closed form $\widehat{\beta} _ {\mathrm{gmm}}^{\ast\ast}$. Note a crucial higher-order detail for $𝑾^{\ast}$: while the printed uncentered formula $𝑾^{\ast} = (n^{-1}\sum _ {i=1}^{n}Z _ {i}^{\ast}Z _ {i}^{\ast\prime}(Y _ {i}^{\ast} - X _ {i}^{\ast\prime}\widetilde{\beta}^{\ast})^{2})^{-1}$ is first-order valid ($\bar{g} _ {n}(\widehat{\beta} _ {\mathrm{gmm}}) = O _ {p}(n^{-1/2}){}$), achieving Hall and Horowitz (1996, Theorem 1) $O(n^{-1})$ Edgeworth refinements for symmetric two-sided $\text{percentile-}t$ tests requires computing $\widetilde{\beta}^{\ast}$, $𝑾^{\ast}$, and the studentizing covariance matrix $\widehat{𝑽} _ {\beta}^{\ast\ast}$ from the *recentered* bootstrap moments $\widetilde{g} _ {i}^{\ast}(\beta)$ as well!

**Note.** Section 13.26 Bootstrap for GMM. Source passage: Ch_13/Ch_13.md, lines 786-815; manuscript p. 433.

**Note (references).** (1) Brown, Bryan W. and Whitney K. Newey (2002): “Generalized method of moments, efficient bootstrapping, and improved inference,” *Journal of Business and Economic Statistics*, 20, 507-517. · [DOI 10.1198/073500102288618649](https://doi.org/10.1198/073500102288618649) (2) Hall, Peter and Joel L. Horowitz (1996): “Bootstrap critical values for tests based on generalized-method-of-moments estimation,” *Econometrica*, 64, 891-916. · [DOI 10.2307/2171849](https://doi.org/10.2307/2171849)

---

### Definition (13.26 bootstrap GMM overidentification test)

**Depends on:** Definition (13.26 recentered GMM bootstrap), Definition (13.21 GMM overidentification statistic)

**Statement.**
The bootstrap can be used to calculate the p-value of the GMM overidentification test. For the GMM estimator with an efficient weight matrix the standard overidentification test is the Hansen $J$ statistic

$$
    J=n \bar{g} _ {n}\left(\widehat{\beta} _ {\mathrm{gmm}}\right)^{\prime} \widehat{\Omega}^{-1} \bar{g} _ {n}\left(\widehat{\beta} _ {\mathrm{gmm}}\right) .
$$

The recentered bootstrap analog is

$$
    J^{\ast \ast}=n\left(\bar{g} _ {n}^{\ast}\left(\widehat{\beta} _ {\mathrm{gmm}}^{\ast \ast}\right)-\bar{g} _ {n}\left(\widehat{\beta} _ {\mathrm{gmm}}\right)\right)^{\prime} \widehat{\Omega}^{\ast-1}\left(\bar{g} _ {n}^{\ast}\left(\widehat{\beta} _ {\mathrm{gmm}}^{\ast \ast}\right)-\bar{g} _ {n}\left(\widehat{\beta} _ {\mathrm{gmm}}\right)\right) .
$$

On each bootstrap sample $J^{\ast \ast}(b)$ is calculated and stored. The bootstrap p-value is

$$
    p^{\ast}=\frac{1}{B} \sum _ {b=1}^{B} \mathbb{1}\left\lbrace J^{\ast \ast}(b)\gt S\right\rbrace .
$$

This bootstrap p-value is asymptotically valid since $J^{\ast \ast}$ satisfies the overidentified moment conditions.

**Note (printed slip).** In the bootstrap p-value formula, the indicator compares $J^{\ast \ast}(b)$ against $S$; read $J$, the sample Hansen overidentification statistic defined immediately above.

**Note (addendum).** Mathematical completion: Reading $J$ for $S$ in $p^{\ast} = B^{-1}\sum _ {b=1}^{B}\mathbb{1}\lbrace J^{\ast\ast}(b) \gt J\rbrace$ (as noted in the printed-slip note), conditional validity follows from the triangular-array CLT (`Theorem 6.4`): under `Assumption 12.2`, conditional on $𝒳 _ {n}$, $\widetilde{g} _ {i}^{\ast}(\widehat{\beta} _ {\mathrm{gmm}}) := g _ {i}^{\ast}(\widehat{\beta} _ {\mathrm{gmm}}) - \bar{g} _ {n}(\widehat{\beta} _ {\mathrm{gmm}})$ ($i = 1, \dots, n$) are i.i.d. with $𝔼^{\ast}[\widetilde{g} _ {i}^{\ast}(\widehat{\beta} _ {\mathrm{gmm}})] = 0$ and conditional covariance $\widehat{\Omega}^{\ast}(\widehat{\beta} _ {\mathrm{gmm}}) = n^{-1}\sum _ {i=1}^{n}(g _ {i}(\widehat{\beta} _ {\mathrm{gmm}}) - \bar{g} _ {n}(\widehat{\beta} _ {\mathrm{gmm}}))(g _ {i}(\widehat{\beta} _ {\mathrm{gmm}}) - \bar{g} _ {n}(\widehat{\beta} _ {\mathrm{gmm}}))^{\prime} \xrightarrow{p} \Omega \gt 0$. Hence $\Omega^{-1/2}\sqrt{n}(\bar{g} _ {n}^{\ast}(\widehat{\beta} _ {\mathrm{gmm}}) - \bar{g} _ {n}(\widehat{\beta} _ {\mathrm{gmm}})) \xrightarrow{d^{\ast}} \mathrm{N}(0, 𝑰 _ {\ell})$ in probability, and repeating the `Theorem 13.14` projection expansion yields $\sup _ {x \in ℝ}\vert ℙ^{\ast}(J^{\ast\ast} \le x \mid 𝒳 _ {n}) - G _ {\ell - k}(x)\vert \xrightarrow{p} 0$ ($\ell \gt k$). Thus as $n \to \infty$ and $B \to \infty$, $p^{\ast} \xrightarrow{d} \mathrm{Uniform}(0, 1)$ under $ℍ _ {0}$ (asymptotic size $\alpha$), while under fixed alternatives $𝔼[Ze] \notin \mathop{\mathrm{col}}\nolimits(𝑸)$, $J \xrightarrow{p} +\infty$ whereas $J^{\ast\ast}$ still converges conditionally to $\chi _ {\ell - k}^{2}(\Omega _ {\ast}^{-1})$, ensuring $p^{\ast} \xrightarrow{p} 0$ (consistency); using recentered $\widehat{\Omega}^{\ast} = n^{-1}\sum _ {i=1}^{n}\widetilde{g} _ {i}^{\ast}(\widehat{\beta} _ {\mathrm{gmm}}^{\ast\ast})\widetilde{g} _ {i}^{\ast}(\widehat{\beta} _ {\mathrm{gmm}}^{\ast\ast})^{\prime}$ further delivers an $O(n^{-1})$ size refinement under smooth Cramér conditions (Hall and Horowitz (1996, Theorem 2)).

**Note.** Section 13.26 Bootstrap for GMM. Source passage: Ch_13/Ch_13.md, lines 817-835; manuscript p. 433-434.

**Note (references).** (1) Hall, Peter and Joel L. Horowitz (1996): “Bootstrap critical values for tests based on generalized-method-of-moments estimation,” *Econometrica*, 64, 891-916. · [DOI 10.2307/2171849](https://doi.org/10.2307/2171849)

---

### Definition (13.27 conditional moment equation model)

**Depends on:** Definition (13.2 moment equation model)

**Statement.**
In many contexts, an economic model implies conditional moment restriction of the form

$$
    𝔼\left[e _ {i}(\beta) \mid Z _ {i}\right]=0
$$

where $e _ {i}(\beta)$ is some $s \times 1$ function of the observation and the parameters. In many cases $s=1$. It turns out that this conditional moment restriction is more powerful than the unconditional moment equation model discussed throughout this chapter.

Given a conditional moment restriction an unconditional moment restriction can always be constructed. That is for any ${\ell \times 1}$ function $\phi(Z, \beta)$ we can set $g _ {i}(\beta)=\phi\left(Z _ {i}, \beta\right) e _ {i}(\beta)$ which satisfies $𝔼\left[g _ {i}(\beta)\right]=$ 0 and hence defines an unconditional moment equation model. The obvious problem is that the class of functions $\phi$ is infinite. Which should be selected?

**Note (addendum).** Mathematical completion: For general $s \ge 1$ where $e _ {i}(\beta) \in ℝ^{s}$ and $g _ {i}(\beta) = \phi(Z _ {i}, \beta)e _ {i}(\beta) \in ℝ^{\ell}$, matrix conformability requires $\phi(Z _ {i}, \beta)$ to be an $\ell \times s$ matrix of Borel functions of $Z _ {i}$ (reducing to an ${\ell \times 1}$ vector when $s = 1$). Assuming $𝔼\Vert e _ {i}(\beta _ {0})\Vert \lt \infty$, the conditional moment restriction $𝔼[e _ {i}(\beta _ {0}) \mid Z _ {i}] = 0$ $ℙ$-a.s. implies $𝔼[\phi(Z _ {i}, \beta _ {0})e _ {i}(\beta _ {0})] = 𝔼[\phi(Z _ {i}, \beta _ {0})𝔼[e _ {i}(\beta _ {0}) \mid Z _ {i}]] = 0$ by the Conditioning Theorem (`Theorem 2.3`, (2.8)) for every Borel $\phi$ with $𝔼\Vert\phi(Z _ {i}, \beta _ {0})e _ {i}(\beta _ {0})\Vert \lt \infty$; conversely, if $𝔼[\phi _ {m}(Z _ {i})e _ {i}(\beta _ {0})] = 0$ holds across a countable separating class $\lbrace\phi _ {m}\rbrace _ {m=1}^{\infty}$ whose span is dense in $L^{2}(P _ {Z})$ (when $𝔼\Vert e _ {i}(\beta _ {0})\Vert^{2} \lt \infty$; Bierens (1982, Theorem 1); Donald and Newey (2001)), then $𝔼[e _ {i}(\beta _ {0}) \mid Z _ {i}] = 0$ $ℙ$-a.s., explaining why conditional moment restrictions carry strictly stronger identifying and efficiency content than any fixed finite instrument list.

**Note.** Section 13.27 Conditional Moment Equation Models. Source passage: Ch_13/Ch_13.md, lines 839-845, 860-860; manuscript p. 434.

**Note (references).** (1) Bierens, Herman J. (1982): “Consistent model specification tests,” *Journal of Econometrics*, 20, 105-134. · [DOI 10.1016/0304-4076(82)90105-1](https://doi.org/10.1016/0304-4076%2882%2990105-1) (2) Donald, Stephen G. and Whitney K. Newey (2001): “Choosing the number of instruments,” *Econometrica*, 69, 1161-1191. · [DOI 10.1111/1468-0262.00238](https://doi.org/10.1111/1468-0262.00238)

---

### Definition (13.27 optimal instrument in conditional moment models)

**Depends on:** Definition (13.27 conditional moment equation model), Definition (13.2 moment equation model), Definition 13.1

**Statement.**
Another approach is to construct the **optimal instrument** which minimizes the asymptotic variance. The form was uncovered by Chamberlain (1987). Take the case $s=1$. Let

$$
    R _ {i}=𝔼\left[\left.\frac{\partial}{\partial \beta} e _ {i}(\beta) \right\rvert\thinspace Z _ {i}\right]
$$

and $\sigma _ {i}^{2}=𝔼\left[e _ {i}(\beta)^{2} \mid Z _ {i}\right]$. Then the optimal instrument is $A _ {i}=-\sigma _ {i}^{-2} R _ {i}$. The optimal moment is $g _ {i}(\beta)=$ $A _ {i} e _ {i}(\beta)$. Setting $g _ {i}(\beta)$ to be this choice (which is $k \times 1$, so is just-identified) yields the GMM estimator with lowest asymptotic variance. In practice $A _ {i}$ is unknown, but its form helps us think about construction of good instruments.

**Note (addendum).** Mathematical completion (complete matrix Cauchy–Schwarz proof of Chamberlain's optimal instrument and semiparametric efficiency bound for general $s \ge 1$): Let $e _ {i}(\beta) \in ℝ^{s}$ ($s \ge 1$) satisfy $𝔼[e _ {i}(\beta _ {0}) \mid Z _ {i}] = 0$ a.s., define the $s \times k$ conditional Jacobian $𝑫(Z _ {i}) := 𝔼[\frac{\partial}{\partial\beta^{\prime}}e _ {i}(\beta _ {0}) \mid Z _ {i}]$ (for $s = 1$, $R _ {i} = 𝑫(Z _ {i})^{\prime} \in ℝ^{k}$) and $s \times s$ conditional covariance $\boldsymbol{\Omega}(Z _ {i}) := 𝔼[e _ {i}(\beta _ {0})e _ {i}(\beta _ {0})^{\prime} \mid Z _ {i}]$ (for $s = 1$, $\sigma _ {i}^{2}$), and assume dominated conditional differentiability, $\boldsymbol{\Omega}(Z _ {i}) \gt 0$ a.s., and $𝑽 _ {\ast}^{-1} := 𝔼[𝑫(Z _ {i})^{\prime}\boldsymbol{\Omega}(Z _ {i})^{-1}𝑫(Z _ {i})] \gt 0$ finite. For any $\sigma(Z _ {i})$-measurable $\ell \times s$ instrument matrix $\phi(Z _ {i})$ ($\ell \ge k$) with $𝑸 _ {\phi} := 𝔼[\phi(Z _ {i})𝑫(Z _ {i})]$ of rank $k$ and $\boldsymbol{\Omega} _ {\phi} := 𝔼[\phi(Z _ {i})\boldsymbol{\Omega}(Z _ {i})\phi(Z _ {i})^{\prime}] \gt 0$ finite, `Theorem 13.5` shows its best GMM variance $(𝑸 _ {\phi}^{\prime}\boldsymbol{\Omega} _ {\phi}^{-1}𝑸 _ {\phi})^{-1}$ equals the just-identified variance $𝑽(𝑨) = (𝔼[𝑨(Z _ {i})𝑫(Z _ {i})])^{-1}𝔼[𝑨(Z _ {i})\boldsymbol{\Omega}(Z _ {i})𝑨(Z _ {i})^{\prime}] (𝔼[𝑫(Z _ {i})^{\prime}𝑨(Z _ {i})^{\prime}])^{-1}$ at $𝑨(Z _ {i}) := 𝑸 _ {\phi}^{\prime}\boldsymbol{\Omega} _ {\phi}^{-1}\phi(Z _ {i}) \in ℝ^{k \times s}$. Now compare any such $k \times s$ instrument $𝑨(Z _ {i})$ against Chamberlain's optimal instrument $𝑨 _ {\ast}(Z _ {i}) := -𝑫(Z _ {i})^{\prime}\boldsymbol{\Omega}(Z _ {i})^{-1}$ ($A _ {i} = -\sigma _ {i}^{-2}R _ {i}$ when $s = 1$), which has asymptotic variance $𝑽(𝑨 _ {\ast}) = 𝑽 _ {\ast}$: set $m _ {i} := 𝑨(Z _ {i})e _ {i}(\beta _ {0})$ and $m _ {i}^{\ast} := -𝑨 _ {\ast}(Z _ {i})e _ {i}(\beta _ {0}) = 𝑫(Z _ {i})^{\prime}\boldsymbol{\Omega}(Z _ {i})^{-1}e _ {i}(\beta _ {0})$. By `Theorem 2.1` (LIE) and `Theorem 2.3` (conditioning), $𝔼[m _ {i}m _ {i}^{\ast\prime}] = 𝔼[𝑨(Z _ {i})\boldsymbol{\Omega}(Z _ {i})\boldsymbol{\Omega}(Z _ {i})^{-1}𝑫(Z _ {i})] = 𝔼[𝑨(Z _ {i})𝑫(Z _ {i})]$ and $𝔼[m _ {i}^{\ast}m _ {i}^{\ast\prime}] = 𝑽 _ {\ast}^{-1}$! Defining the residual $U _ {i} := m _ {i} - 𝔼[m _ {i}m _ {i}^{\ast\prime}]𝑽 _ {\ast}m _ {i}^{\ast}$ gives $𝔼[U _ {i}m _ {i}^{\ast\prime}] = 0$, hence $𝔼[m _ {i}m _ {i}^{\prime}] = 𝔼[m _ {i}m _ {i}^{\ast\prime}]𝑽 _ {\ast}𝔼[m _ {i}^{\ast}m _ {i}^{\prime}] + 𝔼[U _ {i}U _ {i}^{\prime}]$ and $𝑽(𝑨) - 𝑽 _ {\ast} = (𝔼[𝑨(Z _ {i})𝑫(Z _ {i})])^{-1}𝔼[U _ {i}U _ {i}^{\prime}] (𝔼[𝑫(Z _ {i})^{\prime}𝑨(Z _ {i})^{\prime}])^{-1} \ge 0$ (Newey and McFadden (1994, Theorem 5.3); Newey and McFadden (1994, Result (the optimal instruments))), with equality iff $𝑨(Z _ {i}) = 𝑪𝑨 _ {\ast}(Z _ {i})$ a.s. for nonsingular $𝑪 \in ℝ^{k \times k}$. Moreover, Chamberlain (1987, Theorem 2) proves $𝑽 _ {\ast} = (𝔼[𝑫(Z _ {i})^{\prime}\boldsymbol{\Omega}(Z _ {i})^{-1}𝑫(Z _ {i})])^{-1}$ is the semiparametric efficiency bound across all regular estimators under $𝔼[e _ {i}(\beta _ {0}) \mid Z _ {i}] = 0$, feasibly attainable via nonparametric first-stage estimation (Newey (1990)).

**Note.** Chamberlain (1987) establishes that choosing $A _ {i} = -\sigma _ {i}^{-2} R _ {i}$ attains the minimum asymptotic variance under the conditional moment restriction $𝔼[e _ {i}(\beta) \mid Z _ {i}] = 0$. Section 13.27 Conditional Moment Equation Models. Source passage: Ch_13/Ch_13.md, lines 866-872; manuscript p. 434.

**Note (references).** (1) Chamberlain, Gary (1987): “Asymptotic efficiency in estimation with conditional moment restrictions,” *Journal of Econometrics*, 34, 305-334. · [DOI 10.1016/0304-4076(87)90015-7](https://doi.org/10.1016/0304-4076%2887%2990015-7) (2) Newey, Whitney K. (1990): “Efficient instrumental variables estimation of nonlinear models,” *Econometrica*, 58, 809-837. · [DOI 10.2307/2938351](https://doi.org/10.2307/2938351) (3) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

---

[Previous part](part_05.md) · End of [`ch13`](../ch13.md)
