[Econometrics: records](../README.md) / [`ch28`](../ch28.md) / part 6 of 7

### Definition (28.20 James-Stein estimator)

**Depends on:** Definition (28.19 Stein-Rule estimator)

**Statement.**
The minimizing choice for the shrinkage coefficient $c=K-2$ leads to what is commonly known as the **James-Stein estimator**

$$
    \widetilde{\theta}=\left(1-\frac{K-2}{\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}}\right) \widehat{\theta} .
$$

In practice $𝑽$ is unknown so we substitute an estimator $\widehat{𝑽}$. This leads to

$$
    \widetilde{\theta} _ {\mathrm{JS}}=\left(1-\frac{K-2}{\widehat{\theta}^{\prime} \widehat{𝑽}^{-1} \widehat{\theta}}\right) \widehat{\theta}
$$

which is fully feasible as it does not depend on unknowns or tuning parameters. The substitution of $\widehat{𝑽}$ for $𝑽$ can be justified by finite sample or asymptotic arguments.

**Referenced equations:**

$$
    \widetilde{\theta}=\left(1-\frac{c}{\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}}\right) \widehat{\theta} . \qquad (28.25)
$$

**Note (addendum).** Mathematical completion: Well-posedness of $\widetilde{\theta} _ {\mathrm{JS}}$ requires $\widehat{𝑽} \gt 0$ ($ℙ$-a.s. or w.p.a. 1) and $\widehat{\theta} \ne 0$. The two justifications for substituting $\widehat{𝑽}$ omitted in the text are (`hansen_2022_probabilitystatistics :: Definition (15.4 James-Stein estimator)`): (1) *Exact finite-sample normal regression*: if $\widehat{\theta} \sim \mathrm{N}(\theta, \sigma^{2}𝑽 _ {0})$ ($𝑽 _ {0} \gt 0$, $K \gt 2$) is independent of $ms^{2}/\sigma^{2} \sim \chi _ {m}^{2}$ ($m \gt 2$, e.g. $m = n - K$) with $\widehat{𝑽} = s^{2}𝑽 _ {0}$, conditioning on $\widehat{\theta}$ using $𝔼[s^{2}] = \sigma^{2}$ and $𝔼[s^{4}] = \frac{m + 2}{m}\sigma^{4}$ gives $\sigma^{-2}𝔼[(\widetilde{\theta} _ {a} - \theta)^{\prime}𝑽 _ {0}^{-1}(\widetilde{\theta} _ {a} - \theta)] = K - a(2(K - 2) - \frac{m + 2}{m}a)𝔼[\frac{\sigma^{2}}{\widehat{\theta}^{\prime}𝑽 _ {0}^{-1}\widehat{\theta}}]$ for $\widetilde{\theta} _ {a} = (1 - \frac{as^{2}}{\widehat{\theta}^{\prime}𝑽 _ {0}^{-1}\widehat{\theta}})\widehat{\theta}$, so $a _ {\mathrm{opt}} = \frac{m}{m + 2}(K - 2)$ is optimal and the plug-in $a = K - 2$ still strictly dominates $\widehat{\theta}$ whenever $m \gt 2$; and (2) *Asymptotic Pitman local drift*: under $\theta _ {n} = n^{-1/2}h$, $\sqrt{n}(\widehat{\theta} _ {n} - \theta _ {n}) \xrightarrow{d} \mathrm{N}(0, \boldsymbol{\Omega})$ ($\boldsymbol{\Omega} \gt 0$), and $n\widehat{𝑽} _ {n} \xrightarrow{p} \boldsymbol{\Omega}$, `Theorem 6.7` gives $\sqrt{n}\widetilde{\theta} _ {\mathrm{JS},n} \xrightarrow{d} (1 - \frac{K - 2}{Z^{\prime}\boldsymbol{\Omega}^{-1}Z})Z$ where $Z \sim \mathrm{N}(h, \boldsymbol{\Omega})$ satisfies $ℙ[Z = 0] = 0$.

**Note.** Defines the James-Stein estimator ($c=K-2$) for known $𝑽$ and its feasible counterpart $\widetilde{\theta} _ {\mathrm{JS}}$ using an estimated covariance matrix $\widehat{𝑽}$. Section 28.20 James-Stein Shrinkage Estimator. Source passage: Ch_28/Ch_28.md, lines 1025-1037; manuscript p. 897.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Definition (28.22 positive-part James-Stein estimator)

**Depends on:** Definition (28.20 James-Stein estimator)

**Statement.**
The simple James-Stein estimator has the odd property that it can "over-shrink". When $\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}\lt K-2$ then $\widetilde{\theta}$ has the opposite sign from $\widehat{\theta}$. This does not make sense and suggests that further improvements can be made. The standard solution is to use "positive-part" trimming by bounding the shrinkage weight (28.24) between zero and one. This estimator can be written as

$$
    \begin{aligned}
    \widetilde{\theta}^{+} & = \begin{cases}\tilde{\theta}, & \widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta} \geq K-2 \cr
    0, & \widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}\lt K-2\end{cases} \cr
    & =\left(1-\frac{K-2}{\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}}\right) _ {+} \widehat{\theta}
    \end{aligned}
$$

where $(a) _ {+}=\max [a, 0]$ is the "positive-part" function. Alternatively, it can be written as

$$
    \widetilde{\theta}^{+}=\widehat{\theta}-\left(\frac{K-2}{\hat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}}\right) _ {1} \widehat{\theta}
$$

where $(a) _ {1}=\min [a, 1]$

**Referenced equations:**

$$
    \widehat{w}=\frac{K}{\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}} . \qquad (28.24)
$$

**Note (addendum).** Mathematical completion: Note that the opening prose refers to bounding "the shrinkage weight (28.24)" (which has numerator $K$), whereas the displayed formulas trim the James–Stein weight $a := (K - 2)/(\widehat{\theta}^{\prime}𝑽^{-1}\widehat{\theta})$ (numerator $K - 2$). Assuming $𝑽 \gt 0$, for every $\widehat{\theta} \ne 0$ the identity $1 - \min[a, 1] = \max[1 - a, 0] = (1 - a) _ {+}$ confirms that all three representations coincide (`hansen_2022_probabilitystatistics :: Definition (15.7 positive-part James-Stein estimator)`), while setting $\widetilde{\theta}^{+} = 0$ on $\lbrace\widehat{\theta}^{\prime}𝑽^{-1}\widehat{\theta} \lt K - 2\rbrace$ removes the origin pole of $\widetilde{\theta}$, making $\widetilde{\theta}^{+}$ continuous and globally Lipschitz on $ℝ^{K}$. Nevertheless, because $\widetilde{\theta}^{+}$ is non-analytic along the kink ellipsoid $\lbrace\widehat{\theta}^{\prime}𝑽^{-1}\widehat{\theta} = K - 2\rbrace$, $\widetilde{\theta}^{+}$ itself remains inadmissible and is strictly dominated by smooth generalized Bayes estimators (Brown (1971); Strawderman (1971); Lehmann and Casella (1998, p. 357)).

**Note.** Defines the positive-part James-Stein estimator $\widetilde{\theta}^+$ by trimming the shrinkage factor at zero via $(a) _ +=\max[a,0]$ (equivalently capping the shrinkage weight at one via $(a) _ 1=\min[a,1]$). Section 28.22 Positive Part Estimator. Source passage: Ch_28/Ch_28.md, lines 1051-1067; manuscript p. 898.

**Note (references).** (1) Brown, L. D. (1971). "Admissible estimators, recurrent diffusions, and insoluble boundary value problems." The Annals of Mathematical Statistics, 42(3), 855-903. · [DOI 10.1214/aoms/1177693318](https://doi.org/10.1214/aoms/1177693318) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (3) Lehmann, Erich L. and George Casella (1998): *Theory of Point Estimation*, Second Edition, Springer. · [DOI 10.1007/b98854](https://doi.org/10.1007/b98854) (4) Strawderman, William E. (1971): “Proper Bayes minimax estimators of the multivariate normal mean,” *The Annals of Mathematical Statistics*, 42, 385-388. · [DOI 10.1214/aoms/1177693528](https://doi.org/10.1214/aoms/1177693528)

---

### Theorem 28.13

**Depends on:** Definition (28.2 weighted mean-squared error), Definition (28.20 James-Stein estimator), Definition (28.22 positive-part James-Stein estimator), Theorem 28.12, hansen_2022_probabilitystatistics :: Theorem 15.6

**Regime.** Exact finite-sample normal estimator $\widehat{\theta}\sim\mathrm{N}(\theta,𝑽)$ with $K\gt2$ and $𝑾=𝑽^{-1}$; inherited: Theorem 28.12.

**Delivers.** Strict uniform WMSE dominance $\mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}^+]\lt\mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}]$ of the positive-part James-Stein estimator over the unadjusted James-Stein estimator.

**Statement.**
**Theorem 28.13** Under the assumptions of Theorem 28.12

$$
    \text { wmse }\left[\widetilde{\theta}^{+}\right]\lt\text {wmse }[\widetilde{\theta}] . \qquad (28.26)
$$

**Proof.** Not proved in source. The book says: "For a proof see Theorem 15.6 of Probability and Statistics for Economists."

**Note (addendum).** Mathematical completion (valid reflection-symmetry proof of Baranchik (1964)): Note that the printed proof in `hansen_2022_probabilitystatistics :: Theorem 15.6` asserts a realisation-by-realisation inequality that fails whenever $\theta^{\prime}𝑽^{-1}\widehat{\theta} \lt -(K - 2 - \widehat{\theta}^{\prime}𝑽^{-1}\widehat{\theta})/2$ on $\lbrace\widehat{\theta}^{\prime}𝑽^{-1}\widehat{\theta} \lt K - 2\rbrace$. A valid proof (Baranchik (1964); Lehmann and Casella (1998, Theorem 5.5.4); Tsybakov (2009, Lemma 3.9)) sets $𝑽 \gt 0$, $K \gt 2$, $z = 𝑽^{-1/2}\widehat{\theta} \sim \mathrm{N}(\mu, 𝑰 _ {K})$ ($\mu = 𝑽^{-1/2}\theta$), and $Q _ {K} = \Vert z\Vert^{2}$. On $\lbrace Q _ {K} \ge K - 2\rbrace$, $\widetilde{\theta}^{+} = \widetilde{\theta}$, so the weighted loss difference $\Delta(z) := (\widetilde{\theta} - \theta)^{\prime}𝑽^{-1}(\widetilde{\theta} - \theta) - (\widetilde{\theta}^{+} - \theta)^{\prime}𝑽^{-1}(\widetilde{\theta}^{+} - \theta)$ vanishes; on the symmetric open ball $B := \lbrace z \in ℝ^{K} : 0 \lt \Vert z\Vert^{2} \lt K - 2\rbrace$, $\widetilde{\theta}^{+} = 0$ and $𝑽^{-1/2}\widetilde{\theta} = -(\frac{K - 2}{\Vert z\Vert^{2}} - 1)z$, so $\Delta(z) = \Vert z\Vert^{2}(\frac{K - 2}{\Vert z\Vert^{2}} - 1)^{2} + 2(\frac{K - 2}{\Vert z\Vert^{2}} - 1)(\mu^{\prime}z)$. For $K \gt 2$, both terms lie in $L^{1}$ since $\Vert z\Vert^{2}(\frac{K - 2}{\Vert z\Vert^{2}} - 1)^{2} \le (K - 2)^{2}\Vert z\Vert^{-2}$, $2(\frac{K - 2}{\Vert z\Vert^{2}} - 1)\vert\mu^{\prime}z\vert \le 2(K - 2)\Vert\mu\Vert\thinspace\Vert z\Vert^{-1}$, and $𝔼[\Vert z\Vert^{-2}] \lt \infty$. Because $K \gt 2$, $B$ has positive Gaussian probability and $\Vert z\Vert^{2}(\frac{K - 2}{\Vert z\Vert^{2}} - 1)^{2} \gt 0$ throughout $B$, giving $𝔼[\Vert z\Vert^{2}(\frac{K - 2}{\Vert z\Vert^{2}} - 1)^{2}\mathbb{1} _ {B}(z)] \gt 0$. For the second term, since $B = -B$, substituting $z \mapsto -z$ and averaging against $\phi(z - \mu) = (2\pi)^{-K/2}e^{-(\Vert z\Vert^{2} + \Vert\mu\Vert^{2})/2}e^{\mu^{\prime}z}$ yields $𝔼[2(\frac{K - 2}{\Vert z\Vert^{2}} - 1)(\mu^{\prime}z)\mathbb{1} _ {B}(z)] = 2(2\pi)^{-K/2}e^{-\Vert\mu\Vert^{2}/2}\int _ {B}(\frac{K - 2}{\Vert z\Vert^{2}} - 1)e^{-\Vert z\Vert^{2}/2}(\mu^{\prime}z)\sinh(\mu^{\prime}z)\thinspace dz \ge 0$ since $\frac{K - 2}{\Vert z\Vert^{2}} - 1 \gt 0$ on $B$ and $u\sinh u \ge 0$ for all $u \in ℝ$. Adding the two expectations proves $\mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}^{+}] \lt \mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}]$ for all $\theta \in ℝ^{K}$ (with exact closed-form chi-square CDF representation proved via Lipschitz regularization across $\lbrace Q _ {K} = K - 2\rbrace$ in `hansen_2022_probabilitystatistics :: Theorem 15.7`).

**Note.** Section 28.22 Positive Part Estimator. Source passage: Ch_28/Ch_28.md, lines 1073-1077; manuscript p. 898.

**Note (references).** (1) Baranchik, Alvin J. (1964): “Multiple regression and estimation of the mean of a multivariate normal distribution,” Technical Report 51, Department of Statistics, Stanford University. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (3) Lehmann, Erich L. and George Casella (1998): *Theory of Point Estimation*, Second Edition, Springer. · [DOI 10.1007/b98854](https://doi.org/10.1007/b98854) (4) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch28/PositivePartRisk.lean#L42-L387)

---

### Definition (28.23 restricted James-Stein shrinkage estimator)

**Depends on:** Definition (28.22 positive-part James-Stein estimator)

**Statement.**
Let $\widehat{\theta} \sim \mathrm{N}(\theta, 𝑽)$ be the original estimator, for example a set of regression coefficient estimates. The normality assumption is used for the exact theory but can be justified based on an asymtotic approximation as well. The researcher considers a set of $q\gt2$ linear restrictions which can be written as $𝑹^{\prime} \theta=𝒓$ where $𝑹$ is $K \times q$ and $𝒓$ is $q \times 1$. A minimum distance estimator for $\theta$ is

$$
    \widehat{\theta} _ {𝑹}=\widehat{\theta}-𝑽 𝑹\left(𝑹^{\prime} 𝑽 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\theta}-𝒓\right) .
$$

The James-Stein estimator with positive-part trimming is

$$
    \widetilde{\theta}^{+}=\widehat{\theta}-\left(\frac{q-2}{\left(\widehat{\theta}-\widehat{\theta} _ {𝑹}\right)^{\prime} 𝑽^{-1}\left(\widehat{\theta}-\widehat{\theta} _ {𝑹}\right)}\right) _ {1}\left(\widehat{\theta}-\widehat{\theta} _ {𝑹}\right) .
$$

The function $(a) _ {1}=\min [a, 1]$ bounds the shrinkage weight below one.

In practice the covariance matrix $𝑽$ is unknown so it is replaced by an estimator $\widehat{𝑽}$. Thus the feasible version of the estimators equal

$$
    \widehat{\theta} _ {𝑹}=\widehat{\theta}-\widehat{𝑽} 𝑹\left(𝑹^{\prime} \widehat{𝑽} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\theta}-𝒓\right)
$$

and

$$
    \widetilde{\theta}^{+}=\widehat{\theta}-\left(\frac{q-2}{J}\right) _ {1}\left(\widehat{\theta}-\widehat{\theta} _ {𝑹}\right) \qquad (28.27)
$$

where

$$
    J=\left(\widehat{\theta}-\widehat{\theta} _ {𝑹}\right)^{\prime} \widehat{𝑽}^{-1}\left(\widehat{\theta}-\widehat{\theta} _ {𝑹}\right) .
$$

In linear regression we have some very convenient simplifications available. In general, $\widehat{𝑽}$ can be a heteroskedastic-robust or cluster-robust covariance matrix estimator. However, if the dimension $K$ of the unrestricted estimator is quite large or has sparse dummy variables then these covariance matrix estimators are ill-behaved and it may be better to use a classical covariance matrix estimator to perform the shrinkage. If this is done then $\widehat{𝑽}=\left(𝑿^{\prime} 𝑿\right)^{-1} s^{2}, \widehat{\theta} _ {𝑹}$ is the constrained least squares estimator (in most applications the least squares estimator of the short regression) and $J$ is a conventional (homoskedastic) Wald statistic for a test of the restrictions. We can write the latter in F statistic form

$$
    J=\frac{n\left(\widehat{\sigma} _ {R}^{2}-\widehat{\sigma}^{2}\right)}{s^{2}} \qquad (28.28)
$$

where $\widehat{\sigma} _ {R}^{2}$ and $\widehat{\sigma}^{2}$ are the least squares error variance estimators from the restricted and unrestricted models. The shrinkage weight $((q-2) / J) _ {1}$ can be easily calculated from standard regression output.

**Note (addendum).** Mathematical completion: Well-posedness requires $𝑽 \gt 0$ (and $\widehat{𝑽} \gt 0$ in the feasible version) together with full column rank $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$ ($2 \lt q \le K$), ensuring $𝑹^{\prime}𝑽𝑹 \gt 0$ and $𝑹^{\prime}\widehat{𝑽}𝑹 \gt 0$ are invertible (`Definition (8.8 efficient minimum distance estimator)`), with convention $((q - 2)/J) _ {1} := 1$ at $J = 0$ so $\widetilde{\theta}^{+} = \widehat{\theta} _ {𝑹}$ continuously on $\lbrace 𝑹^{\prime}\widehat{\theta} = 𝒓\rbrace$. Substituting $\widehat{\theta} - \widehat{\theta} _ {𝑹} = \widehat{𝑽}𝑹(𝑹^{\prime}\widehat{𝑽}𝑹)^{-1}(𝑹^{\prime}\widehat{\theta} - 𝒓)$ into $J = (\widehat{\theta} - \widehat{\theta} _ {𝑹})^{\prime}\widehat{𝑽}^{-1}(\widehat{\theta} - \widehat{\theta} _ {𝑹})$ simplifies $J$ directly to the Wald statistic $(𝑹^{\prime}\widehat{\theta} - 𝒓)^{\prime}(𝑹^{\prime}\widehat{𝑽}𝑹)^{-1}(𝑹^{\prime}\widehat{\theta} - 𝒓)$ (`Definition (9.9 Wald statistic)`). In linear regression with $\mathop{\mathrm{rank}}\nolimits(𝑿) = K \lt n$, $s^{2} \gt 0$, and $\widehat{𝑽} = s^{2}(𝑿^{\prime}𝑿)^{-1}$, $\widehat{\theta} _ {𝑹}$ is the constrained least squares estimator $\widetilde{\beta} _ {\mathrm{cls}}$, and least squares orthogonality $𝑿^{\prime}(𝒀 - 𝑿\widehat{\theta}) = 0$ (`Theorem 8.1`) gives $n(\widehat{\sigma} _ {R}^{2} - \widehat{\sigma}^{2}) = \Vert 𝒀 - 𝑿\widehat{\theta} _ {𝑹}\Vert^{2} - \Vert 𝒀 - 𝑿\widehat{\theta}\Vert^{2} = (\widehat{\theta} - \widehat{\theta} _ {𝑹})^{\prime}(𝑿^{\prime}𝑿)(\widehat{\theta} - \widehat{\theta} _ {𝑹}) = s^{2}J$, verifying (28.28).

**Note.** Defines the linear-restriction minimum distance estimator $\widehat{\theta} _ {𝑹}$ for $𝑹'\theta=𝒓$ ($q$ restrictions), the positive-part James-Stein estimator $\widetilde{\theta}^+$ shrinking $\widehat{\theta}$ towards $\widehat{\theta} _ {𝑹}$ ($\text{known-}𝑽$ and feasible $J$-statistic forms (28.27)), and the homoskedastic regression $J$-statistic formula (28.28). Section 28.23 Shrinkage Towards Restrictions. Source passage: Ch_28/Ch_28.md, lines 1102-1114, 1124-1140, 1146-1152; manuscript p. 899-900.

---

### Theorem 28.14

**Depends on:** Definition (28.2 weighted mean-squared error), Definition (28.23 restricted James-Stein shrinkage estimator), Theorem 28.12

**Regime.** Exact finite-sample normal estimator $\widehat{\theta}\sim\mathrm{N}(\theta,𝑽)$ shrunk towards $q\gt2$ linear restrictions $𝑹'\theta=𝒓$ with $𝑾=𝑽^{-1}$; inherited: Theorem 28.12.

**Delivers.** Uniform WMSE dominance of the restricted positive-part James-Stein estimator when the number of restrictions satisfies $q\gt2$.

**Statement.**
**Theorem 28.14** Under the assumptions of Theorem 28.12, if $q\gt2$ then

$$
    \text { wmse }\left[\widetilde{\theta}^{+}\right]\lt\text {wmse }[\widetilde{\theta}] .
$$

**Proof.** Not proved in source.

**Note (printed slip).** The display prints $\mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}^+]\lt\mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}]$, although $\widetilde{\theta}$ is not defined in Section 28.23; the accompanying discussion in Section 28.23 interprets the theorem as dominance over the original unrestricted estimator $\widehat{\theta}$ (read $\mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}^+]\lt\mathop{\mathrm{wmse}}\nolimits[\widehat{\theta}]$, or note that Exercise 28.8 uses $\widetilde{\theta}$ for the unadjusted restricted Stein estimator, which also satisfies $\mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}^+]\lt\mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}]\lt\mathop{\mathrm{wmse}}\nolimits[\widehat{\theta}]$).

**Note (addendum).** Mathematical completion (omitted proof via orthogonal subspace decomposition): Assume $\widehat{\theta} \sim \mathrm{N}(\theta, 𝑽)$ with $𝑽 \gt 0$, $𝑹 \in ℝ^{K \times q}$ with $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$ and $2 \lt q \le K$, $𝒓 \in ℝ^{q}$, and $𝑾 = 𝑽^{-1}$, and let $\widetilde{\theta} := \widehat{\theta} - \frac{q - 2}{(\widehat{\theta} - \widehat{\theta} _ {𝑹})^{\prime}𝑽^{-1}(\widehat{\theta} - \widehat{\theta} _ {𝑹})}(\widehat{\theta} - \widehat{\theta} _ {𝑹})$ denote the unadjusted restricted Stein-Rule estimator (clarifying the printed slip noted above; Judge and Bock (1978, Chapter 10)). Set $Z := 𝑽^{-1/2}\widehat{\theta} \sim \mathrm{N}(\mu, 𝑰 _ {K})$ ($\mu = 𝑽^{-1/2}\theta$), $\boldsymbol{\Pi} := 𝑽^{1/2}𝑹(𝑹^{\prime}𝑽𝑹)^{-1}𝑹^{\prime}𝑽^{1/2}$ (symmetric idempotent orthogonal projection of rank $\mathop{\mathrm{tr}}\nolimits(\boldsymbol{\Pi}) = q$), and $z _ {0} := 𝑽^{1/2}𝑹(𝑹^{\prime}𝑽𝑹)^{-1}𝒓 \in \mathop{\mathrm{col}}\nolimits(\boldsymbol{\Pi})$. Choose an orthogonal matrix $𝑯 = [𝑯 _ {1}, 𝑯 _ {2}] \in ℝ^{K \times K}$ ($𝑯^{\prime}𝑯 = 𝑰 _ {K}$) with $𝑯 _ {1} \in ℝ^{K \times q}$ spanning $\mathop{\mathrm{col}}\nolimits(\boldsymbol{\Pi})$ ($\boldsymbol{\Pi} = 𝑯 _ {1}𝑯 _ {1}^{\prime}$, $𝑰 _ {K} - \boldsymbol{\Pi} = 𝑯 _ {2}𝑯 _ {2}^{\prime}$). Then $U _ {1} := 𝑯 _ {1}^{\prime}(Z - z _ {0}) \sim \mathrm{N}(\nu _ {1}, 𝑰 _ {q})$ ($\nu _ {1} = 𝑯 _ {1}^{\prime}(\mu - z _ {0})$, $\Vert\nu _ {1}\Vert^{2} = (𝑹^{\prime}\theta - 𝒓)^{\prime}(𝑹^{\prime}𝑽𝑹)^{-1}(𝑹^{\prime}\theta - 𝒓) =: \lambda _ {𝑹}$) and $U _ {2} := 𝑯 _ {2}^{\prime}(Z - \mu) \sim \mathrm{N}(0, 𝑰 _ {K-q})$, with $𝑽^{-1/2}(\widehat{\theta} - \widehat{\theta} _ {𝑹}) = \boldsymbol{\Pi}Z - z _ {0} = 𝑯 _ {1}U _ {1}$ and $Q _ {q} := (\widehat{\theta} - \widehat{\theta} _ {𝑹})^{\prime}𝑽^{-1}(\widehat{\theta} - \widehat{\theta} _ {𝑹}) = \Vert U _ {1}\Vert^{2} \sim \chi _ {q}^{2}(\lambda _ {𝑹})$. By $𝑯 _ {1}^{\prime}𝑯 _ {2} = 0$, $𝑽^{-1/2}(\widetilde{\theta} - \theta) = 𝑯 _ {1}[(1 - \frac{q - 2}{\Vert U _ {1}\Vert^{2}})U _ {1} - \nu _ {1}] + 𝑯 _ {2}U _ {2}$ and $𝑽^{-1/2}(\widetilde{\theta}^{+} - \theta) = 𝑯 _ {1}[(1 - \frac{q - 2}{\Vert U _ {1}\Vert^{2}}) _ {+}U _ {1} - \nu _ {1}] + 𝑯 _ {2}U _ {2}$, so Pythagorean orthogonality splits the risks additively: $\mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}] = 𝔼\Vert(1 - \frac{q - 2}{\Vert U _ {1}\Vert^{2}})U _ {1} - \nu _ {1}\Vert^{2} + (K - q) = K - (q - 2)^{2}𝔼[Q _ {q}^{-1}] \lt K = \mathop{\mathrm{wmse}}\nolimits[\widehat{\theta}]$ by `Theorem 28.12` on $ℝ^{q}$ ($q \gt 2$), and $\mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}^{+}] = 𝔼\Vert(1 - \frac{q - 2}{\Vert U _ {1}\Vert^{2}}) _ {+}U _ {1} - \nu _ {1}\Vert^{2} + (K - q) \lt \mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}] \lt \mathop{\mathrm{wmse}}\nolimits[\widehat{\theta}]$ by `Theorem 28.13` on $ℝ^{q}$. For the feasible estimator (28.27) under Pitman local misspecification $𝑹^{\prime}\theta _ {n} - 𝒓 = n^{-1/2}\delta$ and general quadratic loss weight $𝑾 \ge 0$, Hansen (2016, Theorem 1) and Hansen (2016, Theorem 2) establish uniform asymptotic risk dominance over $\widehat{\theta}$ whenever $\mathop{\mathrm{tr}}\nolimits(𝑽^{\ast}𝑾) \gt 2\lambda _ {\max}(𝑽^{\ast}𝑾)$ where $𝑽^{\ast} = 𝑽𝑹(𝑹^{\prime}𝑽𝑹)^{-1}𝑹^{\prime}𝑽$.

**Note.** Section 28.23 Shrinkage Towards Restrictions. Source passage: Ch_28/Ch_28.md, lines 1116-1120; manuscript p. 900.

**Note (references).** (1) Hansen, Bruce E. (2016): “Efficient shrinkage in parametric models,” *Journal of Econometrics*, 190, 115-132. · [DOI 10.1016/j.jeconom.2015.09.003](https://doi.org/10.1016/j.jeconom.2015.09.003) (2) Judge, George G. and M. E. Bock (1978): *The Statistical Implications of Pre-Test and Stein-Rule Estimators in Econometrics*, North-Holland. · [ISBN 0-7204-0729-X](https://openlibrary.org/isbn/072040729X)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch28/RestrictedShrinkage.lean#L172-L344). Also: [`theorem_28_14`](../../../lean/Hansen_METRICS/Ch28/RestrictedShrinkage.lean#L28-L170)

---

### Definition (28.24 group James-Stein estimator)

**Depends on:** Definition (28.22 positive-part James-Stein estimator)

**Statement.**
The James-Stein estimator can be applied to groups (blocks) of parameters. Suppose we have the parameter vector $\theta=\left(\theta _ {1}, \theta _ {2}, \ldots, \theta _ {G}\right)$ partitioned into $G$ groups each of dimension $K _ {g} \geq 3$. We have a standard estimator $\widehat{\theta}=\left(\widehat{\theta} _ {1}, \widehat{\theta} _ {2}, \ldots, \widehat{\theta} _ {G}\right)$ (for example, least squares regression or MLE) with covariance matrix $𝑽$. The group James-Stein estimator is

$$
    \begin{aligned}
    \widetilde{\theta} & =\left(\widetilde{\theta} _ {1}, \widetilde{\theta} _ {2}, \ldots, \widetilde{\theta} _ {G}\right) \cr
    \widetilde{\theta} _ {g} & =\widehat{\theta} _ {g}\left(1-\frac{K _ {g}-2}{\widehat{\theta} _ {g}^{\prime} 𝑽 _ {g}^{-1} \widehat{\theta} _ {g}}\right) _ {+}
    \end{aligned}
$$

where $𝑽 _ {g}$ is the $g^{t h}$ diagonal block of $𝑽$. A feasible version of the estimator replaces $𝑽$ with $\widehat{𝑽}$ and $𝑽 _ {g}$ with $\widehat{𝑽} _ {g}$.

**Note (addendum).** Mathematical completion: Partitioning $\theta \in ℝ^{K}$ into $G \ge 1$ blocks of dimensions $K _ {1}, \dots, K _ {G} \ge 3$ ($\sum _ {g=1}^{G}K _ {g} = K$), if the full covariance matrix satisfies $𝑽 \gt 0$ (or $\widehat{𝑽} \gt 0$), then every principal diagonal block $𝑽 _ {g} \in ℝ^{K _ {g} \times K _ {g}}$ ($\widehat{𝑽} _ {g}$) is automatically symmetric positive definite ($𝑽 _ {g} \gt 0$; Horn and Johnson (2012, Observation 7.1.2)), so $𝑽 _ {g}^{-1}$ exists and each $\widetilde{\theta} _ {g}$ is continuous and globally Lipschitz on $ℝ^{K _ {g}}$ (compare blockwise Stein shrinkage in Tsybakov (2009, Definition 3.5) and Tsybakov (2009, Theorem 3.4)).

**Note.** Defines the blockwise positive-part group James-Stein estimator $\widetilde{\theta}=(\widetilde{\theta} _ 1,\ldots,\widetilde{\theta} _ G)$ across $G$ parameter blocks of dimensions $K _ g\geq 3$, along with its feasible plug-in version. Section 28.24 Group James-Stein. Source passage: Ch_28/Ch_28.md, lines 1156-1165; manuscript p. 900-901.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)

---

### Theorem 28.15

**Depends on:** Definition (28.2 weighted mean-squared error), Definition (28.24 group James-Stein estimator), Theorem 28.12, Theorem 28.13

**Regime.** Exact finite-sample normal estimator $\widehat{\theta}\sim\mathrm{N}(\theta,𝑽)$ partitioned into $G$ blocks with $K _ g\gt2$ for all $g=1,\ldots,G$, under separable block-diagonal weight matrix $𝑾=\mathop{\mathrm{diag}}\nolimits(𝑽 _ 1^{-1},\ldots,𝑽 _ G^{-1})$; inherited: Theorem 28.12.

**Delivers.** Strict uniform WMSE dominance $\mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}]\lt\mathop{\mathrm{wmse}}\nolimits[\widehat{\theta}]$ of the group James-Stein estimator over $\widehat{\theta}$.

**Statement.**
**Theorem 28.15** Under the assumptions of Theorem 28.12, if WMSE is defined with respect to $𝑾=\mathop{\mathrm{diag}}\nolimits\left(𝑽 _ {1}^{-1}, \ldots, 𝑽 _ {G}^{-1}\right)$ and $K _ {g}\gt2$ for all $g=1, \ldots, G$ then

$$
    \text { wmse }[\widetilde{\theta}]\lt\mathop{\mathrm{wmse}}\nolimits[\widehat{\theta}] .
$$

**Proof.**
The proof is a simple extension of the classical James-Stein theory. The block diagonal structure of $𝑾$ means that the WMSE is the sum of the WMSE of each group. The classical James-Stein theory can be applied to each group finding that the WMSE is reduced by shrinkage group-by-group. Thus the total WMSE is reduced by shrinkage.

**Note (addendum).** Mathematical completion: Assume $\widehat{\theta} \sim \mathrm{N}(\theta, 𝑽)$ with $𝑽 \gt 0$, $G \ge 1$, $\sum _ {g=1}^{G}K _ {g} = K$ with $K _ {g} \gt 2$ for every $g = 1, \dots, G$, and $𝑾 = \mathop{\mathrm{diag}}\nolimits(𝑽 _ {1}^{-1}, \dots, 𝑽 _ {G}^{-1})$. Crucially, mutual independence of $\widehat{\theta} _ {1}, \dots, \widehat{\theta} _ {G}$ across groups is *not* required: even when off-diagonal covariance blocks $𝑽 _ {gh} = \mathop{\mathrm{cov}}\nolimits(\widehat{\theta} _ {g}, \widehat{\theta} _ {h})$ ($g \ne h$) are non-zero, each marginal block satisfies $\widehat{\theta} _ {g} \sim \mathrm{N}(\theta _ {g}, 𝑽 _ {g})$ (`Theorem 5.2`) with $𝑽 _ {g} \gt 0$ (Horn and Johnson (2012, Observation 7.1.2)), and block-diagonality of $𝑾$ gives $(\widetilde{\theta} - \theta)^{\prime}𝑾(\widetilde{\theta} - \theta) = \sum _ {g=1}^{G}(\widetilde{\theta} _ {g} - \theta _ {g})^{\prime}𝑽 _ {g}^{-1}(\widetilde{\theta} _ {g} - \theta _ {g})$. By linearity of expectation (which holds regardless of cross-group dependence), $\mathop{\mathrm{wmse}}\nolimits _ {𝑾}[\widetilde{\theta}] = \sum _ {g=1}^{G}𝔼[(\widetilde{\theta} _ {g} - \theta _ {g})^{\prime}𝑽 _ {g}^{-1}(\widetilde{\theta} _ {g} - \theta _ {g})] \lt \sum _ {g=1}^{G}K _ {g} = \mathop{\mathrm{wmse}}\nolimits _ {𝑾}[\widehat{\theta}]$, applying `Theorem 28.12` and `Theorem 28.13` to each block $g$. Conversely, separability of $𝑾$ cannot be dropped when $𝑽 _ {gh} \ne 0$: under full inverse-covariance loss $𝑾 = 𝑽^{-1}$ with $G = 2$, $K _ {1} = K _ {2} = 3$, $\theta _ {1} = 0$, $\Vert\theta _ {2}\Vert \to \infty$, and

$$
    𝑽 = \begin{pmatrix}1 & \rho \cr \rho & 1\end{pmatrix} \otimes 𝑰 _ {3}
$$

as ${\rho \uparrow 1}$, $\widetilde{\theta} _ {1}$ shrinks $\widehat{\theta} _ {1}$ while $\widetilde{\theta} _ {2} \approx \widehat{\theta} _ {2}$, destroying common-noise cancellation in $(\widetilde{\theta} - \theta)^{\prime}𝑽^{-1}(\widetilde{\theta} - \theta)$ and sending risk above $K = 6$.

**Note.** The argument is given in the paragraph immediately following the statement box, decomposing total WMSE across the block-diagonal weight matrix into the sum of group WMSEs and applying positive-part James-Stein dominance to each group. Section 28.24 Group James-Stein. Source passage: Ch_28/Ch_28.md, lines 1173-1177; proof lines 1179-1179; manuscript p. 901.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch28/GroupShrinkage.lean#L58-L124)

---

### Definition 28.4

**Depends on:** none

**Statement.**
**Definition 28.4 Probability Simplex.** The set $𝒮 \subset ℝ^{M}$ of vectors such that $\sum _ {m=1}^{M} w _ {m}=1$ and $w _ {i} \geq 1$ for $i=1, \ldots, M$.

**Note (printed slip).** The statement prints $w _ i \geq 1$ for $i=1,\ldots,M$ alongside $\sum _ {m=1}^M w _ m=1$, which would make $𝒮$ empty whenever $M\geq 2$; read $w _ m \geq 0$ for $m=1,\ldots,M$ (non-negative weights summing to one).

**Note (addendum).** Mathematical completion: With $w _ {i} \ge 1$ corrected to $w _ {m} \ge 0$ ($m = 1, \dots, M$, $M \ge 1$) per the printed-slip note, the probability simplex $𝒮 = \lbrace w \in ℝ^{M} : \sum _ {m=1}^{M}w _ {m} = 1,\thinspace w _ {m} \ge 0 \text{ for all } m\rbrace$ is nonempty, convex, and compact in $ℝ^{M}$ (closed and bounded in $[0, 1]^{M}$), equals the convex hull $\mathop{\mathrm{conv}}\nolimits\lbrace e _ {1}, \dots, e _ {M}\rbrace$ of the $M$ standard basis vectors (its extreme points, corresponding to pure model selection), and is affinely homeomorphic to the $(M - 1)$-dimensional unit simplex $\lbrace w _ {1:M-1} \in ℝ _ {+}^{M-1} : \sum _ {m=1}^{M-1}w _ {m} \le 1\rbrace$ via $w _ {M} = 1 - \sum _ {m=1}^{M-1}w _ {m}$.

**Note.** Section 28.26 Model Averaging. Source passage: Ch_28/Ch_28.md, lines 1234-1234; manuscript p. 905.

---

### Definition (28.26 model averaging estimator and equal weighting)

**Depends on:** Definition 28.4

**Statement.**
Given a weight vector we define the **averaging estimator**

$$
    \widehat{\theta}(w)=\sum _ {m=1}^{M} w _ {m} \widehat{\theta} _ {m} . \qquad (28.29)
$$

One simple method is **equal weighting**. This is achieved by setting $w _ {m}=1 / M$ and results in the estimator

$$
    \widehat{\theta}^{\ast}=\frac{1}{M} \sum _ {m=1}^{M} \widehat{\theta} _ {m} .
$$

**Note (addendum).** Mathematical completion: Forming $\widehat{\theta}(w) = \sum _ {m=1}^{M}w _ {m}\widehat{\theta} _ {m}$ requires all $\widehat{\theta} _ {m}$ to take values in a common vector space $ℝ^{p}$ (either by padding excluded submodel coordinates with zeros in the encompassing $K$-parameter space or by mapping each model to a common focus vector/fitted vector). For deterministic $w \in 𝒮$ ($𝟏 _ {M}^{\prime}w = 1$) when $𝔼\Vert\widehat{\theta} _ {m}\Vert^{2} \lt \infty$, $\widehat{\theta}(w) - \theta = \sum _ {m=1}^{M}w _ {m}(\widehat{\theta} _ {m} - \theta)$ gives $\mathop{\mathrm{wmse}}\nolimits _ {𝑾}[\widehat{\theta}(w)] = w^{\prime}\boldsymbol{\Psi}w$ where $\Psi _ {m\ell} := 𝔼[(\widehat{\theta} _ {m} - \theta)^{\prime}𝑾(\widehat{\theta} _ {\ell} - \theta)] = \mathop{\mathrm{tr}}\nolimits(𝑾\mathop{\mathrm{cov}}\nolimits(\widehat{\theta} _ {m}, \widehat{\theta} _ {\ell})) + b _ {m}^{\prime}𝑾b _ {\ell}$ ($b _ {m} = 𝔼[\widehat{\theta} _ {m}] - \theta$, $\boldsymbol{\Psi} \ge 0$). Justifying the text's oracle claim in Section 28.26: since $e _ {M} \in 𝒮$ recovers the full-model estimator $\widehat{\theta} _ {M}$, $\min _ {w \in 𝒮}w^{\prime}\boldsymbol{\Psi}w \le \Psi _ {MM} = \mathop{\mathrm{wmse}}\nolimits _ {𝑾}[\widehat{\theta} _ {M}]$ holds always, and the inequality is *strict* ($\lt$) whenever $\exists m \lt M$ with $\Psi _ {mM} \lt \Psi _ {MM}$ (since $\frac{d}{dt}[(1 - t)^{2}\Psi _ {MM} + 2t(1 - t)\Psi _ {mM} + t^{2}\Psi _ {mm}]\big\vert _ {t=0^{+}} = 2(\Psi _ {mM} - \Psi _ {MM}) \lt 0$); in particular, if $\widehat{\theta} _ {M}$ is unbiased ($b _ {M} = 0$) and satisfies Hausman orthogonality $\mathop{\mathrm{cov}}\nolimits(\widehat{\theta} _ {M} - \widehat{\theta} _ {m}, \widehat{\theta} _ {m}) = 0$ (`Result (8.4 finite-sample Hausman Equality)`), then $\Psi _ {mM} = \mathop{\mathrm{tr}}\nolimits(𝑾\mathop{\mathrm{var}}\nolimits[\widehat{\theta} _ {m}]) \lt \mathop{\mathrm{tr}}\nolimits(𝑾\mathop{\mathrm{var}}\nolimits[\widehat{\theta} _ {M}]) = \Psi _ {MM}$ holds for *every* $\theta$ whenever submodel $m$ has strictly smaller weighted variance, regardless of the magnitude of $b _ {m}$.

**Note.** Defines the general model averaging estimator $\widehat{\theta}(w)=\sum _ {m=1}^M w _ m\widehat{\theta} _ m$ (28.29) across $M$ candidate models and the equal-weighting special case $w _ m=1/M$. Section 28.26 Model Averaging. Source passage: Ch_28/Ch_28.md, lines 1245-1249, 1260-1264; manuscript p. 905-906.

---

### Definition (28.27 BIC weights and Smoothed BIC estimator)

**Depends on:** Definition (28.2 likelihood BIC and AIC), Definition 28.4, Definition (28.26 model averaging estimator and equal weighting)

**Statement.**
To describe the method completely, we have a set of models $\overline{ℳ}=\left\lbrace ℳ _ {1}, \ldots, ℳ _ {M}\right\rbrace$. Each model $f _ {m}\left(y, \theta _ {m}\right)$ depends on a $K _ {m} \times 1$ parameter vector $\theta _ {m}$ which is estimated by the maximum likelihood. The maximized likelihood is $L _ {m}\left(\widehat{\theta} _ {m}\right)=f _ {m}\left(Y, \widehat{\theta} _ {m}\right)$. The BIC for model $m$ is $\mathrm{BIC} _ {m}=-2 \log L _ {m}\left(\widehat{\theta} _ {m}\right)+K _ {m} \log (n)$.

The **BIC weights** are

$$
    w _ {m}=\frac{\exp \left(-\mathrm{BIC} _ {m} / 2\right)}{\sum _ {j=1}^{M} \exp \left(-\mathrm{BIC} _ {j} / 2\right)} .
$$

Some properties of the BIC weights are as follows. They are non-negative so all models receive positive weight. Some models can receive weight arbitrarily close to zero and in practice many estimated models may receive BIC weight that is essentially zero. The model which is selected by BIC receives the greatest weight and models which have BIC values close to the minimum receive weights closest to the largest weight. Models whose BIC is not close to the minimum receive weight near zero.

The **Smoothed BIC (SBIC)** estimator is

$$
    \widehat{\theta} _ {\text {sbic }}=\sum _ {m=1}^{M} w _ {m} \widehat{\theta} _ {m} .
$$

Computationally it is better to implement smoothed BIC with what are called "BIC differences" rather than the actual values of the BIC, as the formula as written can produce numerical overflow problems. The difficulty is due to the exponentiation in the formula. This problem can be eliminated as follows. Let

$$
    \mathrm{BIC}^{\ast}=\min _ {1 \leq m \leq M} \mathrm{BIC} _ {m}
$$

denote the lowest BIC among the models and define the BIC differences

$$
    \Delta \mathrm{BIC} _ {m}=\mathrm{BIC} _ {m}-\mathrm{BIC}^{\ast} .
$$

Then

$$
    \begin{aligned}
    w _ {m} & =\frac{\exp \left(-\mathrm{BIC} _ {m} / 2\right)}{\sum _ {j=1}^{M} \exp \left(-\mathrm{BIC} _ {j} / 2\right)} \cr
    & =\frac{\exp \left(-\mathrm{BIC} _ {m} / 2\right) \exp \left(\mathrm{BIC}^{\ast} / 2\right)}{\sum _ {j=1}^{M} \exp \left(-\mathrm{BIC} _ {j} / 2\right) \exp \left(\mathrm{BIC}^{\ast} / 2\right)} \cr
    & =\frac{\exp \left(-\Delta \mathrm{BIC} _ {m} / 2\right)}{\sum _ {j=1}^{M} \exp \left(-\Delta \mathrm{BIC} _ {j} / 2\right)} .
    \end{aligned}
$$

**Referenced equations:**

$$
    \mathrm{BIC}=-2 \ell _ {n}(\widehat{\theta})+K \log (n) . \qquad (28.6)
$$

$$
    \widehat{\theta}(w)=\sum _ {m=1}^{M} w _ {m} \widehat{\theta} _ {m} . \qquad (28.29)
$$

**Note (addendum).** Mathematical completion: Assuming finite $\mathrm{BIC} _ {1}, \dots, \mathrm{BIC} _ {M} \in ℝ$ on a common dominating measure and common sample $Y$, $\Delta\mathrm{BIC} _ {m} = \mathrm{BIC} _ {m} - \min _ {j}\mathrm{BIC} _ {j} \ge 0$ attains ${0}$ for at least one model $m^{\ast}$, so $\exp(-\Delta\mathrm{BIC} _ {m}/2) \in (0, 1]$ and $\sum _ {j=1}^{M}\exp(-\Delta\mathrm{BIC} _ {j}/2) \ge 1$, guaranteeing $w \in 𝒮$ with $w _ {m} \gt 0$ and $w _ {m} \le \exp(-\Delta\mathrm{BIC} _ {m}/2) \le e^{-5} \approx 0.006738 \lt 0.01$ whenever $\Delta\mathrm{BIC} _ {m} \ge 10$ (cf. Hoeting et al. (1999); Claeskens and Hjort (2008, Section 7.1)). Under the regularity conditions of `Theorem 28.8`, for any $ℳ _ {1} \in \overline{ℳ}^{0}$ and any $ℳ _ {m} \notin \overline{ℳ}^{0}$, $\mathrm{BIC} _ {m} - \mathrm{BIC} _ {1} \xrightarrow{p} +\infty$, whence $w _ {m} \le \exp(-(\mathrm{BIC} _ {m} - \mathrm{BIC} _ {1})/2) \xrightarrow{p} 0$ and $\sum _ {ℳ _ {j} \in \overline{ℳ}^{0}}w _ {j} \xrightarrow{p} 1$. However, the text's closing claim in Section 28.27—that for two non-nested models with $K _ {1} = K _ {2}$ and equal KLIC, SBIC and SAIC asymptotically form interior weighted averages rather than selecting one—requires a critical Vuong (1989, Theorem 5.1) qualification: if the two pseudo-true densities are *distinct* ($P _ {0}[f _ {1}(Y _ {1}, \theta _ {1,\ast}) \ne f _ {2}(Y _ {1}, \theta _ {2,\ast})] \gt 0$, so $\omega _ {\ast}^{2} := \mathop{\mathrm{var}}\nolimits _ {0}[\log\frac{f _ {1}(Y _ {1}, \theta _ {1,\ast})}{f _ {2}(Y _ {1}, \theta _ {2,\ast})}] \gt 0$), then $\mathrm{BIC} _ {1} - \mathrm{BIC} _ {2} = \mathrm{AIC} _ {1} - \mathrm{AIC} _ {2} = -2\sqrt{n}\omega _ {\ast}Z _ {n} + O _ {p}(1)$ with $Z _ {n} \xrightarrow{d} \mathrm{N}(0, 1)$, so $\vert\mathrm{BIC} _ {1} - \mathrm{BIC} _ {2}\vert \xrightarrow{p} \infty$ and $w _ {1} = (1 + \exp(\frac{1}{2}(\mathrm{BIC} _ {1} - \mathrm{BIC} _ {2})))^{-1} \xrightarrow{d} \mathop{\mathrm{Bernoulli}}\nolimits(1/2)$ concentrates at the ${\lbrace0, 1\rbrace}$ corners in each sample! Non-degenerate interior asymptotic weights $w _ {1} \in (0, 1)$ arise only when $f _ {1}(\cdot, \theta _ {1,\ast}) = f _ {2}(\cdot, \theta _ {2,\ast})$ $P _ {0}$-a.e. ($\omega _ {\ast}^{2} = 0$, e.g. overlapping models) or under local $O(n^{-1/2})$ KLIC differences.

**Note.** Defines model-specific $\mathrm{BIC} _ m$, posterior-motivated BIC weights $w _ m=\exp(-\mathrm{BIC} _ m/2)/\sum _ {j=1}^M\exp(-\mathrm{BIC} _ j/2)$, the Smoothed BIC (SBIC) estimator $\widehat{\theta} _ {\text{sbic}}$, and the algebraically identical overflow-safe implementation via $\Delta\mathrm{BIC} _ m=\mathrm{BIC} _ m-\min _ j\mathrm{BIC} _ j$. Section 28.27 Smoothed BIC and AIC. Source passage: Ch_28/Ch_28.md, lines 1290-1304, 1310-1330; manuscript p. 907-908.

**Note (references).** (1) Claeskens, Gerda and Nils Lid Hjort (2008): *Model Selection and Model Averaging*, Cambridge University Press. · [DOI 10.1017/CBO9780511790485](https://doi.org/10.1017/CBO9780511790485) (2) Hoeting, Jennifer A., David Madigan, Adrian E. Raftery, and Chris T. Volinsky (1999): “Bayesian model averaging: A tutorial,” *Statistical Science*, 14, 382-417. · [DOI 10.1214/ss/1009212519](https://doi.org/10.1214/ss/1009212519) (3) Vuong, Quang H. (1989): “Likelihood ratio tests for model selection and non-nested hypotheses,” *Econometrica*, 57, 307-333. · [DOI 10.2307/1912557](https://doi.org/10.2307/1912557)

---

[Previous part](part_05.md) · [Next part](part_07.md)
