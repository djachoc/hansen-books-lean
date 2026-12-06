[Econometrics: records](../README.md) / [`ch08`](../ch08.md) / part 4 of 5

### Result (8.9 CLS variance under homoskedastic exclusion)

**Depends on:** Result (8.9 exclusion restriction variances)

**Regime.** Valid exclusion restriction and conditional homoskedasticity in the projection model of Section 8.9, inherited: Result (exclusion restriction variances)

**Delivers.** The asymptotic covariance of CLS is no larger than that of unrestricted least squares, with equality for uncorrelated regressor blocks.

**Statement.**
This means that under conditional homoskedasticity $\widetilde{\beta} _ {1}$ has a lower asymptotic covariance matrix than $\widehat{\beta} _ {1}$. Therefore in this context constrained least squares is more efficient than unconstrained least squares. This is consistent with our intuition that imposing a correct restriction (excluding an irrelevant regressor) improves estimation efficiency.

**Proof.**
First, assume conditional homoskedasticity. In this case the two covariance matrices simplify to $\mathop{\mathrm{avar}}\nolimits\left[\widehat{\beta} _ {1}\right]=\sigma^{2} 𝑸 _ {11 \cdot 2}^{-1}$ and $\mathop{\mathrm{avar}}\nolimits\left[\widetilde{\beta} _ {1}\right]=\sigma^{2} 𝑸 _ {11}^{-1}$. If $𝑸 _ {12}=0$ (so $X _ {1}$ and $X _ {2}$ are uncorrelated) then these two variance matrices are equal and the two estimators have equal asymptotic efficiency. Otherwise, since $𝑸 _ {12} 𝑸 _ {22}^{-1} 𝑸 _ {21} \geq 0$, then $𝑸 _ {11} \geq 𝑸 _ {11}-𝑸 _ {12} 𝑸 _ {22}^{-1} 𝑸 _ {21}$ and consequently

$$
    𝑸 _ {11}^{-1} \sigma^{2} \leq\left(𝑸 _ {11}-𝑸 _ {12} 𝑸 _ {22}^{-1} 𝑸 _ {21}\right)^{-1} \sigma^{2} .
$$

**Note (addendum).** Mathematical completion: Under `Assumption 7.2`, $\beta _ {2} = 0$, and conditional homoskedasticity $𝔼[e^{2} \mid X] = \sigma^{2} \in [0, \infty)$ (more generally $\mathop{\mathrm{cov}}\nolimits(XX^{\prime}, e^{2}) = 0$ as in `Result (7.3 covariance simplification)`), $\Omega = \sigma^{2}𝑸 _ {XX}$ gives $\mathop{\mathrm{avar}}\nolimits[\widehat{\beta} _ {1}] = \sigma^{2}𝑸 _ {11 \cdot 2}^{-1}$ and $\mathop{\mathrm{avar}}\nolimits[\widetilde{\beta} _ {1}] = \mathop{\mathrm{avar}}\nolimits[\bar{\beta} _ {1}] = \sigma^{2}𝑸 _ {11}^{-1}$. Because $𝑸 _ {XX} \gt 0$, the diagonal blocks $𝑸 _ {11} \gt 0$, $𝑸 _ {22} \gt 0$ and Schur complements $𝑸 _ {11 \cdot 2} = 𝑸 _ {11} - 𝑸 _ {12}𝑸 _ {22}^{-1}𝑸 _ {21} \gt 0$ and $𝑸 _ {22 \cdot 1} \gt 0$ are all symmetric positive definite (Horn and Johnson (2012, Result (Eq. 7.7.5))). Since $𝑸 _ {22}^{-1} \gt 0$ implies $𝑸 _ {12}𝑸 _ {22}^{-1}𝑸 _ {21} = 𝑸 _ {12}𝑸 _ {22}^{-1}𝑸 _ {12}^{\prime} \ge 0$ (Horn and Johnson (2012, Observation 7.1.8)), we have $𝑸 _ {11} \ge 𝑸 _ {11 \cdot 2} \gt 0$, and order-reversal of matrix inversion on the positive definite cone ($𝑨 \ge 𝑩 \gt 0 \iff 𝑩^{-1} \ge 𝑨^{-1}$, Horn and Johnson (2012, Corollary 7.7.4)) yields $\sigma^{2}𝑸 _ {11}^{-1} \le \sigma^{2}𝑸 _ {11 \cdot 2}^{-1}$. Explicitly, the Sherman–Morrison–Woodbury identity gives $\mathop{\mathrm{avar}}\nolimits[\widehat{\beta} _ {1}] - \mathop{\mathrm{avar}}\nolimits[\widetilde{\beta} _ {1}] = \sigma^{2}(𝑸 _ {11 \cdot 2}^{-1} - 𝑸 _ {11}^{-1}) = \sigma^{2}𝑸 _ {11}^{-1}𝑸 _ {12}𝑸 _ {22 \cdot 1}^{-1}𝑸 _ {21}𝑸 _ {11}^{-1} \ge 0$, which for $\sigma^{2} \gt 0$ vanishes if and only if $𝑸 _ {12} = 0$.

**Note.** Section 8.9 compares the inverses of the regressor moment matrices after imposing conditional homoskedasticity. Section 8.9 Exclusion Restriction Revisited. Source passage: Ch_08/Ch_08.md, lines 578-578; proof lines 572-576; manuscript p. 207.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch08/AsymptoticMDAndNonlinear.lean#L1443-L1564)

---

### Result (8.9 variance reversal under heteroskedasticity)

**Depends on:** Result (8.9 exclusion restriction variances), Exercise 8.17, Example (8.9 heteroskedastic exclusion restriction)

**Regime.** Valid exclusion restriction under conditional heteroskedasticity, with the specific regressor and error moments in Section 7.4

**Delivers.** An example where CLS has larger asymptotic variance than unrestricted least squares and EMD has the smallest variance.

**Statement.**
The CLS estimator can have a larger asymptotic variance than the unconstrained least squares estimator.

**Proof.**
To see this let's use the simple heteroskedastic example from Section 7.4. In that example, $Q _ {11}=Q _ {22}=1, Q _ {12}=\frac{1}{2}, \Omega _ {11}=\Omega _ {22}=1$, and $\Omega _ {12}=\frac{7}{8}$. We can calculate (see Exercise 8.17) that $Q _ {11 \cdot 2}=\frac{3}{4}$ and

$$
    \begin{aligned}
    & \mathop{\mathrm{avar}}\nolimits\left[\widehat{\beta} _ {1}\right]=\frac{2}{3}  \qquad (8.32)
    \end{aligned}
$$

$$
    \begin{aligned}
    & \mathop{\mathrm{avar}}\nolimits\left[\widetilde{\beta} _ {1}\right]=1  \qquad (8.33)
    \end{aligned}
$$

$$
    \begin{aligned}
    & \mathop{\mathrm{avar}}\nolimits\left[\bar{\beta} _ {1}\right]=\frac{5}{8} . \qquad (8.34)
    \end{aligned}
$$

Thus the CLS estimator $\widetilde{\beta} _ {1}$ has a larger variance than the unrestricted least squares estimator $\widehat{\beta} _ {1}$! The minimum distance estimator has the smallest variance of the three, as expected.

What we have found is that when the estimation method is least squares, deleting the irrelevant variable $X _ {2}$ can actually increase estimation variance, or equivalently, adding an irrelevant variable can decrease the estimation variance.

**Note (addendum).** Mathematical completion (self-contained realization and verification of (8.32)–(8.34)): To make the existence proof independent of `Exercise 8.17`, take the i.i.d. law from Section 7.4 with $\beta _ {1} = \beta _ {2} = 0$, $(X _ {1}, X _ {2}) \in \lbrace-1, +1\rbrace^{2}$ satisfying $ℙ(X _ {1} = X _ {2} = 1) = ℙ(X _ {1} = X _ {2} = -1) = 3/8$ and $ℙ(X _ {1} = 1, X _ {2} = -1) = ℙ(X _ {1} = -1, X _ {2} = 1) = 1/8$, and $e \mid (X _ {1}, X _ {2}) \sim \mathrm{N}(0, 5/4)$ on $\lbrace X _ {1} = X _ {2}\rbrace$ and $\mathrm{N}(0, 1/4)$ on $\lbrace X _ {1} \ne X _ {2}\rbrace$. Bounded regressors and conditional normality ensure `Assumption 7.2`, $𝔼[e \mid X] = 0$, and $\beta _ {2} = 0$, with $Q _ {11} = Q _ {22} = 1$, $Q _ {12} = \frac{6}{8} - \frac{2}{8} = \frac{1}{2}$ (so $Q _ {11 \cdot 2} = 1 - \frac{1}{4} = \frac{3}{4} \gt 0$ and $𝑸 _ {XX}^{-1} = \frac{4}{3}\bigl[\substack{1\cr -1/2}\mkern4mu \substack{-1/2\cr 1}\bigr]$), $\Omega _ {11} = \Omega _ {22} = \frac{6}{8}\cdot\frac{5}{4} + \frac{2}{8}\cdot\frac{1}{4} = 1$, and $\Omega _ {12} = \frac{6}{8}\cdot\frac{5}{4} - \frac{2}{8}\cdot\frac{1}{4} = \frac{7}{8}$ ($\det\Omega = \frac{15}{64} \gt 0$). Evaluating the sandwich matrix gives $𝑽 _ {\beta} = 𝑸 _ {XX}^{-1}\Omega 𝑸 _ {XX}^{-1} = \frac{16}{9}\bigl[\substack{1\cr -1/2}\mkern4mu \substack{-1/2\cr 1}\bigr]\bigl[\substack{1\cr 7/8}\mkern4mu \substack{7/8\cr 1}\bigr]\bigl[\substack{1\cr -1/2}\mkern4mu \substack{-1/2\cr 1}\bigr] = \frac{16}{9}\bigl[\substack{6/16\cr 3/32}\mkern4mu \substack{3/32\cr 6/16}\bigr] = \bigl[\substack{2/3\cr 1/6}\mkern4mu \substack{1/6\cr 2/3}\bigr]$, confirming $\mathop{\mathrm{avar}}\nolimits[\widehat{\beta} _ {1}] = V _ {11} = \frac{2}{3}$ in (8.32), $\mathop{\mathrm{avar}}\nolimits[\widetilde{\beta} _ {1}] = Q _ {11}^{-2}\Omega _ {11} = 1$ in (8.33), and $\mathop{\mathrm{avar}}\nolimits[\bar{\beta} _ {1}] = V _ {11} - V _ {12}^{2}/V _ {22} = \frac{2}{3} - \frac{(1/6)^{2}}{2/3} = \frac{5}{8}$ in (8.34), so $\frac{5}{8} \lt \frac{2}{3} \lt 1$. Geometrically, long OLS estimates $\beta _ {1}$ using the residualized regressor $\widetilde{X} _ {1} = X _ {1} - \frac{1}{2}X _ {2}$, which assigns smaller weight ($\vert\widetilde{X} _ {1}\vert = \frac{1}{2}$) to high-variance states $\lbrace X _ {1} = X _ {2}\rbrace$ ($\sigma^{2}(X) = \frac{5}{4}$) and larger weight ($\vert\widetilde{X} _ {1}\vert = \frac{3}{2}$) to low-variance states $\lbrace X _ {1} \ne X _ {2}\rbrace$ ($\sigma^{2}(X) = \frac{1}{4}$).

**Note.** Section 8.9 gives the moments and the three numerical variances and draws the comparison. It assigns verification of the three numbers to Exercise 8.17 (UNVERIFIED). Section 8.9 Exclusion Restriction Revisited. Source passage: Ch_08/Ch_08.md, lines 581-581; proof lines 583-605; manuscript p. 207.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch08/AsymptoticMDAndNonlinear.lean#L1566-L1647)

---

### Definition (8.10 EMD covariance estimator and standard errors)

**Depends on:** Definition (8.8 efficient minimum distance estimator), Definition (8.7 CLS covariance estimator and standard errors)

**Statement.**
The asymptotic covariance matrix (8.26) may be estimated by replacing $𝑽 _ {\beta}$ with a consistent estimator. It is best to construct the variance estimate using $\widetilde{\beta} _ {\text {emd }}$. The EMD residuals are $\widetilde{e} _ {i}=Y _ {i}-X _ {i}^{\prime} \widetilde{\beta} _ {\text {emd }}$. Using these we can estimate the matrix $\Omega=𝔼\left[X X^{\prime} e^{2}\right]$ by

$$
    \widetilde{\Omega}=\frac{1}{n-k+q} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \widetilde{e} _ {i}^{2} .
$$

Following the formula for CLS we recommend an adjusted degrees of freedom. Given $\widetilde{\Omega}$ the moment estimator of $𝑽 _ {\beta}$ is $\widetilde{𝑽} _ {\beta}=\widehat{𝑸} _ {X X}^{-1} \widetilde{\Omega} \widehat{𝑸} _ {X X}^{-1}$. Given this, we construct the variance estimator

$$
    \widetilde{𝑽} _ {\beta, \text { emd }}=\widetilde{𝑽} _ {\beta}-\widetilde{𝑽} _ {\beta} 𝑹\left(𝑹^{\prime} \widetilde{𝑽} _ {\beta} 𝑹\right)^{-1} 𝑹^{\prime} \widetilde{𝑽} _ {\beta} . \qquad (8.35)
$$

A standard error for $h^{\prime} \widetilde{\beta}$ is then

$$
    s\left(h^{\prime} \widetilde{\beta}\right)=\left(n^{-1} h^{\prime} \widetilde{𝑽} _ {\beta, \text { emd }} h\right)^{1 / 2} . \qquad (8.36)
$$

**Referenced equations:**

$$
    𝑽 _ {\beta, \mathrm{emd}}=𝑽 _ {\beta}-𝑽 _ {\beta} 𝑹\left(𝑹^{\prime} 𝑽 _ {\beta} 𝑹\right)^{-1} 𝑹^{\prime} 𝑽 _ {\beta} . \qquad (8.26)
$$

**Note (addendum).** Mathematical completion: Well-posedness of (8.35)–(8.36) requires $n - k + q \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$, and invertibility of $𝑹^{\prime}\widetilde{𝑽} _ {\beta}𝑹$ (which holds w.p.a. 1 under `Assumption 7.2`, `Assumption 8.1`, ${\Omega \gt 0}$, and $\widehat{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$). Whenever $\widetilde{𝑽} _ {\beta} \ge 0$ and $𝑹^{\prime}\widetilde{𝑽} _ {\beta}𝑹 \gt 0$, defining the oblique projection $\widetilde{𝑷} := 𝑰 _ {k} - \widetilde{𝑽} _ {\beta}𝑹(𝑹^{\prime}\widetilde{𝑽} _ {\beta}𝑹)^{-1}𝑹^{\prime}$ gives the exact symmetric factorization $\widetilde{𝑽} _ {\beta,\mathrm{emd}} = \widetilde{𝑷}\widetilde{𝑽} _ {\beta}\widetilde{𝑷}^{\prime} \ge 0$, ensuring $h^{\prime}\widetilde{𝑽} _ {\beta,\mathrm{emd}}h \ge 0$ in every sample (with $s(h^{\prime}\widetilde{\beta} _ {\mathrm{emd}}) \gt 0$ w.p.a. 1 when ${\Omega \gt 0}$ and $h \notin \mathop{\mathrm{col}}\nolimits(𝑹)$, whereas $h \in \mathop{\mathrm{col}}\nolimits(𝑹)$ forces $\widetilde{𝑷}^{\prime}h = 0$ and $s(h^{\prime}\widetilde{\beta} _ {\mathrm{emd}}) = 0$). By `Theorem 8.9`, $\widetilde{\beta} _ {\mathrm{emd}} \xrightarrow{p} \beta$, so the fourth-moment bound of `Theorem 7.6` with $\frac{n}{n - k + q} \to 1$ yields $\widetilde{\Omega} \xrightarrow{p} \Omega$, $\widetilde{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$, and $\widetilde{𝑽} _ {\beta,\mathrm{emd}} \xrightarrow{p} 𝑽 _ {\beta,\mathrm{emd}}$.

**Note.** Section 8.10 Variance and Standard Error Estimation. Source passage: Ch_08/Ch_08.md, lines 615-631; manuscript p. 208.

---

### Result (8.11 asymptotic Hausman Equality)

**Depends on:** Definition (8.8 efficient minimum distance estimator), Theorem 8.9

**Regime.** i.i.d. observations, finite fourth moments of the outcome and regressors, positive definite regressor second moment, valid full-rank restrictions and efficient inverse covariance weight, inherited: Theorem 8.9

**Delivers.** The asymptotic variance of OLS minus EMD equals the difference of their asymptotic variances.

**Statement.**
It follows that the asymptotic variances of the estimators satisfy the relationship

$$
    \mathop{\mathrm{avar}}\nolimits\left[\widehat{\beta} _ {\text {ols }}-\widetilde{\beta} _ {\text {emd }}\right]=\mathop{\mathrm{avar}}\nolimits\left[\widehat{\beta} _ {\text {ols }}\right]-\mathop{\mathrm{avar}}\nolimits\left[\widetilde{\beta} _ {\text {emd }}\right] . \qquad (8.37)
$$

We call (8.37) the **Hausman Equality**: the asymptotic variance of the difference between an efficient and another estimator is the difference in the asymptotic variances.

**Referenced equations:**

$$
    \widetilde{\beta} _ {\mathrm{emd}}=\widehat{\beta}-\widehat{𝑽} _ {\beta} 𝑹\left(𝑹^{\prime} \widehat{𝑽} _ {\beta} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta}-𝒄\right) . \qquad (8.25)
$$

**Proof.**
Form (8.25) we have

$$
    \begin{aligned}
    \sqrt{n}\left(\widehat{\beta} _ {\mathrm{ols}}-\widetilde{\beta} _ {\mathrm{emd}}\right) & =\widehat{𝑽} _ {\beta} 𝑹\left(𝑹^{\prime} \widehat{𝑽} _ {\beta} 𝑹\right)^{-1} \sqrt{n}\left(𝑹^{\prime} \widehat{\beta} _ {\mathrm{ols}}-𝒄\right) \cr
    & \xrightarrow[d]{ } \mathrm{N}\left(0, 𝑽 _ {\beta} 𝑹\left(𝑹^{\prime} 𝑽 _ {\beta} 𝑹\right)^{-1} 𝑹^{\prime} 𝑽 _ {\beta}\right) .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Requires `Assumption 7.2`, `Assumption 8.1`, strict positive definiteness ${\Omega \gt 0}$ (so $𝑽 _ {\beta} \gt 0$ and $𝑹^{\prime}𝑽 _ {\beta}𝑹 \gt 0$), and $\widehat{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$. On $\lbrace\mathop{\mathrm{rank}}\nolimits(𝑿) = k,\thinspace 𝑹^{\prime}\widehat{𝑽} _ {\beta}𝑹 \gt 0\rbrace$ (probability ${1} - o(1){}$), substituting $𝒄 = 𝑹^{\prime}\beta$ into (8.25) gives $\sqrt{n}(\widehat{\beta} _ {\mathrm{ols}} - \widetilde{\beta} _ {\mathrm{emd}}) = \widehat{𝑷} _ {\mathrm{emd}}\sqrt{n}(\widehat{\beta} _ {\mathrm{ols}} - \beta)$ where $\widehat{𝑷} _ {\mathrm{emd}} := \widehat{𝑽} _ {\beta}𝑹(𝑹^{\prime}\widehat{𝑽} _ {\beta}𝑹)^{-1}𝑹^{\prime} \xrightarrow{p} 𝑷 _ {\mathrm{emd}} := 𝑽 _ {\beta}𝑹(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1}𝑹^{\prime}$ (`Theorem 6.6`). Stacking $(\sqrt{n}(\widetilde{\beta} _ {\mathrm{emd}} - \beta),\thinspace \sqrt{n}(\widehat{\beta} _ {\mathrm{ols}} - \widetilde{\beta} _ {\mathrm{emd}})) = ((𝑰 _ {k} - \widehat{𝑷} _ {\mathrm{emd}})\sqrt{n}(\widehat{\beta} _ {\mathrm{ols}} - \beta),\thinspace \widehat{𝑷} _ {\mathrm{emd}}\sqrt{n}(\widehat{\beta} _ {\mathrm{ols}} - \beta))$ shows via `Theorem 7.3`, `Theorem 6.7`, and `Theorem 5.2` that the pair converges *jointly* in distribution to $((𝑰 _ {k} - 𝑷 _ {\mathrm{emd}})Z,\thinspace 𝑷 _ {\mathrm{emd}}Z)$ ($Z \sim \mathrm{N}(0, 𝑽 _ {\beta}){}$), whose asymptotic cross-covariance $(𝑰 _ {k} - 𝑷 _ {\mathrm{emd}})𝑽 _ {\beta}𝑷 _ {\mathrm{emd}}^{\prime} = 0$ vanishes (asymptotic independence by item 2 of `Theorem 5.3`; Hausman (1978, Lemma 2.1); Newey and McFadden (1994, Section 9.2)), giving $\mathop{\mathrm{avar}}\nolimits[\widehat{\beta} _ {\mathrm{ols}} - \widetilde{\beta} _ {\mathrm{emd}}] = 𝑷 _ {\mathrm{emd}}𝑽 _ {\beta}𝑷 _ {\mathrm{emd}}^{\prime} = 𝑽 _ {\beta}𝑹(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1}𝑹^{\prime}𝑽 _ {\beta} = 𝑽 _ {\beta} - 𝑽 _ {\beta,\mathrm{emd}}$ in (8.37). By contrast, for an inefficient weight, i.e. $𝑽 _ {\beta}(𝑾) \ne 𝑽 _ {\beta,\mathrm{emd}}$, equivalently $\mathop{\mathrm{col}}\nolimits(𝑾^{-1}𝑹) \ne \mathop{\mathrm{col}}\nolimits(𝑽 _ {\beta}𝑹)$ (such as CLS under heteroskedasticity, but not $𝑾 = 2𝑽 _ {\beta}^{-1}$, which gives the same estimator), $\mathop{\mathrm{avar}}\nolimits[\widehat{\beta} _ {\mathrm{ols}} - \widetilde{\beta} _ {\mathrm{md}}] \ne \mathop{\mathrm{avar}}\nolimits[\widehat{\beta} _ {\mathrm{ols}}] - \mathop{\mathrm{avar}}\nolimits[\widetilde{\beta} _ {\mathrm{md}}]$, and the right-hand difference need not even be positive semidefinite.

**Note.** Section 8.11 obtains the limit distribution of the scaled OLS–EMD difference directly from the EMD formula. Section 8.11 Hausman Equality. Source passage: Ch_08/Ch_08.md, lines 644-650; proof lines 635-642; manuscript p. 208.

**Note (references).** (1) Hausman, Jerry A. (1978): “Specification tests in econometrics,” *Econometrica*, 46, 1251-1271. · [DOI 10.2307/1913827](https://doi.org/10.2307/1913827) (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch08/AsymptoticMDAndNonlinear.lean#L1651-L1836)

---

### Result (8.13 probability limit under a misspecified restriction)

**Depends on:** Definition (8.5 minimum distance estimator), Definition (8.1 linear constraints), Assumption 8.2, Result (8.5 minimum distance solution)

**Regime.** Fixed linear restriction with a possibly different true right-hand side, consistent unrestricted estimator and convergent weight. Section 8.13 adds no moment condition.

**Delivers.** Probability limit of the minimum distance estimator and its asymptotic bias under an incorrect restriction.

**Statement.**

$$
    \widetilde{\beta} _ {\mathrm{md}} \underset{p}{\longrightarrow} \beta _ {\mathrm{md}}^{\ast}=\beta-𝑾^{-1} 𝑹\left(𝑹^{\prime} 𝑾^{-1} 𝑹\right)^{-1}\left(𝒄^{\ast}-𝒄\right) \text {. } \qquad (8.38)
$$

The second term, $𝑾^{-1} 𝑹\left(𝑹^{\prime} 𝑾^{-1} 𝑹\right)^{-1}\left(𝒄^{\ast}-𝒄\right)$, shows that imposing an incorrect constraint leads to inconsistency - an asymptotic bias. We can call the limiting value $\beta _ {\mathrm{md}}^{\ast}$ the minimum-distance projection coefficient or the pseudo-true value implied by the restriction.

**Referenced equations:**

$$
    𝑹^{\prime} \beta=𝒄 \qquad (8.1)
$$

$$
    \begin{aligned}
    & \widetilde{\beta} _ {\mathrm{md}}=\widehat{\boldsymbol{\beta}}-\widehat{𝑾}^{-1} 𝑹\left(𝑹^{\prime} \widehat{𝑾}^{-1} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta}-𝒄\right) . \qquad (8.23)
    \end{aligned}
$$

**Proof.**
What are the consequences for a constrained estimator $\widetilde{\beta}$ if the constraint (8.1) is incorrect? To be specific suppose that the truth is

$$
    𝑹^{\prime} \beta=𝒄^{\ast}
$$

where $𝒄^{\ast}$ is not necessarily equal to $𝒄$.

One answer is to apply formula (8.23) to find that

$$
    \widetilde{\beta} _ {\mathrm{md}} \underset{p}{\longrightarrow} \beta _ {\mathrm{md}}^{\ast}=\beta-𝑾^{-1} 𝑹\left(𝑹^{\prime} 𝑾^{-1} 𝑹\right)^{-1}\left(𝒄^{\ast}-𝒄\right) \text {. } \qquad (8.38)
$$

**Note (addendum).** Mathematical completion: Assume `Assumption 7.1` (so $\widehat{\beta} \xrightarrow{p} \beta$ and $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) \to 1$ by `Theorem 7.1`), `Assumption 8.2` ($\widehat{𝑾} \xrightarrow{p} 𝑾 \gt 0$), and $𝑹 \in ℝ^{k \times q}$ with $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$, setting $𝒄^{\ast} := 𝑹^{\prime}\beta \in ℝ^{q}$. Because $𝑾^{-1} \gt 0$ and $𝑹^{\prime}𝑾^{-1}𝑹 \gt 0$ (`Theorem A.4`), applying the Continuous Mapping Theorem (`Theorem 6.6`) to $(\widehat{𝑾}, \widehat{\beta}) \xrightarrow{p} (𝑾, \beta)$ in (8.23) gives $\widetilde{\beta} _ {\mathrm{md}} \xrightarrow{p} \beta - 𝑾^{-1}𝑹(𝑹^{\prime}𝑾^{-1}𝑹)^{-1}(𝑹^{\prime}\beta - 𝒄) = \beta _ {\mathrm{md}}^{\ast}$. Since $𝑾^{-1}𝑹(𝑹^{\prime}𝑾^{-1}𝑹)^{-1}$ has full column rank $q$, the asymptotic bias $-𝑾^{-1}𝑹(𝑹^{\prime}𝑾^{-1}𝑹)^{-1}(𝒄^{\ast} - 𝒄)$ equals ${0}$ if and only if $𝒄^{\ast} = 𝒄$; moreover, CLS ($𝑾 = 𝑸 _ {X X}$) and EMD ($𝑾 = 𝑽 _ {\beta}^{-1}$ under ${\Omega \gt 0}$ and $\widehat{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$) have the same limit if and only if $(𝑸 _ {XX}^{-1}𝑹(𝑹^{\prime}𝑸 _ {XX}^{-1}𝑹)^{-1} - 𝑽 _ {\beta}𝑹(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1})(𝒄^{\ast} - 𝒄) = 0$; this holds under homoskedasticity and whenever $q = k$ (then every $𝑾$ gives the same limit), and under heteroskedasticity it can fail but need not (e.g. $X _ {1}$ Rademacher independent of $X _ {2} \in \lbrace0, \pm\sqrt{2}\rbrace$ with $ℙ(X _ {2} = 0) = 1/2$, $𝔼[e \mid X] = 0$, $𝔼[e^{2} \mid X] = X _ {2}^{2}$ and $𝑹 = (0, 1)^{\prime}$ give $𝑸 _ {X X} = 𝑰 _ {2}$, $\Omega = \mathop{\mathrm{diag}}\nolimits(1, 2)$ and equal limits).

**Note.** Section 8.13 specifies the true right-hand side and obtains the limit by applying the closed-form estimator (8.23). Section 8.13 Misspecification. Source passage: Ch_08/Ch_08.md, lines 825-829; proof lines 813-819, 823-827; manuscript p. 213.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch08/AsymptoticMDAndNonlinear.lean#L425-L489)

---

### Definition (8.13 projection coefficients under misspecification)

**Depends on:** Definition (8.2 constrained least squares), Definition (8.5 minimum distance estimator), Definition (8.1 linear constraints)

**Statement.**
For example, we can describe some characteristics of the approximating projections. The CLS estimator projection coefficient has the representation

$$
    \beta _ {\mathrm{cls}}^{\ast}=\underset{𝑹^{\prime} \beta=𝒄}{\mathop{\mathrm{argmin}}\nolimits} 𝔼\left[\left(Y-X^{\prime} \beta\right)^{2}\right],
$$

the best linear predictor subject to the constraint (8.1). The minimum distance estimator converges in probability to

$$
    \beta _ {\mathrm{md}}^{\ast}=\underset{𝑹^{\prime} \beta=𝒄}{\mathop{\mathrm{argmin}}\nolimits}\left(\beta-\beta _ {0}\right)^{\prime} 𝑾\left(\beta-\beta _ {0}\right)
$$

where $\beta _ {0}$ is the true coefficient. That is, $\beta _ {\text {md }}^{\ast}$ is the coefficient vector satisfying (8.1) closest to the true value in the weighted Euclidean norm. These calculations show that the constrained estimators are still reasonable in the sense that they produce good approximations to the true coefficient conditional on being required to satisfy the constraint.

**Referenced equations:**

$$
    𝑹^{\prime} \beta=𝒄 \qquad (8.1)
$$

**Note (addendum).** Mathematical completion: Assume $𝔼[Y^{2}] \lt \infty$, $𝔼\Vert X\Vert^{2} \lt \infty$, $𝑸 _ {XX} = 𝔼[XX^{\prime}] \gt 0$, $𝑾 \gt 0$, and $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$, with unrestricted projection vector $\beta _ {0} = 𝑸 _ {XX}^{-1}𝔼[XY]$ and error $e = Y - X^{\prime}\beta _ {0}$ satisfying $𝔼[X e] = 0$. Both population minimization problems are strictly convex and coercive on $B = \lbrace b \in ℝ^{k} : 𝑹^{\prime}b = 𝒄\rbrace$ and agree algebraically with the probability limit in (8.38): first, $𝔼[(Y - X^{\prime}b)^{2}] = 𝔼[(e + X^{\prime}(\beta _ {0} - b))^{2}] = 𝔼[e^{2}] + (b - \beta _ {0})^{\prime}𝑸 _ {XX}(b - \beta _ {0})$ by $𝔼[eX^{\prime}] = 0$; second, for any $𝑾 \gt 0$ and $b \in B$, setting $\beta _ {\mathrm{md}}^{\ast} := \beta _ {0} - 𝑾^{-1}𝑹(𝑹^{\prime}𝑾^{-1}𝑹)^{-1}(𝑹^{\prime}\beta _ {0} - 𝒄) \in B$ gives $(b - \beta _ {\mathrm{md}}^{\ast})^{\prime}𝑾(\beta _ {\mathrm{md}}^{\ast} - \beta _ {0}) = -[(b - \beta _ {\mathrm{md}}^{\ast})^{\prime}𝑹] (𝑹^{\prime}𝑾^{-1}𝑹)^{-1}(𝑹^{\prime}\beta _ {0} - 𝒄) = 0$, whence $(b - \beta _ {0})^{\prime}𝑾(b - \beta _ {0}) = (\beta _ {\mathrm{md}}^{\ast} - \beta _ {0})^{\prime}𝑾(\beta _ {\mathrm{md}}^{\ast} - \beta _ {0}) + (b - \beta _ {\mathrm{md}}^{\ast})^{\prime}𝑾(b - \beta _ {\mathrm{md}}^{\ast})$, uniquely minimized over $b \in B$ at $\beta _ {\mathrm{md}}^{\ast}$ (and at $\beta _ {\mathrm{cls}}^{\ast}$ when $𝑾 = 𝑸 _ {X X}$).

**Note.** The CLS projection minimizes population mean squared prediction error. The MD projection uses the population weight to measure distance from the true coefficient. Section 8.13 Misspecification. Source passage: Ch_08/Ch_08.md, lines 833-845; manuscript p. 213.

---

### Result (8.13 asymptotic normality under fixed misspecification)

**Depends on:** Definition (8.13 sample-weight pseudo-true value), Definition (8.5 minimum distance estimator), Definition (8.8 efficient minimum distance estimator), Assumption 8.2, Result (8.5 minimum distance solution), Definition (8.10 EMD covariance estimator and standard errors)

**Regime.** Fixed misspecification of the linear constraint under the unrestricted normal limit and converging positive definite weight used in (8.40). Section 8.13 adds no moment condition.

**Delivers.** Asymptotic normality about the pseudo-true value formed with the sample weight, including the efficient-weight specialization.

**Statement.**
We can also show that $\widetilde{\beta} _ {\mathrm{md}}$ has an asymptotic normal distribution.

In particular

$$
    \sqrt{n}\left(\widetilde{\beta} _ {\mathrm{emd}}-\beta _ {n}^{\ast}\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑽 _ {\beta}^{\ast}\right) .
$$

This means that even when the constraint (8.1) is misspecified the conventional covariance matrix estimator (8.35) and standard errors (8.36) are appropriate measures of the sampling variance though the distributions are centered at the pseudo-true values (projections) $\beta _ {n}^{\ast}$ rather than $\beta$. The fact that the estimators are biased is an unavoidable consequence of misspecification.

**Referenced equations:**

$$
    \widetilde{\beta} _ {\mathrm{md}} \underset{p}{\longrightarrow} \beta _ {\mathrm{md}}^{\ast}=\beta-𝑾^{-1} 𝑹\left(𝑹^{\prime} 𝑾^{-1} 𝑹\right)^{-1}\left(𝒄^{\ast}-𝒄\right) \text {. } \qquad (8.38)
$$

$$
    \beta _ {n}^{\ast}=\beta-\widehat{𝑾}^{-1} 𝑹\left(𝑹^{\prime} \widehat{𝑾}^{-1} 𝑹\right)^{-1}\left(𝒄^{\ast}-𝒄\right) . \qquad (8.39)
$$

$$
    𝑹^{\prime} \beta=𝒄 \qquad (8.1)
$$

$$
    \widetilde{𝑽} _ {\beta, \text { emd }}=\widetilde{𝑽} _ {\beta}-\widetilde{𝑽} _ {\beta} 𝑹\left(𝑹^{\prime} \widetilde{𝑽} _ {\beta} 𝑹\right)^{-1} 𝑹^{\prime} \widetilde{𝑽} _ {\beta} . \qquad (8.35)
$$

$$
    s\left(h^{\prime} \widetilde{\beta}\right)=\left(n^{-1} h^{\prime} \widetilde{𝑽} _ {\beta, \text { emd }} h\right)^{1 / 2} . \qquad (8.36)
$$

**Proof.**
(Note that (8.38) and (8.39) are different!) Then

$$
    \begin{aligned}
    \sqrt{n}\left(\widetilde{\beta} _ {\mathrm{md}}-\beta _ {n}^{\ast}\right) & =\sqrt{n}(\widehat{\beta}-\beta)-\widehat{𝑾}^{-1} 𝑹\left(𝑹^{\prime} \widehat{𝑾}^{-1} 𝑹\right)^{-1} \sqrt{n}\left(𝑹^{\prime} \widehat{\beta}-𝒄^{\ast}\right) \cr
    & =\left(𝑰 _ {k}-\widehat{𝑾}^{-1} 𝑹\left(𝑹^{\prime} \widehat{𝑾}^{-1} 𝑹\right)^{-1} 𝑹^{\prime}\right) \sqrt{n}(\widehat{\beta}-\beta) \cr
    & \xrightarrow[d]{ }\left(𝑰 _ {k}-𝑾^{-1} 𝑹\left(𝑹^{\prime} 𝑾^{-1} 𝑹\right)^{-1} 𝑹^{\prime}\right) \mathrm{N}\left(0, 𝑽 _ {\beta}\right) \cr
    & =\mathrm{N}\left(0, 𝑽 _ {\beta}(𝑾)\right) . \qquad (8.40)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Two subtle distinctions are critical for Lean 4 formalization of fixed misspecification ($𝑹^{\prime}\beta = 𝒄^{\ast} \ne 𝒄$): (1) *Random vs deterministic centering*: Under `Assumption 7.2`, $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$, and `Assumption 8.2` (plus ${\Omega \gt 0}$ and *unrestricted-residual* $\widehat{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$ for $\widetilde{\beta} _ {\mathrm{emd}}$), centering at the *sample-weight* pseudo-true vector $\beta _ {n}^{\ast}$ in (8.39) cancels $-\widehat{𝑾}^{-1}𝑹(𝑹^{\prime}\widehat{𝑾}^{-1}𝑹)^{-1}(𝒄^{\ast} - 𝒄)$ algebraically, so (8.40) holds by `Theorem 7.3`, `Theorem 6.6`, and `Theorem 6.7` (with $𝑽 _ {\beta}^{\ast} = 𝑽 _ {\beta,\mathrm{emd}}$ from (8.26)). However, if one centers instead at the *deterministic* population projection $\beta _ {\mathrm{md}}^{\ast}$ in (8.38) when $\widehat{𝑾}$ is estimated at rate $\sqrt{n}$ (such as $\widehat{𝑾} = \widehat{𝑸} _ {XX}$ or $\widehat{𝑽} _ {\beta}^{-1}$) and $𝒄^{\ast} \ne 𝒄$ is fixed, then $\sqrt{n}(\beta _ {n}^{\ast} - \beta _ {\mathrm{md}}^{\ast}) = O _ {p}(1)$ is non-negligible and alters the limiting covariance (for CLS, $\sqrt{n}(\widetilde{\beta} _ {\mathrm{cls}} - \beta _ {\mathrm{cls}}^{\ast})$ is governed by the misspecified score $X _ {i}(Y _ {i} - X _ {i}^{\prime}\beta _ {\mathrm{cls}}^{\ast})$; for EMD, $\sqrt{n}(\widehat{𝑽} _ {\beta} - 𝑽 _ {\beta})$ even requires finite eighth moments). (2) *Caveat on restricted-residual variance (8.35)*: Under *fixed* misspecification $𝒄^{\ast} \ne 𝒄$, the EMD residuals satisfy $\widetilde{e} _ {i} = Y _ {i} - X _ {i}^{\prime}\widetilde{\beta} _ {\mathrm{emd}} = e _ {i} + X _ {i}^{\prime}(\beta - \beta _ {\mathrm{emd}}^{\ast}) + o _ {p}(1)\Vert X _ {i}\Vert$, so $\widetilde{\Omega}$ in Section 8.10 converges in probability to $𝔼[XX^{\prime}(e + X^{\prime}(\beta - \beta _ {\mathrm{emd}}^{\ast}))^{2}] \ne \Omega$; thus under fixed misspecification $𝑽 _ {\beta}^{\ast}$ is consistently estimated using the *unrestricted* OLS estimator $\widehat{𝑽} _ {\beta} - \widehat{𝑽} _ {\beta}𝑹(𝑹^{\prime}\widehat{𝑽} _ {\beta}𝑹)^{-1}𝑹^{\prime}\widehat{𝑽} _ {\beta}$, whereas (8.35) built from $\widetilde{e} _ {i}$ is consistent for $𝑽 _ {\beta}^{\ast}$ under correct specification or $O(n^{-1/2})$ local misspecification (8.41).

**Note.** Section 8.13 subtracts the sample-weight pseudo-true value and applies the unrestricted normal limit in the four rows ending at (8.40). The covariance function is given by (8.24). The efficient variance denoted by a star here is the matrix in (8.26). Section 8.13 Misspecification. Source passage: Ch_08/Ch_08.md, lines 847-847, 865-871; proof lines 854-863; manuscript p. 213-214.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch08/AsymptoticMDAndNonlinear.lean#L1840-L1936)

---

### Definition (8.13 sample-weight pseudo-true value)

**Depends on:** Definition (8.1 linear constraints), Definition (8.5 minimum distance estimator)

**Statement.**
The trick is to define the pseudo-true value

$$
    \beta _ {n}^{\ast}=\beta-\widehat{𝑾}^{-1} 𝑹\left(𝑹^{\prime} \widehat{𝑾}^{-1} 𝑹\right)^{-1}\left(𝒄^{\ast}-𝒄\right) . \qquad (8.39)
$$

**Note (addendum).** Mathematical completion: Defined on the event $\lbrace\widehat{𝑾} \gt 0\rbrace$ (which has probability tending to ${1}$ under `Assumption 8.2` when $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$), $\beta _ {n}^{\ast}$ satisfies $𝑹^{\prime}\beta _ {n}^{\ast} = 𝑹^{\prime}\beta - (𝒄^{\ast} - 𝒄) = 𝒄$ and equals the sample-weighted projection $\mathop{\mathrm{argmin}}\nolimits _ {b \in B}(b - \beta)^{\prime}\widehat{𝑾}(b - \beta)$. Whenever $\widehat{𝑾}$ is data-dependent and $𝒄^{\ast} \ne 𝒄$, $\beta _ {n}^{\ast}$ is a random vector satisfying $\beta _ {n}^{\ast} \xrightarrow{p} \beta _ {\mathrm{md}}^{\ast}$ (`Theorem 6.6`) with $\sqrt{n}(\beta _ {n}^{\ast} - \beta _ {\mathrm{md}}^{\ast}) = O _ {p}(1)$ whenever $\sqrt{n}(\widehat{𝑾} - 𝑾) = O _ {p}(1)$.

**Note.** The centering coefficient uses the sample weight. The true right-hand side is the c-star introduced at the beginning of Section 8.13. Section 8.13 Misspecification. Source passage: Ch_08/Ch_08.md, lines 848-852; manuscript p. 213.

---

[Previous part](part_03.md) · [Next part](part_05.md)
