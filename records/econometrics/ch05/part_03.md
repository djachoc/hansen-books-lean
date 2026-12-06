[Econometrics: records](../README.md) / [`ch05`](../ch05.md) / part 3 of 3

### Theorem 5.12

**Depends on:** Definition (5.12 two-sided t test), Definition (5.12 critical value and significance level), Theorem 5.8

**Regime.** Independent observations in the normal regression model, conditional on the design with invertible regressor cross-product. Inherited: Definition (5.5 normal regression model). Single coefficient null hypothesis at its specified value.

**Delivers.** Exact size α for the two-sided t test.

**Statement.**
**Theorem 5.12** In the normal regression model if the null hypothesis (5.13) is true, then for $\vert T\vert$ defined in (5.14) $T \sim t _ {n-k}$. If $c$ is set so that $ℙ\left[\left\vert t _ {n-k}\right\vert \geq c\right]=$ $\alpha$,then the test "Reject $ℍ _ {0}$ in favor of $ℍ _ {1}$ if $\vert T\vert\gt c$ " has significance level $\alpha$.

**Referenced equations:**

$$
    ℍ _ {0}: \beta=\beta _ {0} . \qquad (5.13)
$$

$$
    \vert T\vert=\left\vert\frac{\widehat{\beta}-\beta _ {0}}{s(\widehat{\beta})}\right\vert . \qquad (5.14)
$$

**Proof.**
When the null hypothesis is true $T$ has an exact $t _ {n-k}$ distribution in the normal regression model. Thus for a given value of $c$ the probability of false rejection is

$$
    \begin{aligned}
    ℙ\left[\text { Reject } ℍ _ {0} \mid ℍ _ {0}\right] & =ℙ\left[\vert T\vert\gt c \mid ℍ _ {0}\right] \cr
    & =ℙ\left[T\gt c \mid ℍ _ {0}\right]+ℙ\left[T\lt-c \mid ℍ _ {0}\right] \cr
    & =1-F(c)+F(-c) \cr
    & =2(1-F(c))
    \end{aligned}
$$

where $F(u)$ is the $t _ {n-k}$ distribution function. This is the probability of false rejection and is decreasing in the critical value $c$.

We then select $c$ so that $F(c)=1-\alpha / 2$, which means that $c$ is the $1-\alpha / 2$ quantile (inverse CDF) of the $t _ {n-k}$ distribution, the same as used for confidence intervals. With this choice the decision rule "Reject $ℍ _ {0}$ if $\vert T\vert\gt c$ " has a significance level (false rejection probability) of $\alpha$.

**Note (addendum).** Mathematical completion: Assume $\alpha \in (0, 1)$, $n \gt k \ge 1$, $\sigma^{2} \gt 0$, mutually independent observations in `Definition (5.5 normal regression model)`, $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$, and $\beta _ {j} = \beta _ {0}$. Under $ℍ _ {0}$, `Theorem 5.8` gives $T \sim t _ {n-k}$ both conditionally on $𝑿$ and unconditionally. Notice three exact details in the size derivation: (i) for $\alpha \in (0, 1)$, $1 - \alpha/2 \in (1/2, 1)$ implies $c = F^{-1}(1 - \alpha/2) \gt F^{-1}(1/2) = 0$, so the tail events $\lbrace T \gt c\rbrace$ and $\lbrace T \lt -c\rbrace$ are disjoint; (ii) because $t _ {n-k}$ has a continuous Lebesgue density, $ℙ(\vert t _ {n-k}\vert = c) = 0$ and $ℙ(T = -c) = 0$, reconciling the weak inequality $ℙ[\vert t _ {n-k}\vert \ge c] = \alpha$ in the theorem statement with the strict rejection rule $\vert T\vert \gt c$ and validating $ℙ(T \lt -c) = F(-c)$; and (iii) symmetry $F(-c) = 1 - F(c)$ yields $ℙ(\vert T\vert \gt c \mid 𝑿) = ℙ(\vert T\vert \gt c) = 2(1 - F(c)) = \alpha$ both conditionally on $𝑿$ and unconditionally (moreover, $\vert T\vert \gt c \iff \beta _ {0} \notin \widehat{C}$ for $\widehat{C}$ in `Theorem 5.9`).

**Note.** The end of folio 150 sums both tails under the null and selects the critical value. Section 5.12 t Test. Source passage: Ch_05/Ch_05.md, lines 577-577; proof lines 562-573, 575-575; manuscript p. 151.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch05/ExactInferenceAndCRLB.lean#L1726-L1773)

---

### Definition (5.12 p-value)

**Depends on:** Definition (5.12 critical value and significance level)

**Statement.**
To report the result of a hypothesis test we need to pre-determine the significance level $\alpha$ in order to calculate the critical value $c$. This can be inconvenient and arbitrary. A simplification is to report what is known as the **p-value** of the test. In general, when a test takes the form "Reject $ℍ _ {0}$ if $S\gt c$ " and $S$ has null distribution $G(u)$ then the p-value of the test is $p=1-G(S)$. A test with significance level $\alpha$ can be restated as "Reject $ℍ _ {0}$ if $p\lt\alpha$ ". It is sufficient to report the p-value $p$ and we can interpret the value of $p$ as indexing the test's strength of rejection of the null hypothesis.

A p-value reports the strength of evidence against $ℍ _ {0}$ but is not itself a probability. A common misunderstanding is that the p-value is the "probability that the null hypothesis is true". This is an incorrect interpretation. It is a statistic, is random, and is a measure of the evidence against $ℍ _ {0}$. Nothing more.

**Note (addendum).** Mathematical completion: Let $S$ be a real-valued test statistic with null CDF $G(u) = ℙ _ {ℍ _ {0}}(S \le u)$ (`hansen_2022_probabilitystatistics :: Definition (13.15 p-value)`, `hansen_2022_probabilitystatistics :: Result (13.15 p-value rejection rule)`). When $G$ is continuous and strictly increasing on the support of $S$—as holds for $S = \vert T\vert$ under $ℍ _ {0}$ in `Theorem 5.12`, where $G(u) = 2F _ {n-k}(u) - 1$ on $[0, \infty)$ is a strictly increasing $C^{\infty}$ bijection onto $[0, 1)$—setting $c = G^{-1}(1 - \alpha)$ for $\alpha \in (0, 1)$ gives the exact samplewise equivalence $S \gt c \iff G(S) \gt 1 - \alpha \iff p = 1 - G(S) \lt \alpha$, and under $ℍ _ {0}$ the random statistic $p = 1 - G(S)$ follows the exact $\mathrm{Uniform}(0, 1)$ distribution ($ℙ _ {ℍ _ {0}}(p \le \alpha) = ℙ _ {ℍ _ {0}}(S \ge G^{-1}(1 - \alpha)) = 1 - G(G^{-1}(1 - \alpha)) = \alpha$ for all $\alpha \in (0, 1){}$).

**Note.** Section 5.12 t Test. Source passage: Ch_05/Ch_05.md, lines 579-579, 583-583; manuscript p. 151.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Definition (5.13 joint exclusion restriction)

**Depends on:** Definition (5.5 normal regression model)

**Statement.**
Partition the regressors as $X=\left(X _ {1}^{\prime}, X _ {2}^{\prime}\right)$ and similarly partition the coefficient vector as $\beta=\left(\beta _ {1}^{\prime}, \beta _ {2}^{\prime}\right)^{\prime}$. The regression model can be written as

$$
    Y=X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+e . \qquad (5.15)
$$

Let $k=\mathop{\mathrm{dim}}\nolimits(X), k _ {1}=\mathop{\mathrm{dim}}\nolimits\left(X _ {1}\right)$, and $q=\mathop{\mathrm{dim}}\nolimits\left(X _ {2}\right)$, so that $k=k _ {1}+q$. Partition the variables so that the hypothesis is that the second set of coefficients are zero, or

$$
    ℍ _ {0}: \beta _ {2}=0 . \qquad (5.16)
$$

If $ℍ _ {0}$ is true then the regressors $X _ {2}$ can be omitted from the regression. In this case we can write (5.15) as

$$
    Y=X _ {1}^{\prime} \beta _ {1}+e . \qquad (5.17)
$$

We call (5.17) the null model. The alternative hypothesis is that at least one element of $\beta _ {2}$ is non-zero and is written as $ℍ _ {1}: \beta _ {2} \neq 0$.

**Note (printed slip).** The partition of the regressors is printed as $X=\left(X _ {1}^{\prime}, X _ {2}^{\prime}\right)$, without the outer transpose. Read $X=\left(X _ {1}^{\prime}, X _ {2}^{\prime}\right)^{\prime}$, a column vector partitioned like $\beta=\left(\beta _ {1}^{\prime}, \beta _ {2}^{\prime}\right)^{\prime}$.

**Note (addendum).** Mathematical completion: Well-posedness of the partitioned exclusion test in Section 5.13 requires $q = \mathop{\mathrm{dim}}\nolimits(X _ {2}) \ge 1$, $k _ {1} = \mathop{\mathrm{dim}}\nolimits(X _ {1}) \ge 1$ (if $k _ {1} = 0$, so $q = k$ tests $ℍ _ {0} : \beta = 𝟎$, the null model $Y = e$ has no regressors and sets $𝑷 _ {1} = 𝟎$, $\widetilde{𝒆} = 𝒀$, $\widetilde{\sigma}^{2} = n^{-1}𝒀'𝒀$ without inverting $𝑿 _ {1}'𝑿 _ {1}$), and $n \gt k = k _ {1} + q$. More generally, any full-row-rank linear hypothesis $ℍ _ {0} : 𝑹'\beta = 𝒓$ ($𝑹 \in ℝ^{k \times q}$ of rank $q \le k$) reduces algebraically to (5.16) after subtracting $𝑿\beta^{\ast}$ (for any $\beta^{\ast}$ solving $𝑹'\beta^{\ast} = 𝒓$) and applying a nonsingular $k \times k$ basis transformation to the columns of $𝑿$.

**Note.** Section 5.13 Likelihood Ratio Test. Source passage: Ch_05/Ch_05.md, lines 589-607; manuscript p. 151.

---

### Definition (5.13 likelihood ratio test)

**Depends on:** Definition (5.5 likelihood)

**Statement.**
When models are estimated by maximum likelihood a well-accepted testing procedure is to reject $ℍ _ {0}$ in favor of $ℍ _ {1}$ for large values of the Likelihood Ratio – the ratio of the maximized likelihood function under $ℍ _ {1}$ and $ℍ _ {0}$, respectively.

**Note (addendum).** Mathematical completion: In nested parametric testing with $\Theta _ {0} \subset \Theta$ and $\Theta _ {1} = \Theta \setminus \Theta _ {0}$ (`hansen_2022_probabilitystatistics :: Definition (13.16 likelihood ratio test for a composite null)`), the standard likelihood ratio is defined with the unconstrained supremum over the full parameter space $\Theta = \Theta _ {0} \cup \Theta _ {1}$ in the numerator, $\Lambda _ {n} := \bigl(\sup _ {\theta \in \Theta} L _ {n}(\theta)\bigr) / \bigl(\sup _ {\theta \in \Theta _ {0}} L _ {n}(\theta)\bigr) \ge 1$ (which equals $\bigl(\sup _ {\theta \in \Theta _ {1}} L _ {n}(\theta)\bigr) / \bigl(\sup _ {\theta \in \Theta _ {0}} L _ {n}(\theta)\bigr)$ whenever $\ell _ {n}$ is continuous on $\Theta$ and $\Theta _ {1}$ is dense in $\Theta$, as for $\Theta _ {0} = \lbrace\beta _ {2} = 𝟎\rbrace$ in $ℝ^{k} \times (0, \infty){}$), guaranteeing $\mathrm{LR} = 2\log\Lambda _ {n} \ge 0$ on every sample where both suprema are finite and positive.

**Note.** Section 5.13 Likelihood Ratio Test. Source passage: Ch_05/Ch_05.md, lines 609-609; manuscript p. 151.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Result (5.13 normal regression log-likelihood ratio)

**Depends on:** Definition (5.13 likelihood ratio test), Definition (5.13 joint exclusion restriction), Result (5.5 maximized log-likelihood), Result (5.5 normal regression maximum likelihood estimates)

**Regime.** Independent observations in the normal regression model, conditional on the design with invertible regressor cross-product. Inherited: Definition (5.5 normal regression model). Nested restricted and unrestricted regressions.

**Delivers.** Twice the log-likelihood difference equals n times the log ratio of the two fitted variances.

**Statement.**
A classic testing procedure is to reject $ℍ _ {0}$ for large values of the ratio of the maximized likelihoods. Equivalently the test rejects $ℍ _ {0}$ for large values of twice the difference in the log-likelihood functions. (Multiplying the likelihood difference by two turns out to be a useful scaling.) This equals

$$
    \begin{aligned}
    \mathrm{LR} & =2\left(\ell _ {n}\left(\widehat{\beta}, \widehat{\sigma}^{2}\right)-\ell _ {n}\left(\widetilde{\beta} _ {1}, \widetilde{\sigma}^{2}\right)\right) \cr
    & =2\left(\left(-\frac{n}{2} \log \left(2 \pi \widehat{\sigma}^{2}\right)-\frac{n}{2}\right)-\left(-\frac{n}{2} \log \left(2 \pi \widetilde{\sigma}^{2}\right)-\frac{n}{2}\right)\right) \cr
    & =n \log \left(\frac{\widetilde{\sigma}^{2}}{\widehat{\sigma}^{2}}\right) . \qquad (5.18)
    \end{aligned}
$$

**Referenced equations:**

$$
    \ell _ {n}\left(\widehat{\beta} _ {\mathrm{mle}}, \widehat{\sigma} _ {\mathrm{mle}}^{2}\right)=-\frac{n}{2} \log \left(2 \pi \widehat{\sigma} _ {\mathrm{mle}}^{2}\right)-\frac{n}{2} . \qquad (5.6)
$$

$$
    Y=X _ {1}^{\prime} \beta _ {1}+e . \qquad (5.17)
$$

**Proof.**
We now construct this statistic in the normal regression model. Recall from (5.6) that the maximized log-likelihood equals

$$
    \ell _ {n}\left(\widehat{\beta}, \widehat{\sigma}^{2}\right)=-\frac{n}{2} \log \left(2 \pi \widehat{\sigma}^{2}\right)-\frac{n}{2} .
$$

We similarly calculate the maximized log-likelihood for the constrained model (5.17). By the same steps for derivation of the unconstrained MLE we find that the MLE for (5.17) is OLS of $Y$ on $X _ {1}$. We can write this estimator as

$$
    \widetilde{\beta} _ {1}=\left(𝑿 _ {1}^{\prime} 𝑿 _ {1}\right)^{-1} 𝑿 _ {1}^{\prime} 𝒀
$$

with residual $\widetilde{e} _ {i}=Y _ {i}-X _ {1 i}^{\prime} \widetilde{\beta} _ {1}$ and error variance estimate $\widetilde{\sigma}^{2}=\frac{1}{n} \sum _ {i=1}^{n} \widetilde{e} _ {i}^{2}$. We use tildes “~” rather than hats “^” above the constrained estimates to distinguish them from the unconstrained estimates.
You can calculate similar to (5.6) that the maximized constrained log-likelihood is

$$
    \ell _ {n}\left(\widetilde{\beta} _ {1}, \widetilde{\sigma}^{2}\right)=-\frac{n}{2} \log \left(2 \pi \widetilde{\sigma}^{2}\right)-\frac{n}{2} .
$$

**Note (addendum).** Mathematical completion: Assume $n \gt k = k _ {1} + q$ ($q \ge 1$, $k _ {1} \ge 1$; if $k _ {1} = 0$, $\widetilde{\sigma}^{2} = n^{-1}𝒀'𝒀$), $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $\widehat{\sigma}^{2} \gt 0$ (which holds almost surely when $\sigma^{2} \gt 0$ and $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$). Note first that $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ automatically implies full column rank $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {1}) = k _ {1}$ of the submatrix $𝑿 _ {1}$, so $𝑿 _ {1}'𝑿 _ {1} \gt 0$ is invertible. Second, because $\mathop{\mathrm{col}}\nolimits(𝑿 _ {1}) \subset \mathop{\mathrm{col}}\nolimits(𝑿)$, the orthogonal projections $𝑷 = 𝑿(𝑿'𝑿)^{-1}𝑿'$ and $𝑷 _ {1} = 𝑿 _ {1}(𝑿 _ {1}'𝑿 _ {1})^{-1}𝑿 _ {1}'$ satisfy $𝑷𝑷 _ {1} = 𝑷 _ {1}$, so $n(\widetilde{\sigma}^{2} - \widehat{\sigma}^{2}) = 𝒀'(𝑰 _ {n} - 𝑷 _ {1})𝒀 - 𝒀'(𝑰 _ {n} - 𝑷)𝒀 = 𝒀'(𝑷 - 𝑷 _ {1})𝒀 = \Vert(𝑷 - 𝑷 _ {1})𝒀\Vert^{2} \ge 0$; hence $\widetilde{\sigma}^{2} \ge \widehat{\sigma}^{2} \gt 0$, ensuring both maximized log-likelihoods are finite and $\mathrm{LR} = n\log(\widetilde{\sigma}^{2}/\widehat{\sigma}^{2}) \ge 0$.

**Note.** The text calculates both maximized likelihoods before substituting into the three-line LR display. Section 5.13 Likelihood Ratio Test. Source passage: Ch_05/Ch_05.md, lines 629-637; proof lines 610-627; manuscript p. 152.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch05/ExactInferenceAndCRLB.lean#L1938-L1991)

---

### Result (5.13 equivalent F statistic)

**Depends on:** Result (5.13 normal regression log-likelihood ratio), Definition (5.13 joint exclusion restriction), Exercise 5.10

**Regime.** Independent observations in the normal regression model, conditional on the design with invertible regressor cross-product. Inherited: Definition (5.5 normal regression model). q joint coefficient exclusions.

**Delivers.** Rejection for large LR is equivalent to rejection for large F.

**Statement.**
The likelihood ratio test rejects $ℍ _ {0}$ for large values of LR, or equivalently (see Exercise 5.10) for large values of

$$
    \mathrm{F}=\frac{\left(\widetilde{\sigma}^{2}-\widehat{\sigma}^{2}\right) / q}{\widehat{\sigma}^{2} /(n-k)} . \qquad (5.19)
$$

This is known as the $F$ statistic for the test of hypothesis $ℍ _ {0}$ against $ℍ _ {1}$.

**Proof.** Not proved in source. The book says: “The likelihood ratio test rejects ℍ₀ for large values of LR, or equivalently (see Exercise 5.10) for large values of” the statistic in (5.19).

**Note (addendum).** Mathematical completion (omitted proof of equivalence of LR and F tests): Assume $n \gt k = k _ {1} + q$ with $q \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $\widehat{\sigma}^{2} \gt 0$ (which implies $\widetilde{\sigma}^{2} \ge \widehat{\sigma}^{2} \gt 0$, $\mathrm{LR} \ge 0$, and $\mathrm{F} \ge 0$ by `Result (5.13 normal regression log-likelihood ratio)`). Dividing numerator and denominator of (5.19) by $\widehat{\sigma}^{2} \gt 0$ gives $\frac{\widetilde{\sigma}^{2}}{\widehat{\sigma}^{2}} - 1 = \frac{q}{n - k}\mathrm{F}$, so substituting $\frac{\widetilde{\sigma}^{2}}{\widehat{\sigma}^{2}} = 1 + \frac{q}{n - k}\mathrm{F}$ into (5.18) yields the exact deterministic identity $\mathrm{LR} = g(\mathrm{F}) := n\log\bigl(1 + \frac{q}{n - k}\mathrm{F}\bigr)$ on $[0, \infty)$. Because $n \gt 0$ and $\frac{q}{n - k} \gt 0$, $g : [0, \infty) \to [0, \infty)$ is a strictly increasing $C^{\infty}$ bijection with inverse $g^{-1}(u) = \frac{n - k}{q}(\exp(u/n) - 1)$. Consequently, for any cutoff $c _ {1} \ge 0$ and $c _ {2} := g^{-1}(c _ {1})$, $\lbrace\mathrm{LR} \gt c _ {1}\rbrace = \lbrace\mathrm{F} \gt c _ {2}\rbrace$ and $\lbrace\mathrm{LR} \ge c _ {1}\rbrace = \lbrace\mathrm{F} \ge c _ {2}\rbrace$ hold identically on every sample; in particular, when both tests are calibrated to exact finite-sample size $\alpha \in (0, 1)$, quantile equivariance under $g$ selects $c _ {1} = g(c _ {2})$ where $c _ {2} = G _ {F _ {q,n-k}}^{-1}(1 - \alpha)$, making the exact $\text{size-}\alpha$ LR and $F$ tests algebraically identical (whereas comparing $\mathrm{LR}$ against its asymptotic $\chi _ {q}^{2}$ quantile rather than $g(G _ {F _ {q,n-k}}^{-1}(1 - \alpha))$ produces a different finite-sample test that over-rejects under $ℍ _ {0}$ since $n\log(1 + \frac{q}{n-k}u)$ and $\chi _ {q}^{2}$ differ at finite $n$).

**Note.** The book defers the proof to Exercise 5.10, which is marked UNVERIFIED (an exercise posed without a solution). Section 5.13 Likelihood Ratio Test. Source passage: Ch_05/Ch_05.md, lines 639-645; manuscript p. 152.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch05/ExactInferenceAndCRLB.lean#L1993-L2066)

---

### Theorem 5.13

**Depends on:** Definition (5.5 normal regression model), Definition (5.13 joint exclusion restriction), Result (5.13 equivalent F statistic), Definition (5.12 critical value and significance level), Theorem 5.7

**Regime.** Independent observations in the normal regression model, conditional on the design with invertible regressor cross-product. Inherited: Definition (5.5 normal regression model). The q joint exclusions hold, with positive numerator and denominator degrees of freedom.

**Delivers.** Exact F null distribution and a size-α upper-tail test.

**Statement.**
**Theorem 5.13** In the normal regression model, if the null hypothesis (5.16) is true, then for $F$ defined in (5.19), $F \sim F _ {q, n-k}$. If $c$ is set so that $ℙ\left[F _ {q, n-k} \geq c\right]=\alpha$ then the test "Reject $ℍ _ {0}$ in favor of $ℍ _ {1}$ if $F\gt c$ " has significance level $\alpha$.

**Referenced equations:**

$$
    ℍ _ {0}: \beta _ {2}=0 . \qquad (5.16)
$$

$$
    \mathrm{F}=\frac{\left(\widetilde{\sigma}^{2}-\widehat{\sigma}^{2}\right) / q}{\widehat{\sigma}^{2} /(n-k)} . \qquad (5.19)
$$

$$
    \widehat{\sigma}^{2}=n^{-1} \widehat{𝒆}^{\prime} \widehat{𝒆}=n^{-1} 𝒆^{\prime} 𝑴 𝑴 𝒆=n^{-1} 𝒆^{\prime} 𝑴 𝒆 \qquad (3.28)
$$

**Proof.**
To develop an appropriate critical value we need the null distribution of F. Recall from (3.28) that $n \widehat{\sigma}^{2}=𝒆^{\prime} 𝑴 𝒆$ where $𝑴=𝑰 _ {n}-𝑷$ with $𝑷=𝑿\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime}$. Similarly, under $ℍ _ {0}, n \tilde{\sigma}^{2}=𝒆^{\prime} 𝑴 _ {1} 𝒆$ where $𝑴=$ $𝑰 _ {n}-𝑷 _ {1}$ with $𝑷 _ {1}=𝑿 _ {1}\left(𝑿 _ {1}^{\prime} 𝑿 _ {1}\right)^{-1} 𝑿 _ {1}^{\prime}$. You can calculate that $𝑴 _ {1}-𝑴=𝑷-𝑷 _ {1}$ is idempotent with rank $q$. Furthermore, $\left(𝑴 _ {1}-𝑴\right) 𝑴=0$. It follows that $𝒆^{\prime}\left(𝑴 _ {1}-𝑴\right) 𝒆 \sim \chi _ {q}^{2}$ and is independent of $𝒆^{\prime} 𝑴 𝒆$. Hence

$$
    \mathrm{F}=\frac{𝒆^{\prime}\left(𝑴 _ {1}-𝑴\right) 𝒆 / q}{𝒆^{\prime} 𝑴 𝒆 /(n-k)} \sim \frac{\chi _ {q}^{2} / q}{\chi _ {n-k}^{2} /(n-k)} \sim F _ {q, n-k}
$$

an exact $F$ distribution with degrees of freedom $q$ and $n-k$, respectively. Thus under $ℍ _ {0}$, the $F$ statistic has an exact $F$ distribution.

The critical values are selected from the upper tail of the $F$ distribution. For a given significance level $\alpha$ (typically $\alpha=0.05$ ) we select the critical value $c$ so that $ℙ\left[F _ {q, n-k} \geq c\right]=\alpha$. For example, in MATLAB the expression is `finv(1-α,q,n-k)`. The test rejects $ℍ _ {0}$ in favor of $ℍ _ {1}$ if $F\gt c$ and does not reject $ℍ _ {0}$ otherwise. The p-value of the test is $p=1-G _ {q, n-k}(F)$ where $G _ {q, n-k}(u)$ is the $F _ {q, n-k}$ distribution function. In MATLAB, the p-value is computed as `1-fcdf(f,q,n-k)`. It is equivalent to reject $ℍ _ {0}$ if $F\gt c$ or $p\lt\alpha$.

**Note (printed slip).** The derivation prints “where $𝑴=𝑰 _ {n}-𝑷 _ {1}$” for the annihilator of the restricted regression. Read $𝑴 _ {1}=𝑰 _ {n}-𝑷 _ {1}$; the symbol $𝑴$ already denotes $𝑰 _ {n}-𝑷$.

**Note (printed slip).** The derivation prints $\text{“}𝒆^{\prime}\left(𝑴 _ {1}-𝑴\right) 𝒆 \sim \chi _ {q}^{2}$”. With error variance $\sigma^{2}$ this quadratic form is $\sigma^{2}$ times a $\chi _ {q}^{2}$ variable: read $𝒆^{\prime}\left(𝑴 _ {1}-𝑴\right) 𝒆 / \sigma^{2} \sim \chi _ {q}^{2}$. The same factor multiplies $𝒆^{\prime} 𝑴 𝒆$ and cancels in the ratio, so the displayed $\mathrm{F} \sim F _ {q, n-k}$ stands.

**Note (addendum).** Mathematical completion: Assume $\alpha \in (0, 1)$, $n \gt k = k _ {1} + q$ with $q \ge 1$ ($k _ {1} \ge 1$; if $k _ {1} = 0$, set $𝑷 _ {1} = 𝟎$ and $𝑴 _ {1} = 𝑰 _ {n}$), $\sigma^{2} \gt 0$, mutually independent observations in `Definition (5.5 normal regression model)`, $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$, and $ℍ _ {0} : \beta _ {2} = 𝟎$ (so $𝒀 = 𝑿 _ {1}\beta _ {1} + 𝒆$ and $𝑴 _ {1}𝒀 = 𝑴 _ {1}𝒆$ since $𝑴 _ {1}𝑿 _ {1} = 𝟎$). Three skipped steps complete the proof both conditionally on $𝑿$ and unconditionally: (1) *Idempotence, rank* $q$*, and orthogonality*: On $\lbrace\mathop{\mathrm{rank}}\nolimits(𝑿) = k\rbrace$, $𝑿 _ {1} = 𝑿\bigl[\substack{𝑰 _ {k _ {1}}\cr 𝟎}\bigr]$ implies $𝑷𝑿 _ {1} = 𝑿 _ {1}$, hence $𝑷𝑷 _ {1} = 𝑷 _ {1}$ and $𝑷 _ {1}𝑷 = (𝑷𝑷 _ {1})' = 𝑷 _ {1}$. Therefore $𝑸 _ {\Delta} := 𝑴 _ {1} - 𝑴 = 𝑷 - 𝑷 _ {1}$ is symmetric ($𝑸 _ {\Delta}' = 𝑸 _ {\Delta}$), idempotent ($𝑸 _ {\Delta}^{2} = 𝑷^{2} - 𝑷𝑷 _ {1} - 𝑷 _ {1}𝑷 + 𝑷 _ {1}^{2} = 𝑷 - 𝑷 _ {1} = 𝑸 _ {\Delta}$), of rank $\mathop{\mathrm{rank}}\nolimits(𝑸 _ {\Delta}) = \mathop{\mathrm{tr}}\nolimits(𝑷 - 𝑷 _ {1}) = k - k _ {1} = q$ (`Result (A.11 spectral decomposition and trace of symmetric idempotent matrices)`, `Theorem 3.3`), and satisfies $𝑸 _ {\Delta}𝑴 = (𝑷 - 𝑷 _ {1})(𝑰 _ {n} - 𝑷) = 𝟎$. (2) *Conditional chi-square laws and independence*: Conditional on $𝑿$, $𝒛 := \sigma^{-1}𝒆 \mid 𝑿 \sim \mathrm{N}(𝟎, 𝑰 _ {n})$, so the stacked vector $((𝑸 _ {\Delta}𝒛)', (𝑴𝒛)')'$ is jointly normal (`Theorem 5.2`) with cross-covariance $𝑸 _ {\Delta}𝑰 _ {n}𝑴' = 𝑸 _ {\Delta}𝑴 = 𝟎$. By item 2 of `Theorem 5.3` (`hansen_2022_probabilitystatistics :: Theorem 5.13`), $𝑸 _ {\Delta}𝒛 \perp 𝑴𝒛 \mid 𝑿$, so their squared Euclidean norms $W _ {1} := \Vert 𝑸 _ {\Delta}𝒛\Vert^{2} = \sigma^{-2}𝒆'(𝑴 _ {1} - 𝑴)𝒆$ and $W _ {2} := \Vert 𝑴𝒛\Vert^{2} = \sigma^{-2}𝒆'𝑴𝒆$ are conditionally independent given $𝑿$; spectral diagonalization of symmetric idempotent $𝑸 _ {\Delta}$ (rank $q$) and $𝑴$ (rank $n - k$) as in `Theorem 5.7` gives $W _ {1} \mid 𝑿 \sim \chi _ {q}^{2}$ and $W _ {2} \mid 𝑿 \sim \chi _ {n-k}^{2}$, whence `hansen_2022_probabilitystatistics :: Theorem 5.21` yields $\mathrm{F} = (W _ {1}/q)/(W _ {2}/(n - k)) \mid 𝑿 \sim F _ {q, n-k}$. (3) *Unconditional* $F _ {q,n-k}$ *law and exact size*: Because $F _ {q, n-k}$ does not depend on $𝑿$, the law of iterated expectations $ℙ(\mathrm{F} \le u) = 𝔼[ℙ(\mathrm{F} \le u \mid 𝑿)] = G _ {q, n-k}(u)$ proves $\mathrm{F} \sim F _ {q, n-k}$ **unconditionally** (and $\mathrm{F} \perp 𝑿$) for stochastic $𝑿$, and continuity of $G _ {q, n-k}$ on $(0, \infty)$ gives $ℙ(\mathrm{F} = c) = 0$ and $ℙ(\mathrm{F} \gt c \mid 𝑿) = ℙ(\mathrm{F} \gt c) = \alpha$ at $c = G _ {q, n-k}^{-1}(1 - \alpha)$ (note also that when $q = 1$, $\mathrm{F} = T^{2}$ recovers `Theorem 5.12`).

**Note.** Section 5.13 derives the ratio of independent quadratic forms and selects its upper-tail critical value. Section 5.13 Likelihood Ratio Test. Source passage: Ch_05/Ch_05.md, lines 659-659; proof lines 647-655; manuscript p. 152.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch05/ExactInferenceAndCRLB.lean#L2072-L2334)

---

### Definition (5.14 likelihood scores)

**Depends on:** Definition (5.5 normal regression likelihood and log-likelihood)

**Statement.**
The likelihood scores for the normal regression model are

$$
    \frac{\partial}{\partial \beta} \ell _ {n}\left(\beta, \sigma^{2}\right)=\frac{1}{\sigma^{2}} \sum _ {i=1}^{n} X _ {i}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)=\frac{1}{\sigma^{2}} \sum _ {i=1}^{n} X _ {i} e _ {i}
$$

and

$$
    \frac{\partial}{\partial \sigma^{2}} \ell _ {n}\left(\beta, \sigma^{2}\right)=-\frac{n}{2 \sigma^{2}}+\frac{1}{2 \sigma^{4}} \sum _ {i=1}^{n}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)^{2}=\frac{1}{2 \sigma^{4}} \sum _ {i=1}^{n}\left(e _ {i}^{2}-\sigma^{2}\right) .
$$

**Note (addendum).** Mathematical completion: Requires $(\beta, \sigma^{2})$ in the open parameter space $\Theta = ℝ^{k} \times (0, \infty)$ ($n \ge 1$). Differentiating $\ell _ {n}(\beta, \sigma^{2})$ in (5.2) via $\frac{\partial}{\partial\beta}(Y _ {i} - X _ {i}'\beta)^{2} = -2X _ {i}(Y _ {i} - X _ {i}'\beta)$ and scalar derivatives $\frac{\partial}{\partial(\sigma^{2})}\log(2\pi\sigma^{2}) = \sigma^{-2}$, $\frac{\partial}{\partial(\sigma^{2})}(\sigma^{-2}) = -\sigma^{-4}$ yields the $(k + 1) \times 1$ score vector $S _ {n}(\beta, \sigma^{2}) = \bigl(\sigma^{-2}𝒆'𝑿,\thinspace (2\sigma^{4})^{-1}\sum _ {i=1}^{n}(e _ {i}^{2} - \sigma^{2})\bigr)'$. Under $𝒆 \mid 𝑿 \sim \mathrm{N}(𝟎, \sigma^{2}𝑰 _ {n})$, $𝔼[𝒆 \mid 𝑿] = 𝟎$ and $𝔼[e _ {i}^{2} \mid 𝑿] = \sigma^{2}$ immediately verify $𝔼[S _ {n}(\beta, \sigma^{2}) \mid 𝑿] = 𝟎$ (`hansen_2022_probabilitystatistics :: Theorem 10.4`).

**Note.** Section 5.14 Information Bound for Normal Regression. Source passage: Ch_05/Ch_05.md, lines 667-677; manuscript p. 153.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Result (5.14 normal regression information matrix)

**Depends on:** Definition (5.14 likelihood scores), Exercise 5.11

**Regime.** Independent observations in the normal regression model, conditional on the design with invertible regressor cross-product. Inherited: Definition (5.5 normal regression model).

**Delivers.** Conditional information matrix for the coefficient and variance parameters.

**Statement.**
It follows that the information matrix is

$$
    ℐ=\mathop{\mathrm{var}}\nolimits\left[\begin{array}{c}
    \frac{\partial}{\partial\beta}\ell(\beta,\sigma^{2})\cr
    \frac{\partial}{\partial\sigma^{2}}\ell(\beta,\sigma^{2})
    \end{array}\thinspace\middle\vert\thinspace 𝑿\right]
    =\left(\begin{array}{cc}
    \frac{1}{\sigma^{2}}𝑿^{\prime}𝑿 & 0\cr
    0 & \frac{2\sigma^{4}}{n}
    \end{array}\right) \qquad (5.20)
$$

(see Exercise 5.11).

**Proof.** Not proved in source. The book says: “(see Exercise 5.11).”

**Note (printed slip).** Equation (5.20) prints $\frac{2 \sigma^{4}}{n}$ as the lower-right entry of the information matrix. Read $\frac{n}{2 \sigma^{4}}$: the $\sigma^{2}$ score $\frac{1}{2 \sigma^{4}} \sum _ {i=1}^{n}\left(e _ {i}^{2}-\sigma^{2}\right)$ has variance $n /\left(2 \sigma^{4}\right)$, and $2 \sigma^{4} / n$ is its inverse, the entry of the Cramér-Rao bound displayed next.

**Note (addendum).** Mathematical completion (omitted proof of block-diagonal Fisher information): Assume mutually independent observations in `Definition (5.5 normal regression model)` with $n \ge 1$ and $\sigma^{2} \gt 0$, so conditional on $𝑿$, $e _ {1}, \dots, e _ {n}$ are i.i.d. $\mathrm{N}(0, \sigma^{2})$ (in (5.20), $\ell(\beta, \sigma^{2})$ denotes $\ell _ {n}(\beta, \sigma^{2})$, and as noted in the slip remark, the lower-right entry is $\frac{n}{2\sigma^{4}}$). Write $S _ {\beta} := \frac{\partial}{\partial\beta}\ell _ {n}(\beta, \sigma^{2}) = \sigma^{-2}𝑿'𝒆$ and $S _ {\sigma^{2}} := \frac{\partial}{\partial\sigma^{2}}\ell _ {n}(\beta, \sigma^{2}) = \frac{1}{2\sigma^{4}}\sum _ {i=1}^{n}(e _ {i}^{2} - \sigma^{2})$, both having conditional expectation zero given $𝑿$. (1) *Upper-left* $k \times k$ *block*: $\mathop{\mathrm{var}}\nolimits[S _ {\beta} \mid 𝑿] = \sigma^{-4}𝑿'\mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿]𝑿 = \sigma^{-4}𝑿'(\sigma^{2}𝑰 _ {n})𝑿 = \sigma^{-2}𝑿'𝑿$. (2) *Off-diagonal blocks*: $\mathop{\mathrm{cov}}\nolimits(S _ {\beta}, S _ {\sigma^{2}} \mid 𝑿) = \frac{1}{2\sigma^{6}}\sum _ {i=1}^{n}\sum _ {j=1}^{n} X _ {i}𝔼[e _ {i}(e _ {j}^{2} - \sigma^{2}) \mid 𝑿]$; for $i \ne j$, conditional independence gives $𝔼[e _ {i} \mid 𝑿]𝔼[e _ {j}^{2} - \sigma^{2} \mid 𝑿] = 0$, while for $i = j$, writing $e _ {i} = \sigma Z _ {i}$ ($Z _ {i} \sim \mathrm{N}(0, 1){}$) and applying item 2 of `Theorem 5.1` ($𝔼[Z _ {i}^{3}] = 𝔼[Z _ {i}] = 0$) gives $𝔼[e _ {i}^{3} - \sigma^{2}e _ {i} \mid 𝑿] = 0$, so $\mathop{\mathrm{cov}}\nolimits(S _ {\beta}, S _ {\sigma^{2}} \mid 𝑿) = 𝟎$. (3) *Lower-right* ${1 \times 1}$ *block*: Conditional independence across $i$ gives $\mathop{\mathrm{var}}\nolimits[S _ {\sigma^{2}} \mid 𝑿] = \frac{1}{4\sigma^{8}}\sum _ {i=1}^{n}\mathop{\mathrm{var}}\nolimits[e _ {i}^{2} \mid 𝑿]$; since $e _ {i}^{2} = \sigma^{2}Z _ {i}^{2}$ with $𝔼[Z _ {i}^{2}] = 1$ and $𝔼[Z _ {i}^{4}] = 3!! = 3$ by item 3 of `Theorem 5.1`, $\mathop{\mathrm{var}}\nolimits[e _ {i}^{2} \mid 𝑿] = \sigma^{4}(3 - 1^{2}) = 2\sigma^{4}$, yielding $\mathop{\mathrm{var}}\nolimits[S _ {\sigma^{2}} \mid 𝑿] = \frac{2n\sigma^{4}}{4\sigma^{8}} = \frac{n}{2\sigma^{4}}$ (matching $-𝔼[\nabla _ {\theta}^{2}\ell _ {n}(\beta, \sigma^{2}) \mid 𝑿]$ by `hansen_2022_probabilitystatistics :: Theorem 10.5`). Furthermore, when $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ are i.i.d. with $𝔼\Vert X\Vert^{2} \lt \infty$ and regressor law variation-free of $(\beta, \sigma^{2})$, $𝔼[S _ {n} \mid 𝑿] = 𝟎$ and the law of total variance yield the *unconditional* Fisher information $ℐ _ {\mathrm{unc}}(\beta, \sigma^{2}) = 𝔼[\mathop{\mathrm{var}}\nolimits(S _ {n} \mid 𝑿)] = \mathop{\mathrm{diag}}\nolimits\bigl(\sigma^{-2}𝔼[𝑿'𝑿],\thinspace \frac{n}{2\sigma^{4}}\bigr) = n\mathop{\mathrm{diag}}\nolimits\bigl(\sigma^{-2}𝔼[XX'],\thinspace \frac{1}{2\sigma^{4}}\bigr)$.

**Note.** The book defers the proof to Exercise 5.11, which is marked UNVERIFIED (an exercise posed without a solution). Section 5.14 Information Bound for Normal Regression. Source passage: Ch_05/Ch_05.md, lines 679-692; manuscript p. 153.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch05/ExactInferenceAndCRLB.lean#L3430-L3455)

---

### Result (5.14 Cramér-Rao lower bound)

**Depends on:** Result (5.14 normal regression information matrix), hansen_2022_probabilitystatistics :: Theorem 10.6

**Regime.** Independent observations in the normal regression model, conditional on the design with invertible regressor cross-product. Inherited: Definition (5.5 normal regression model). Unbiased estimation under the Cramér-Rao conditions referenced in Section 5.14.

**Delivers.** Covariance lower bounds for the coefficients and the error variance.

**Statement.**
The Cramér-Rao Lower Bound is

$$
    ℐ^{-1}=\left(\begin{array}{cc}
    \sigma^{2}\left(𝑿^{\prime} 𝑿\right)^{-1} & 0 \cr
    0 & \frac{2 \sigma^{4}}{n}
    \end{array}\right) .
$$

This shows that the lower bound for estimation of $\beta$ is $\sigma^{2}\left(𝑿^{\prime} 𝑿\right)^{-1}$ and the lower bound for $\sigma^{2}$ is $2 \sigma^{4} / n$.

**Proof.** Not proved in source. Section 5.14 points to the general theory: “See Chapter 10 of Probability and Statistics for Economists.”

**Note (printed slip).** The information matrix (5.20), of which this display is the inverse, is printed with $\frac{2 \sigma^{4}}{n}$ as its lower-right entry; that entry should read $\frac{n}{2 \sigma^{4}}$. The bound displayed here, with lower-right entry $\frac{2 \sigma^{4}}{n}$, is the correct inverse.

**Note (addendum).** Mathematical completion (omitted proof of conditional Cramér–Rao bound and $\widehat{\beta}$ attainment): Work conditionally on $𝑿$ on $\lbrace\mathop{\mathrm{rank}}\nolimits(𝑿) = k\rbrace$ ($n \ge k \ge 1$), with $\theta = (\beta', \sigma^{2})'$ in the open parameter space $\Theta = ℝ^{k} \times (0, \infty)$. Here the conditional normal density $f(𝒚 \mid 𝑿; \theta) = (2\pi\sigma^{2})^{-n/2}\exp\bigl(-\frac{1}{2\sigma^{2}}\Vert 𝒚 - 𝑿\beta\Vert^{2}\bigr)$ has parameter-independent support $ℝ^{n}$, is $C^{\infty}$ in $\theta \in \Theta$, and has strictly positive definite conditional Fisher information $ℐ = \mathop{\mathrm{diag}}\nolimits\bigl(\sigma^{-2}𝑿'𝑿,\thinspace \frac{n}{2\sigma^{4}}\bigr) \gt 0$ (`Result (5.14 normal regression information matrix)`). Let $\widetilde{\theta}(𝒀, 𝑿)$ be any Borel-measurable estimator satisfying $𝔼 _ {\theta}[\Vert\widetilde{\theta}\Vert^{2} \mid 𝑿] \lt \infty$ and conditional unbiasedness $\int _ {ℝ^{n}}\widetilde{\theta}(𝒚, 𝑿)f(𝒚 \mid 𝑿; \vartheta)\thinspace d𝒚 = \vartheta$ for all $\vartheta$ in an open neighborhood $U \subset \Theta$ of $\theta$. Because $f(𝒚 \mid 𝑿; \vartheta)$ forms a regular exponential family on $\Theta$, local dominated convergence justifies differentiating under the integral sign (Lehmann and Romano (2005, Theorem 2.7.1)), giving $𝑰 _ {k+1} = \int _ {ℝ^{n}}\widetilde{\theta}(𝒚, 𝑿)\nabla _ {\theta}'f(𝒚 \mid 𝑿; \theta)\thinspace d𝒚 = 𝔼 _ {\theta}[\widetilde{\theta}\thinspace S _ {n}(\theta)' \mid 𝑿] = \mathop{\mathrm{cov}}\nolimits _ {\theta}(\widetilde{\theta}, S _ {n}(\theta) \mid 𝑿)$ since $𝔼 _ {\theta}[S _ {n}(\theta) \mid 𝑿] = 𝟎$. Positive semidefiniteness of $\mathop{\mathrm{var}}\nolimits _ {\theta}[\widetilde{\theta} - \theta - ℐ^{-1}S _ {n}(\theta) \mid 𝑿] = \mathop{\mathrm{var}}\nolimits _ {\theta}[\widetilde{\theta} \mid 𝑿] - ℐ^{-1} \ge 𝟎$ then yields $\mathop{\mathrm{var}}\nolimits _ {\theta}[\widetilde{\theta} \mid 𝑿] \ge ℐ^{-1} = \mathop{\mathrm{diag}}\nolimits\bigl(\sigma^{2}(𝑿'𝑿)^{-1},\thinspace \frac{2\sigma^{4}}{n}\bigr)$, with equality iff $\widetilde{\theta} - \theta = ℐ^{-1}S _ {n}(\theta)$ almost surely. The book's two separate bounds need no jointly unbiased estimator: if $\widetilde{\beta}$ alone is unbiased for $\beta$ on $U$, the same differentiation gives $\mathop{\mathrm{cov}}\nolimits _ {\theta}(\widetilde{\beta}, S _ {n}(\theta) \mid 𝑿) = [𝑰 _ {k}, 𝟎]$, and positive semidefiniteness of $\mathop{\mathrm{var}}\nolimits _ {\theta}[\widetilde{\beta} - [𝑰 _ {k}, 𝟎]ℐ^{-1}S _ {n}(\theta) \mid 𝑿]$ gives $\mathop{\mathrm{var}}\nolimits _ {\theta}[\widetilde{\beta} \mid 𝑿] \ge \sigma^{2}(𝑿'𝑿)^{-1}$; likewise $\mathop{\mathrm{var}}\nolimits _ {\theta}[\widetilde{\sigma}^{2} \mid 𝑿] \ge 2\sigma^{4}/n$ for any $\widetilde{\sigma}^{2}$ unbiased for $\sigma^{2}$ alone. This matters when $n = k$: then no estimator is unbiased for $\sigma^{2}$ even locally, because $u(\boldsymbol{\mu}, v) = 𝔼 _ {\boldsymbol{\mu}, v}[T(𝒀)]$ under $𝒀 \sim \mathrm{N}(\boldsymbol{\mu}, v𝑰 _ {n})$ solves the heat equation $\partial _ {v}u = \frac{1}{2}\Delta _ {\boldsymbol{\mu}}u$, which $u = v$ violates; so the joint bound is vacuous at $n = k$ while the $\beta$ bound still holds. For the OLS estimator, $\widehat{\beta} - \beta = (𝑿'𝑿)^{-1}𝑿'𝒆 = (\sigma^{-2}𝑿'𝑿)^{-1}S _ {\beta}$ is an exact linear function of $S _ {\beta}$ with $𝔼[\widehat{\beta} \mid 𝑿] = \beta$ and $\mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿] = \sigma^{2}(𝑿'𝑿)^{-1}$ (`Theorem 5.4`), so $\widehat{\beta}$ attains the conditional Cramér–Rao lower bound (whereas *unconditionally* for nondegenerate random $𝑿$ with $n \gt k + 1$ and $𝔼[(𝑿'𝑿)^{-1}] \lt \infty$, matrix strict convexity of $𝑨 \mapsto 𝑨^{-1}$ on symmetric positive definite matrices gives $\mathop{\mathrm{var}}\nolimits[\widehat{\beta}] = \sigma^{2}𝔼[(𝑿'𝑿)^{-1}] \ge \sigma^{2}(𝔼[𝑿'𝑿])^{-1}$, with a nonzero but possibly singular difference unless $𝑿'𝑿$ is almost surely constant, the unconditional Cramér–Rao bound).

**Note.** The bound is the inverse of the conditional information matrix (5.20). Section 5.14 Information Bound for Normal Regression. Source passage: Ch_05/Ch_05.md, lines 693-702; manuscript p. 153.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Lehmann, Erich L. and Joseph P. Romano (2005): *Testing Statistical Hypotheses*, Third Edition, Springer. · [DOI 10.1007/0-387-27605-X](https://doi.org/10.1007/0-387-27605-X)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch05/MarginalCramerRao.lean#L10-L99). Also: [`result_5_14_cram_r_rao_lower_beta`](../../../lean/Hansen_METRICS/Ch05/ExactInferenceAndCRLB.lean#L3686-L3795), [`result_5_14_cram_r_rao_lower_joint`](../../../lean/Hansen_METRICS/Ch05/ExactInferenceAndCRLB.lean#L3545-L3573), [`result_5_14_cram_r_rao_lower_sigma_sq`](../../../lean/Hansen_METRICS/Ch05/ExactInferenceAndCRLB.lean#L3575-L3684), [`result_5_14_cram_r_rao_lower`](../../../lean/Hansen_METRICS/Ch05/ExactInferenceAndCRLB.lean#L3457-L3543)

---

### Result (5.14 inefficiency of the unbiased variance estimator)

**Depends on:** Result (5.14 Cramér-Rao lower bound), Exercise 5.12, Theorem 5.4

**Regime.** Independent observations in the normal regression model, conditional on the design with invertible regressor cross-product. Inherited: Definition (5.5 normal regression model). Positive residual degrees of freedom and regressors in the model.

**Delivers.** The unbiased residual variance estimator exceeds its Cramér-Rao variance bound.

**Statement.**
Thus in contrast to the coefficient estimator, the variance estimator is not Cramér-Rao efficient.

**Proof.**
The unbiased variance estimator $s^{2}$ of $\sigma^{2}$ has variance $2 \sigma^{4} /(n-k)$ (see Exercise 5.12) which is larger than the Cramér-Rao lower bound $2 \sigma^{4} / n$.

**Note (addendum).** Mathematical completion (variance derivation and Lehmann–Scheffé UMVUE optimality of $s^{2}$): Strict inequality $\mathop{\mathrm{var}}\nolimits[s^{2} \mid 𝑿] \gt 2\sigma^{4}/n$ requires $n \gt k \ge 1$, $\sigma^{2} \gt 0$, mutually independent observations in `Definition (5.5 normal regression model)`, and $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$ (if $k = 0$—no estimated regression coefficients—then $n - k = n$ and $s^{2} = n^{-1}\sum _ {i=1}^{n}Y _ {i}^{2}$ attains $2\sigma^{4}/n$). First, to prove $\mathop{\mathrm{var}}\nolimits[s^{2} \mid 𝑿] = \mathop{\mathrm{var}}\nolimits[s^{2}] = \frac{2\sigma^{4}}{n - k}$ without relying on unverified `Exercise 5.1` or `Exercise 5.12`: by `Theorem 5.7`, $Q := (n - k)s^{2}/\sigma^{2} \sim \chi _ {n-k}^{2}$ (both conditionally on $𝑿$ and unconditionally), so $Q \stackrel{d}{=} \sum _ {j=1}^{n-k} Z _ {j}^{2}$ for i.i.d. $Z _ {j} \sim \mathrm{N}(0, 1)$. By `Theorem 5.1`, $𝔼[Z _ {j}^{2}] = 1$ and $𝔼[Z _ {j}^{4}] = 3$, so $\mathop{\mathrm{var}}\nolimits[Z _ {j}^{2}] = 3 - 1^{2} = 2$ and independence gives $𝔼[Q] = n - k$ and $\mathop{\mathrm{var}}\nolimits[Q] = 2(n - k)$; scaling $s^{2} = \frac{\sigma^{2}}{n - k}Q$ yields $𝔼[s^{2} \mid 𝑿] = \sigma^{2}$ and $\mathop{\mathrm{var}}\nolimits[s^{2} \mid 𝑿] = \mathop{\mathrm{var}}\nolimits[s^{2}] = \frac{\sigma^{4}}{(n - k)^{2}}\cdot 2(n - k) = \frac{2\sigma^{4}}{n - k} \gt \frac{2\sigma^{4}}{n}$ since $0 \lt n - k \lt n$ and $\sigma^{2} \gt 0$. Second, although $s^{2}$ does not attain the Cramér–Rao bound $2\sigma^{4}/n$ when $k \ge 1$ (attaining $2\sigma^{4}/n$ would require $\widetilde{\sigma}^{2} - \sigma^{2} = \frac{2\sigma^{4}}{n}S _ {\sigma^{2}} = n^{-1}\Vert 𝒀 - 𝑿\beta\Vert^{2} - \sigma^{2}$, which depends on the unknown $\beta$ and is not a statistic), **no unbiased estimator of $\sigma^{2}$ can have smaller variance than $s^{2}$**: conditional on $𝑿$ with $𝑿'𝑿 \gt 0$, writing $\Vert 𝒀 - 𝑿\beta\Vert^{2} = \Vert 𝒀\Vert^{2} - 2\beta'(𝑿'𝒀) + \beta'𝑿'𝑿\beta$ expresses $f(𝒚 \mid 𝑿; \beta, \sigma^{2}) = (2\pi\sigma^{2})^{-n/2}\exp\bigl(-\frac{\beta'𝑿'𝑿\beta}{2\sigma^{2}}\bigr)\exp\bigl(\eta _ {1}'(𝑿'𝒚) + \eta _ {2}\Vert 𝒚\Vert^{2}\bigr)$ as a $(k + 1)$-parameter canonical exponential family whose natural parameter $\eta = (\sigma^{-2}\beta',\thinspace -(2\sigma^{2})^{-1})'$ ranges over the open set $ℝ^{k} \times (-\infty, 0) \subset ℝ^{k+1}$. Hence $(𝑿'𝒀, \Vert 𝒀\Vert^{2})$—and via the smooth bijection $\widehat{\beta} = (𝑿'𝑿)^{-1}𝑿'𝒀$, $s^{2} = (n - k)^{-1}(\Vert 𝒀\Vert^{2} - \widehat{\beta}'𝑿'𝑿\widehat{\beta})$, the pair $(\widehat{\beta}, s^{2})$—is a **complete sufficient statistic** for $(\beta, \sigma^{2})$ given $𝑿$ (Lehmann and Romano (2005, Theorem 4.3.1)). By the Lehmann–Scheffé theorem (Lehmann and Scheffé (1950, Theorem 3.1)), $(\widehat{\beta}, s^{2})$ is the unique uniformly minimum-variance unbiased estimator (UMVUE) of $(\beta, \sigma^{2})$ conditional on $𝑿$ (and unconditionally across full-rank designs by taking expectations over $𝑿$).

**Note.** The preceding sentence compares the variance in Exercise 5.12 with the bound. The variance comparison invokes Exercise 5.12, marked UNVERIFIED (an exercise posed without a solution). Section 5.14 Information Bound for Normal Regression. Source passage: Ch_05/Ch_05.md, lines 705-705; proof lines 704-704; manuscript p. 153.

**Note (references).** (1) Lehmann, Erich L. and Henry Scheffé (1950): “Completeness, similar regions, and unbiased estimation: Part I,” *Sankhyā*, 10, 305-340. · [JSTOR 25048038](https://www.jstor.org/stable/25048038) (2) Lehmann, Erich L. and Joseph P. Romano (2005): *Testing Statistical Hypotheses*, Third Edition, Springer. · [DOI 10.1007/0-387-27605-X](https://doi.org/10.1007/0-387-27605-X)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch05/ExactInferenceAndCRLB.lean#L3797-L3847)

---

[Previous part](part_02.md) · End of [`ch05`](../ch05.md)
