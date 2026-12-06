[Probability and Statistics: records](../README.md) / [`ch14`](../ch14.md) / part 2 of 2

### Theorem 14.1

**Depends on:** Definition (14.8 test inversion), Definition 14.3, Definition 13.6

**Regime.** The test has exact size alpha at every parameter value in the parameter space. No moment condition.

**Delivers.** Exact nominal coverage of the inverted test.

**Statement.**
**Theorem 14.1** If $T(\theta)$ has exact size $\alpha$ for all $\theta \in \Theta$ then $C$ is a $1-\alpha$ confidence interval for $\theta$.

**Proof.**
To prove these results, let $\theta _ {0}$ be the true value of $\theta$.
For the first theorem, notice that

$$
    \begin{aligned}
    ℙ\left[\theta _ {0} \in C\right] & =ℙ\left[T\left(\theta _ {0}\right) \leq c\right] \cr
    & =1-ℙ\left[T\left(\theta _ {0}\right)\gt c\right] \cr
    & \geq 1-\alpha
    \end{aligned}
$$

where the final equality holds if $T\left(\theta _ {0}\right)$ has exact size $\alpha$. Thus $C$ is a confidence interval.

**Note (addendum).** Mathematical completion: Make explicit nuisance parameters, exact vs. conservative duality, and false-coverage power duality (Neyman (1937); Lehmann and Romano (2005, Theorem 3.5.1); `hansen_2022_econometrics :: Result (9.19 coverage of an inverted test)`): Let $ℱ$ be the statistical model with parameter functional $\theta : ℱ \to \Theta$ and null fibers $ℱ _ {\theta _ {0}} = \lbrace F \in ℱ : \theta(F) = \theta _ {0}\rbrace$, and assume $\omega \mapsto T(\theta _ {0}, \omega)$ is measurable for each $\theta _ {0} \in \Theta$ (allowing $c = c(\theta _ {0}){}$). From the exact samplewise identity $\lbrace\theta _ {0} \in C\rbrace = \lbrace T(\theta _ {0}) \le c(\theta _ {0})\rbrace = \lbrace T(\theta _ {0}) \gt c(\theta _ {0})\rbrace^{c}$, `Theorem 1.2` gives $ℙ _ {F}[\theta _ {0} \in C] = 1 - ℙ _ {F}[T(\theta _ {0}) \gt c(\theta _ {0})]$ for every $F \in ℱ$ and $\theta _ {0} \in \Theta$. Consequently: (i) when each null $ℍ _ {0}(\theta _ {0}) : \theta(F) = \theta _ {0}$ is simple ($ℱ _ {\theta _ {0}} = \lbrace F _ {\theta _ {0}}\rbrace$, `Definition 13.3`) with exact size $ℙ _ {F _ {\theta _ {0}}}[T(\theta _ {0}) \gt c(\theta _ {0})] = \alpha$ (`Definition 13.6`), exact equality $ℙ _ {F _ {\theta _ {0}}}[\theta _ {0} \in C] = 1 - \alpha$ holds across all $\theta _ {0} \in \Theta$ (`Definition 14.3` and uniform coverage $1 - \alpha$ in `Definition 14.7`); (ii) when nuisance parameters make $ℱ _ {\theta _ {0}}$ composite (`Definition 13.4`) and the test controls uniform size $\sup _ {F \in ℱ _ {\theta _ {0}}} ℙ _ {F}[T(\theta _ {0}) \gt c(\theta _ {0})] \le \alpha$ (`Definition 13.10`), the proof's third line $ℙ _ {F}[\theta(F) \in C] \ge 1 - \alpha$ holds uniformly over $F \in ℱ$ (with exact equality at every $F$ iff $T(\theta _ {0})$ is similar/pivotal at level $\alpha$ on each fiber $ℱ _ {\theta _ {0}}$); and (iii) for every false parameter value $\theta _ {1} \ne \theta(F)$, probability of false coverage equals Type II error, $ℙ _ {F}[\theta _ {1} \in C] = 1 - ℙ _ {F}[T(\theta _ {1}) \gt c(\theta _ {1})]$ (so inverting UMP / UMP unbiased tests yields uniformly most accurate / UMA unbiased confidence sets; Lehmann and Romano (2005, Theorem 3.5.1)). Finally, $C$ is a confidence set in $\Theta$, and is an interval $[L, U]$ (`Definition 14.1`) only when $\lbrace\theta \in \Theta : T(\theta) \le c(\theta)\rbrace$ is a bounded closed interval.

**Note.** The two theorems share a setup and a probability identity. The first argument ends at the sentence immediately before “For the second theorem”. Section 14.8 Confidence Intervals by Test Inversion. Source passage: Ch_14/Ch_14.md, lines 238-238; proof lines 242-253; manuscript p. 300.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Lehmann, Erich L. and Joseph P. Romano (2005): *Testing Statistical Hypotheses*, Third Edition, Springer. · [DOI 10.1007/0-387-27605-X](https://doi.org/10.1007/0-387-27605-X) (3) Neyman, Jerzy (1937): “Outline of a theory of statistical estimation based on the classical theory of probability,” *Philosophical Transactions of the Royal Society of London, Series A*, 236, 333-380. · [DOI 10.1098/rsta.1937.0005](https://doi.org/10.1098/rsta.1937.0005)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch14/TestInversionAndUniform.lean#L22-L50). Also: [`theorem_14_1_uniform`](../../../lean/Hansen_PSE/Ch14/TestInversionAndUniform.lean#L76-L124), [`theorem_14_1_uniform_exact`](../../../lean/Hansen_PSE/Ch14/TestInversionAndUniform.lean#L126-L141), [`theorem_14_1_nuisance`](../../../lean/Hansen_PSE/Ch14/TestInversionAndUniform.lean#L52-L74)

---

### Theorem 14.2

**Depends on:** Definition (14.8 test inversion), Definition 14.5, Definition 13.9

**Regime.** The test has asymptotic size alpha at every parameter value in the parameter space. No moment condition.

**Delivers.** Asymptotic nominal coverage of the inverted test.

**Statement.**
**Theorem 14.2** If $T(\theta)$ has asymptotic size $\alpha$ for all $\theta \in \Theta$ then $C$ is a $1-\alpha$ asymptotic confidence interval for $\theta$.

**Proof.**
To prove these results, let $\theta _ {0}$ be the true value of $\theta$.

$$
    \begin{aligned}
    ℙ\left[\theta _ {0} \in C\right] & =ℙ\left[T\left(\theta _ {0}\right) \leq c\right] \cr
    & =1-ℙ\left[T\left(\theta _ {0}\right)\gt c\right] \cr
    & \geq 1-\alpha
    \end{aligned}
$$

For the second theorem, apply limits to the second line above. This has the limit on the third line if $T\left(\theta _ {0}\right)$ has asymptotic size $\alpha$. Thus $C$ is an asymptotic confidence interval.

**Note (addendum).** Mathematical completion (valid proof of Theorem 14.2 via liminf/limsup duality): The printed argument says 'apply limits to the second line', implicitly assuming the ordinary limit $\lim _ {n \to \infty} ℙ[T _ {n}(\theta _ {0}) \gt c _ {n}]$ exists. No limit-existence assumption is needed (`hansen_2022_econometrics :: Result (9.19 coverage of an inverted test)`): fix any true distribution $F _ {0} \in ℱ$ with $\theta(F _ {0}) = \theta _ {0}$, where `Definition 13.9` defines pointwise asymptotic size via the limit superior $\limsup _ {n \to \infty} ℙ _ {F _ {0}}^{(n)}[T _ {n}(\theta _ {0}) \gt c _ {n}(\theta _ {0})] = \alpha$, while `Definition 14.4` defines pointwise asymptotic coverage via the limit inferior. Applying the exact real-analysis identity $\liminf _ {n \to \infty}(1 - a _ {n}) = 1 - \limsup _ {n \to \infty} a _ {n}$ to $a _ {n} := ℙ _ {F _ {0}}^{(n)}[T _ {n}(\theta _ {0}) \gt c _ {n}(\theta _ {0})] \in [0, 1]$ (since $\inf _ {k \ge n}(1 - a _ {k}) = 1 - \sup _ {k \ge n} a _ {k}$ for every $n \ge 1$) yields $\liminf _ {n \to \infty} ℙ _ {F _ {0}}^{(n)}[\theta _ {0} \in C _ {n}] = \liminf _ {n \to \infty}(1 - a _ {n}) = 1 - \limsup _ {n \to \infty} a _ {n} = 1 - \alpha$ (or $\ge 1 - \alpha$ when composite-null nuisance fibers $ℱ _ {\theta _ {0}}$ satisfy $\limsup _ {n \to \infty}\sup _ {F \in ℱ _ {\theta _ {0}}}ℙ _ {F}^{(n)}[T _ {n}(\theta _ {0}) \gt c _ {n}(\theta _ {0})] \le \alpha$ as in `Definition (13.17 uniform asymptotic size)`). Crucially, pointwise asymptotic size $\alpha$ for each $\theta _ {0} \in \Theta$ delivers only pointwise asymptotic coverage (`Definition 14.5`), not uniform asymptotic coverage (`Definition 14.9`): applying $\inf _ {F \in ℱ}(1 - b _ {n}(F)) = 1 - \sup _ {F \in ℱ} b _ {n}(F)$ at each $n$ before taking $\liminf _ {n \to \infty}$ gives the exact uniform duality $\liminf _ {n \to \infty} \inf _ {F \in ℱ} ℙ _ {F}^{(n)}[\theta(F) \in C _ {n}] = 1 - \limsup _ {n \to \infty} \sup _ {F \in ℱ} ℙ _ {F}^{(n)}[T _ {n}(\theta(F)) \gt c _ {n}(\theta(F))]$, so $C _ {n}$ has asymptotic uniform coverage $1 - \alpha$ (resp. $\ge 1 - \alpha$) over $ℱ$ if and only if the test family has uniform asymptotic size $\alpha$ (resp. $\le \alpha$) over $ℱ$.

**Note.** The book proves Theorems 14.1 and 14.2 together in the running text after the two statements. The proof shown here keeps the shared opening sentence and display, then the paragraph for the second theorem, which applies limits to the second line of that display. Section 14.8 Confidence Intervals by Test Inversion. Source passage: Ch_14/Ch_14.md, lines 240-240; proof lines 242-242, 245-251, 255-255; manuscript p. 300.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch14/TestInversionAndUniform.lean#L169-L202). Also: [`theorem_14_2_uniform`](../../../lean/Hansen_PSE/Ch14/TestInversionAndUniform.lean#L227-L292), [`theorem_14_2_ennreal`](../../../lean/Hansen_PSE/Ch14/TestInversionAndUniform.lean#L204-L225)

---

### Result (14.8 inversion of t-statistics)

**Depends on:** Definition (14.8 test inversion), Definition (14.3 normal-based interval), Definition (14.3 Student-based interval)

**Regime.** A t-ratio formed from the estimator and its standard error with a normal or Student critical value. No moment condition.

**Delivers.** The claimed correspondence between the simple two-sided intervals and test inversion.

**Statement.**
Thus the conventional “simple” confidence intervals correspond to inversion of t-statistics.

**Referenced equations:**

$$
    C=\left[\widehat{\theta}-Z _ {1-\alpha / 2} s(\widehat{\theta}), \quad \widehat{\theta}+Z _ {1-\alpha / 2} s(\widehat{\theta})\right] \qquad (14.2)
$$

$$
    C=\left[\widehat{\theta}-q _ {1-\alpha / 2} s(\widehat{\theta}), \quad \widehat{\theta}+q _ {1-\alpha / 2} s(\widehat{\theta})\right] \qquad (14.3)
$$

$$
    C=\lbrace\theta \in \Theta: T(\theta) \leq c\rbrace . \qquad (14.4)
$$

**Proof.**
We can now see that the intervals (14.2) and (14.3) are identical to (14.4) for the t-statistic

$$
    T(\theta)=\frac{\widehat{\theta}-\theta}{s(\widehat{\theta})}
$$

with critical value $c=Z _ {1-\alpha / 2}$ for (14.2) and $c=q _ {1-\alpha / 2}$ (14.3).

**Note (addendum).** The t-statistic is printed without an absolute value, $T(\theta)=(\widehat{\theta}-\theta)/s(\widehat{\theta})$. With this signed statistic the rule $T(\theta)\leq c$ in (14.4) gives only the one-sided set $\theta\geq\widehat{\theta}-c\thinspace s(\widehat{\theta})$. Read $T(\theta)=\vert\widehat{\theta}-\theta\vert/s(\widehat{\theta})$, for which (14.4) gives the two-sided intervals (14.2) and (14.3).

**Note (addendum).** Mathematical completion: Complementing the absolute-value correction $T(\theta) = \vert\widehat{\theta} - \theta\vert/s(\widehat{\theta})$ in the existing addendum (`hansen_2022_econometrics :: Definition (5.10 symmetric coefficient interval)`; `hansen_2022_econometrics :: Definition (7.13 conventional asymptotic confidence interval)`), exact samplewise set equality between the inverted test set $C = \lbrace\theta \in \Theta : \vert\widehat{\theta} - \theta\vert/s(\widehat{\theta}) \le c\rbrace$ in (14.4) and the closed intervals $[\widehat{\theta} - c\thinspace s(\widehat{\theta}), \thinspace \widehat{\theta} + c\thinspace s(\widehat{\theta})]$ in (14.2) and (14.3) additionally requires: (i) strict positivity $s(\widehat{\theta}) \gt 0$ (on $\lbrace s(\widehat{\theta}) = 0\rbrace$, $\vert\widehat{\theta} - \theta\vert/0$ is undefined whereas (14.2) and (14.3) equal $\lbrace\widehat{\theta}\rbrace$, which matches the cleared-denominator form $\lbrace\theta \in \Theta : \vert\widehat{\theta} - \theta\vert \le c\thinspace s(\widehat{\theta})\rbrace$); (ii) a finite real critical value $c$, which $\alpha \in (0, 1)$ (and $r \gt 0$ in (14.3)) delivers with $c \in (0, \infty)$, although no sign condition on $c$ is needed (for $c \lt 0$ both sets are empty, and for $c = 0$ both equal $\lbrace\widehat{\theta}\rbrace$); and (iii) $\Theta = ℝ$ (or $[\widehat{\theta} - c\thinspace s(\widehat{\theta}), \thinspace \widehat{\theta} + c\thinspace s(\widehat{\theta})] \subseteq \Theta$). Notice two consequences when these structural assumptions change: first, if $\Theta \subsetneq ℝ$ (such as $\Theta = [0, \infty)$ for a variance or $\Theta = [0, 1]$ for a probability, cf. `Exercise 14.5`), (14.4) produces the parameter-space intersection $\Theta \cap [\widehat{\theta} - c\thinspace s(\widehat{\theta}), \thinspace \widehat{\theta} + c\thinspace s(\widehat{\theta})]$ (though intersecting at a true boundary point $\theta _ {0} = 0$ leaves coverage unchanged while non-regular estimators at boundaries require boundary-adapted critical values); second, if the standard error $s(\theta)$ is evaluated *under the null* $\theta$ (for example, score/Lagrange-multiplier $t$-ratio $\vert\widehat{p} - p\vert/\sqrt{p(1 - p)/n} \le c$ in Bernoulli sampling—producing Wilson's (1927) quadratic-root interval contained strictly inside $[0, 1]$—or Fieller's linear-form $t$-ratio in `hansen_2022_econometrics :: Example (9.19 confidence set for a ratio)`), solving $T(\theta) \le c$ in $\theta$ yields an asymmetric or quadratic sublevel set rather than $\widehat{\theta} \pm c\thinspace s(\widehat{\theta})$.

**Note.** The preceding lines identify the statistic and each of the two critical values. Section 14.8 Confidence Intervals by Test Inversion. Source passage: Ch_14/Ch_14.md, lines 265-265; proof lines 257-263; manuscript p. 300.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Wilson, Edwin B. (1927): “Probable inference, the law of succession, and statistical inference,” *Journal of the American Statistical Association*, 22, 209-212. · [DOI 10.1080/01621459.1927.10502953](https://doi.org/10.1080/01621459.1927.10502953)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch14/TestInversionAndUniform.lean#L294-L301). Also: [`result_14_8_inversion_t_statistics_any_c`](../../../lean/Hansen_PSE/Ch14/TestInversionAndUniform.lean#L312-L326), [`result_14_8_inversion_t_statistics_on`](../../../lean/Hansen_PSE/Ch14/TestInversionAndUniform.lean#L303-L310)

---

### Result (14.8 likelihood-ratio confidence interval)

**Depends on:** Theorem 14.2, Definition (14.8 test inversion), Definition 14.5

**Regime.** Likelihood inference for a scalar function of a parameter vector under the standard conditions for a one-degree-of-freedom chi-square limit.

**Delivers.** An asymptotic confidence set obtained as a level set of the likelihood.

**Statement.**
The likelihood test-inversion interval estimator for $\theta$ is the set which are not rejected by this test, which is the set

$$
    C=\left\lbrace\theta \in \Theta: \mathop{\mathrm{LR}}\nolimits _ {n}(\theta) \leq q _ {1-\alpha}\right\rbrace .
$$

This is a level set of the likelihood surface. The set $C$ is an asymptotic confidence interval under standard conditions.

**Proof.**
The other major test statistic we have studied is the likelihood ratio statistic. The likelihood ratio can also be “inverted” to obtain a test statistic. Recall the general case. Suppose the full parameter vector is $\beta$ and we want a confidence interval for function $\theta=h(\beta)$. The LR statistic for a test of $ℍ _ {0}: \theta=\theta _ {0}$ against $ℍ _ {1}: \theta \neq \theta _ {0}$ is $\mathop{\mathrm{LR}}\nolimits _ {n}\left(\theta _ {0}\right)$ where

$$
    \mathop{\mathrm{LR}}\nolimits _ {n}(\theta)=2\left(\max _ {\beta} \ell _ {n}(\beta)-\max _ {h(\beta)=\theta} \ell _ {n}(\widetilde{\beta})\right) .
$$

This is twice the difference between the log-likelihood function maximized without restriction and the log-likelihood function maximized subject to the restriction that $h(\beta)=\theta$. The hypothesis $ℍ _ {0}: \theta=\theta _ {0}$ is rejected at the asymptotic significance level $\alpha$ if $\mathop{\mathrm{LR}}\nolimits _ {n}(\theta)\gt q _ {1-\alpha}$ where the latter is the $1-\alpha$ quantile of the $\chi _ {1}^{2}$ distribution.
It may be helpful to know that since $\chi _ {1}^{2}=Z^{2}, q _ {1-\alpha}=Z _ {1-\alpha / 2}^{2}$. Thus, for example, $q _ {0.95}=1.96^{2}=3.84$.

**Note (printed slip).** The text says the likelihood ratio can be “inverted” to obtain a test statistic. Read “to obtain a confidence interval”: the likelihood ratio statistic is the test statistic that is inverted.

**Note (printed slip).** The display for $\mathop{\mathrm{LR}}\nolimits _ {n}(\theta)$ prints the restricted maximum as $\max _ {h(\beta)=\theta}\ell _ {n}(\widetilde{\beta})$. Read $\max _ {h(\beta)=\theta}\ell _ {n}(\beta)$: the maximum is over $\beta$ subject to $h(\beta)=\theta$.

**Note (printed slip).** The rejection rule for $ℍ _ {0}:\theta=\theta _ {0}$ is printed as $\mathop{\mathrm{LR}}\nolimits _ {n}(\theta)\gt q _ {1-\alpha}$. Read $\mathop{\mathrm{LR}}\nolimits _ {n}(\theta _ {0})\gt q _ {1-\alpha}$: the statistic is evaluated at the hypothesized value.

**Note (addendum).** Mathematical completion (omitted proof of Result (14.8 likelihood-ratio confidence interval)): Following Wilks (1938), van der Vaart (1998, Theorem 16.7), and Newey and McFadden (1994, Theorem 9.2) (cf. `Definition (13.16 likelihood ratio test for a composite null)`, `Theorem 13.8`, `hansen_2022_econometrics :: Theorem 9.4`), let i.i.d. observations $X _ {1}, \dots, X _ {n}$ have density $f(x \mid \beta)$ under a common dominating measure with parameter-independent support for $\beta \in B \subseteq ℝ^{k}$, let $\theta = h(\beta) \in \Theta := h(B)$ and $\alpha \in (0, 1)$, and assume at the true parameter $\beta _ {0} \in B$ with $\theta _ {0} := h(\beta _ {0})$: (i) $\beta _ {0} \in \mathop{\mathrm{int}}\nolimits(B)$ and $h : U \to ℝ$ is $C^{2}$ on an open neighborhood $U \subseteq B$ of $\beta _ {0}$ with nonzero gradient $𝑯 _ {0} := \nabla h(\beta _ {0}) \ne 𝟎$ (hence $\theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta)$ by the Implicit Function Theorem); (ii) $\beta \mapsto \log f(x \mid \beta)$ is $C^{2}$ on $U$ with integrable score and Hessian envelope $𝔼 _ {\beta _ {0}}[\sup _ {\beta \in U}\Vert\nabla^{2}\log f(X \mid \beta)\Vert] \lt \infty$, zero mean score $𝔼 _ {\beta _ {0}}[\nabla\log f(X \mid \beta _ {0})] = 𝟎$ (`Theorem 10.4`), and positive definite Fisher information $ℐ _ {0} := \mathop{\mathrm{var}}\nolimits _ {\beta _ {0}}[\nabla\log f(X \mid \beta _ {0})] = -𝔼 _ {\beta _ {0}}[\nabla^{2}\log f(X \mid \beta _ {0})] \gt 0$ (`Theorem 10.5`), so the uniform WLLN (`Theorem 18.2`), applied on a compact closed ball $\bar{N} \subset U$ centred at $\beta _ {0}$, gives $\sup _ {\beta \in \bar{N}}\Vert-n^{-1}\nabla^{2}\ell _ {n}(\beta) - ℐ(\beta)\Vert \xrightarrow{p} 0$; and (iii) the unrestricted MLE $\widehat{\beta} _ {n} \in \mathop{\mathrm{argmax}}\nolimits _ {\beta \in B}\ell _ {n}(\beta)$ and constrained MLE $\widetilde{\beta} _ {n} = \widetilde{\beta} _ {n}(\theta _ {0}) \in \mathop{\mathrm{argmax}}\nolimits _ {\beta \in B : h(\beta)=\theta _ {0}}\ell _ {n}(\beta)$ exist w.p.a. ${1}$ and satisfy $\widehat{\beta} _ {n} \xrightarrow{p} \beta _ {0}$ and $\widetilde{\beta} _ {n} \xrightarrow{p} \beta _ {0}$ (`Theorem 10.8`). *Step 1 (Unconstrained and KKT first-order expansions)*: Set $\bar{s} _ {n}(\beta) := n^{-1}\nabla\ell _ {n}(\beta)$, where $\sqrt{n}\bar{s} _ {n}(\beta _ {0}) \xrightarrow{d} 𝑺 \sim \mathrm{N}(𝟎, ℐ _ {0})$ by `Theorem 8.5`. On the event $\lbrace\widehat{\beta} _ {n}, \widetilde{\beta} _ {n} \in U\rbrace \cap \lbrace\nabla h(\widetilde{\beta} _ {n}) \ne 𝟎\rbrace$ (whose probability ${\to 1}$), $\bar{s} _ {n}(\widehat{\beta} _ {n}) = 𝟎$ and the Lagrange multiplier rule gives $\bar{s} _ {n}(\widetilde{\beta} _ {n}) - \nabla h(\widetilde{\beta} _ {n})\widetilde{\lambda} _ {n} = 𝟎$ with $h(\widetilde{\beta} _ {n}) = \theta _ {0} = h(\beta _ {0})$ for a scalar multiplier $\widetilde{\lambda} _ {n} \in ℝ$. Integral-remainder Taylor expansion (`Theorem A.20`) around $\beta _ {0}$ gives $\widehat{ℋ} _ {n}\sqrt{n}(\widehat{\beta} _ {n} - \beta _ {0}) = \sqrt{n}\bar{s} _ {n}(\beta _ {0})$, where $\widehat{ℋ} _ {n} := -\int _ {0}^{1} n^{-1}\nabla^{2}\ell _ {n}(\beta _ {0} + t(\widehat{\beta} _ {n} - \beta _ {0}))\thinspace dt \xrightarrow{p} ℐ _ {0}$, so $\sqrt{n}(\widehat{\beta} _ {n} - \beta _ {0}) = ℐ _ {0}^{-1}\sqrt{n}\bar{s} _ {n}(\beta _ {0}) + o _ {p}(1) \xrightarrow{d} ℐ _ {0}^{-1}𝑺 \sim \mathrm{N}(𝟎, ℐ _ {0}^{-1})$ (`Theorem 10.9`); similarly, $\widetilde{ℋ} _ {n}\sqrt{n}(\widetilde{\beta} _ {n} - \beta _ {0}) + \nabla h(\widetilde{\beta} _ {n})\sqrt{n}\widetilde{\lambda} _ {n} = \sqrt{n}\bar{s} _ {n}(\beta _ {0})$ and $0 = \sqrt{n}(h(\widetilde{\beta} _ {n}) - h(\beta _ {0})) = \widetilde{𝑯} _ {n}'\sqrt{n}(\widetilde{\beta} _ {n} - \beta _ {0})$ with $\widetilde{ℋ} _ {n} \xrightarrow{p} ℐ _ {0}$ and $\widetilde{𝑯} _ {n} := \int _ {0}^{1}\nabla h(\beta _ {0} + t(\widetilde{\beta} _ {n} - \beta _ {0}))\thinspace dt \xrightarrow{p} 𝑯 _ {0}$. *Step 2 (Schur-complement elimination and quadratic LR limit)*: Because $ℐ _ {0} \gt 0$ and $𝑯 _ {0} \ne 𝟎$ imply $v _ {0} := 𝑯 _ {0}'ℐ _ {0}^{-1}𝑯 _ {0} \gt 0$, inverting $\widetilde{ℋ} _ {n}$ w.p.a. ${1}$ and pre-multiplying by $\widetilde{𝑯} _ {n}'$ yields $\sqrt{n}\widetilde{\lambda} _ {n} = (\widetilde{𝑯} _ {n}'\widetilde{ℋ} _ {n}^{-1}\nabla h(\widetilde{\beta} _ {n}))^{-1}\widetilde{𝑯} _ {n}'\widetilde{ℋ} _ {n}^{-1}\sqrt{n}\bar{s} _ {n}(\beta _ {0}) = v _ {0}^{-1}𝑯 _ {0}'ℐ _ {0}^{-1}\sqrt{n}\bar{s} _ {n}(\beta _ {0}) + o _ {p}(1)$ and hence $\sqrt{n}(\widehat{\beta} _ {n} - \widetilde{\beta} _ {n}) = ℐ _ {0}^{-1}𝑯 _ {0}v _ {0}^{-1}𝑯 _ {0}'\sqrt{n}(\widehat{\beta} _ {n} - \beta _ {0}) + o _ {p}(1) = ℐ _ {0}^{-1}𝑯 _ {0}v _ {0}^{-1}\sqrt{n}(h(\widehat{\beta} _ {n}) - \theta _ {0}) + o _ {p}(1)$ (`Theorem 8.8`). Expanding $\ell _ {n}(\widetilde{\beta} _ {n})$ to second order around $\widehat{\beta} _ {n}$ (`Theorem A.16`) using $\nabla\ell _ {n}(\widehat{\beta} _ {n}) = 𝟎$ gives $\mathop{\mathrm{LR}}\nolimits _ {n}(\theta _ {0}) = 2[\ell _ {n}(\widehat{\beta} _ {n}) - \ell _ {n}(\widetilde{\beta} _ {n})] = \sqrt{n}(\widehat{\beta} _ {n} - \widetilde{\beta} _ {n})'\bar{ℋ} _ {n}\sqrt{n}(\widehat{\beta} _ {n} - \widetilde{\beta} _ {n})$ with $\bar{ℋ} _ {n} \xrightarrow{p} ℐ _ {0}$, so Slutsky's theorem and the continuous mapping theorem (`Theorem 8.6`, `Theorem 8.7`) yield $\mathop{\mathrm{LR}}\nolimits _ {n}(\theta _ {0}) = [\sqrt{n}(h(\widehat{\beta} _ {n}) - \theta _ {0})]^{2}/v _ {0} + o _ {p}(1) \xrightarrow{d} Z^{2} \sim \chi^{2} _ {1}$ ($Z \sim \mathrm{N}(0, 1)$, `Theorem 5.19`). Continuity of the $\chi^{2} _ {1}$ CDF at $q _ {1-\alpha} = Z _ {1-\alpha/2}^{2} \gt 0$ gives $ℙ _ {\beta _ {0}}[\mathop{\mathrm{LR}}\nolimits _ {n}(\theta _ {0}) \gt q _ {1-\alpha}] \to \alpha$, so `Theorem 14.2` proves $\lim _ {n\to\infty}ℙ _ {\beta _ {0}}[\theta _ {0} \in C] = 1 - \alpha$. *Step 3 (Invariance, geometry, and failure modes)*: Unlike the Delta-method Wald interval (14.2) (`hansen_2022_econometrics :: Example (9.17 powers of the mean)`), $C = \lbrace\theta \in \Theta : \mathop{\mathrm{LR}}\nolimits _ {n}(\theta) \le q _ {1-\alpha}\rbrace$ is exactly equivariant under any bijection $g : \Theta \to \Gamma$ ($C _ {g(\theta)} = g(C){}$) and is an interval whenever $\Theta$ is an interval and the profile log-likelihood $\ell _ {n}^{\mathrm{p}}(\theta) := \sup _ {h(\beta)=\theta}\ell _ {n}(\beta)$ is quasiconcave, and a non-empty closed interval $[L, U]$ when in addition $\ell _ {n}^{\mathrm{p}}$, extended by $-\infty$ outside $\Theta$, is upper semicontinuous on $ℝ$ and coercive (upper semicontinuity on $\Theta$ alone does not suffice: for $X _ {i} \sim \mathrm{N}(\theta, 1)$ with $\Theta = (0, \infty)$, on the event $\bar{X} _ {n} \lt 0$ one gets $C = (0, \bar{X} _ {n} + (\bar{X} _ {n}^{2} + q _ {1-\alpha}/n)^{1/2}]$). Standard Wilks $\chi^{2} _ {1}$ calibration fails when: (a) $\beta _ {0} \in \partial B$ lies on the boundary (yielding a $\frac{1}{2}\delta _ {0} + \frac{1}{2}\chi^{2} _ {1}$ Chernoff mixture for $\Theta = [0, \infty)$; van der Vaart (1998, Theorem 16.7) with limiting cones $H = [0, \infty)$ and $H _ {0} = \lbrace0\rbrace$); (b) $\nabla h(\beta _ {0}) = 𝟎$; or (c) the likelihood is misspecified so $ℐ _ {0} = \mathop{\mathrm{var}}\nolimits[\nabla\log f(X \mid \beta _ {0})] \ne ℋ _ {0} := -𝔼[\nabla^{2}\log f(X \mid \beta _ {0})]$ (`Theorem 10.16`), where $\mathop{\mathrm{LR}}\nolimits _ {n}(\theta _ {0}) \xrightarrow{d} \frac{𝑯 _ {0}'ℋ _ {0}^{-1}ℐ _ {0}ℋ _ {0}^{-1}𝑯 _ {0}}{𝑯 _ {0}'ℋ _ {0}^{-1}𝑯 _ {0}}\chi^{2} _ {1}$ (Newey and McFadden (1994, Section 9.4)).

**Note.** On folio 300 the author gives the unrestricted and restricted likelihood comparison and its rejection rule. The nonrejection set follows at the top of folio 301. The general LR construction is recalled from Section 13.16. Section 14.8 Confidence Intervals by Test Inversion. Source passage: Ch_14/Ch_14.md, lines 276-282; proof lines 267-274; manuscript p. 301.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256) (4) Wilks, S. S. (1938): “The large-sample distribution of the likelihood ratio for testing composite hypotheses,” *The Annals of Mathematical Statistics*, 9, 60-62. · [DOI 10.1214/aoms/1177732360](https://doi.org/10.1214/aoms/1177732360)

**Note (machine verification):** [Partial Lean 4 proof](../../../lean/Hansen_PSE/Ch14/LikelihoodRatioConfidence.lean#L124-L325). Proved: the coverage of the interval, given differentiability in quadratic mean, asymptotic linearity of the unrestricted and the restricted estimator, and a bound on the likelihood between two parameter values. Not proved: that the book's conditions give these inputs. Also: [`result_14_8_likelihood_ratio_confidence_affine`](../../../lean/Hansen_PSE/Ch14/LikelihoodRatioChart.lean#L140-L214), [`result_14_8_likelihood_ratio_confidence_contDiffAt`](../../../lean/Hansen_PSE/Ch14/LikelihoodRatioConfidence.lean#L327-L373)

---

### Definition 14.6

**Depends on:** Definition 14.2

**Statement.**
**Definition 14.6** The **uniform coverage probability** of an interval estimator $C$ is $\inf\limits _ {F \in ℱ} ℙ[\theta \in C]$.

**Note (addendum).** Mathematical completion: Well-posedness requires a nonempty class of distributions $ℱ \ne \varnothing$ (over $\varnothing$, the infimum in the complete lattice $[0, 1]$ would vacuously equal ${1}$) and a deterministic parameter functional $\theta : ℱ \to ℝ$ well-defined on every $F \in ℱ$ (for example, $\theta(F) = 𝔼 _ {F}[X]$ when $𝔼 _ {F}\vert X\vert \lt \infty$ for all $F \in ℱ$), together with measurability of $\lbrace\theta(F) \in C\rbrace$ under $ℙ _ {F}$ for every $F \in ℱ$. Both the probability measure and the target value inside the infimum vary with $F$, so the uniform coverage probability is $\inf _ {F \in ℱ} ℙ _ {F}[\theta(F) \in C] \in [0, 1]$ (`hansen_2022_econometrics :: Definition (7.13 confidence interval)`, reducing to $\inf _ {\vartheta \in \Theta} ℙ _ {\vartheta}[\vartheta \in C]$ in a nuisance-free parametric family $ℱ = \lbrace P _ {\vartheta} : \vartheta \in \Theta\rbrace$).

**Note.** The class $ℱ$ is introduced in the sentence before the definition (“Let $ℱ$ be a class of distributions”). The infimum is taken over that class. Section 14.10 Uniform Confidence Intervals. Source passage: Ch_14/Ch_14.md, lines 311-311; manuscript p. 302.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Definition 14.7

**Depends on:** Definition 14.6

**Statement.**
**Definition 14.7** A $1-\alpha$ **uniform confidence interval** for $\theta$ is an interval estimator $C$ with uniform coverage probability $1-\alpha$.

**Note (addendum).** Mathematical completion: Implicitly assumes $\alpha \in (0, 1)$ and $ℱ \ne \varnothing$. As in `Definition 14.3`, exact equality $\inf _ {F \in ℱ} ℙ _ {F}[\theta(F) \in C] = 1 - \alpha$ is attained when coverage is calibrated via a continuous distribution-free pivot over $ℱ$ (as in `Result (14.10 uniform Student interval under normal sampling)`) or when worst-case coverage hits $1 - \alpha$ without slack, whereas standard mathematical statistics (Lehmann and Romano (2005, Section 3.5); van der Vaart (1998, Section 15.1)) more generally defines a $\text{level-}(1 - \alpha)$ uniform confidence set conservatively by $\inf _ {F \in ℱ} ℙ _ {F}[\theta(F) \in C] \ge 1 - \alpha$.

**Note.** Section 14.10 Uniform Confidence Intervals. Source passage: Ch_14/Ch_14.md, lines 313-313; manuscript p. 302.

**Note (references).** (1) Lehmann, Erich L. and Joseph P. Romano (2005): *Testing Statistical Hypotheses*, Third Edition, Springer. · [DOI 10.1007/0-387-27605-X](https://doi.org/10.1007/0-387-27605-X) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Definition 14.8

**Depends on:** Definition 14.6

**Statement.**
**Definition 14.8** The **asymptotic uniform coverage probability** of interval estimator $C$ is $\liminf\limits _ {n \rightarrow \infty} \inf\limits _ {F \in ℱ} ℙ[\theta \in C]$.

**Note (addendum).** Mathematical completion: Make explicit quantifier order, drifting-DGP characterization, and Bahadur–Savage impossibility (`Result (13.17 failure of uniform size control)`; `hansen_2022_econometrics :: Definition (7.13 asymptotic coverage probability)`): (1) *Quantifier order and sequential characterization*: For a sequence $\lbrace C _ {n}\rbrace _ {n \ge 1}$ and nonempty $ℱ$, since $\inf _ {F' \in ℱ} a _ {n}(F') \le a _ {n}(F)$ for every $F \in ℱ$ and $n \ge 1$, taking $\liminf _ {n \to \infty}$ and then $\inf _ {F \in ℱ}$ gives $\liminf _ {n \to \infty} \inf _ {F \in ℱ} ℙ _ {F}^{(n)}[\theta(F) \in C _ {n}] \le \inf _ {F \in ℱ} \liminf _ {n \to \infty} ℙ _ {F}^{(n)}[\theta(F) \in C _ {n}]$. Moreover, by elementary real analysis (Andrews, Cheng, and Guggenberger (2020, Lemma 2.1)), $\liminf _ {n \to \infty} \inf _ {F \in ℱ} ℙ _ {F}^{(n)}[\theta(F) \in C _ {n}] = \inf\lbrace\liminf _ {n \to \infty} ℙ _ {F _ {n}}^{(n)}[\theta(F _ {n}) \in C _ {n}] : \lbrace F _ {n}\rbrace _ {n \ge 1} \subseteq ℱ\rbrace$, so uniform asymptotic coverage equals worst-case asymptotic coverage along *drifting* triangular-array sequences $F _ {n} \in ℱ$. (2) *Maximal gap (*$0 \lt 1 - \alpha$*) and Bahadur–Savage impossibility*: Following Bahadur and Savage (1956, Corollary 2), over the class $ℱ$ of all distributions on $ℝ$ with $0 \lt \mathop{\mathrm{var}}\nolimits _ {F}[X] \lt \infty$ (indeed, even all compactly supported distributions with all moments finite) and $\theta(F) = 𝔼 _ {F}[X]$, *no* finite-sample or $\text{fixed-}n$ bounded-length interval can achieve positive uniform coverage: for the normal-based sample-mean interval (14.2) with $\alpha \in (0, 1)$, `Result (14.5 asymptotic interval for a sample mean)` gives $\inf _ {F \in ℱ} \lim _ {n \to \infty} ℙ _ {F}^{(n)}[\theta(F) \in C _ {n}] = 1 - \alpha$, yet along the drifting two-point laws $F _ {\varepsilon} := (1 - \varepsilon)\delta _ {0} + \varepsilon\delta _ {1/\varepsilon} \in ℱ$ ($\varepsilon \in (0, 1)$, $\theta(F _ {\varepsilon}) = 1$, $\mathop{\mathrm{var}}\nolimits _ {F _ {\varepsilon}}[X] = \varepsilon^{-1} - 1 \in (0, \infty){}$), at every fixed $n \ge 2$ the all-zero sample event $E _ {n} := \lbrace X _ {1} = \dots = X _ {n} = 0\rbrace$ has probability $(1 - \varepsilon)^{n}$ and yields $\bar{X} _ {n} = 0$, $s = 0$, and $C _ {n} = [0, 0] \not\ni 1$; hence $\inf _ {F \in ℱ} ℙ _ {F}^{(n)}[\theta(F) \in C _ {n}] \le \inf _ {\varepsilon \in (0, 1)}[1 - (1 - \varepsilon)^{n}] = 0$ for every $n \ge 2$ (realized sequentially by $\varepsilon _ {n} = n^{-2}$), forcing asymptotic uniform coverage ${0}$.

**Note.** The class $ℱ$ of distributions is introduced just before Definition 14.6. At each sample size the infimum is taken over that class. Section 14.10 Uniform Confidence Intervals. Source passage: Ch_14/Ch_14.md, lines 315-315; manuscript p. 302.

**Note (references).** (1) Andrews, Donald W. K., Xu Cheng, and Patrik Guggenberger (2020): “Generic results for establishing the asymptotic size of confidence sets and tests,” *Journal of Econometrics*, 218, 496-531. · [DOI 10.1016/j.jeconom.2020.04.027](https://doi.org/10.1016/j.jeconom.2020.04.027) (2) Bahadur, Raghu R. and Leonard J. Savage (1956): “The nonexistence of certain statistical procedures in nonparametric problems,” *The Annals of Mathematical Statistics*, 27, 1115-1122. · [DOI 10.1214/aoms/1177728077](https://doi.org/10.1214/aoms/1177728077) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Definition 14.9

**Depends on:** Definition 14.8

**Statement.**
**Definition 14.9** An $1-\alpha$ **asymptotic uniform confidence interval** for $\theta$ is an interval estimator $C$ with asymptotic uniform coverage probability $1-\alpha$.

**Note (addendum).** Mathematical completion (omitted proof of uniform asymptotic validity of the sample-mean $t$-interval under Lyapunov moment bounds): Implicitly assumes $\alpha \in (0, 1)$ and $ℱ \ne \varnothing$ (with $\ge 1 - \alpha$ in the conservative convention). To prove the unproved claim in the final paragraph of Section 14.10—that strengthening moment conditions upgrades asymptotic intervals to asymptotic uniform intervals (`Result (13.17 uniform size control for the t-ratio)`; Romano and Shaikh (2012, Theorem 2.1))—let $\theta(F) = \mu _ {F} := 𝔼 _ {F}[X]$, let $C _ {n}$ be the normal-based (or $t _ {n-1}$-based) sample-mean interval (14.2)–(14.3) ($n \ge 2$), and fix any $r \gt 2$, ${0 \lt \delta \lt \infty}$, and $B \ge \delta^{r/2}$ defining the nonempty Lyapunov-bounded class $ℱ _ {r, B, \delta} := \lbrace F : 𝔼 _ {F}\vert X - \mu _ {F}\vert^{r} \le B, \thinspace \sigma _ {F}^{2} := \mathop{\mathrm{var}}\nolimits _ {F}[X] \ge \delta\rbrace$ (note that if $B \lt \delta^{r/2}$, Lyapunov's inequality `Theorem 2.11` gives $\sigma _ {F}^{r} \le 𝔼 _ {F}\vert X - \mu _ {F}\vert^{r} \le B \lt \delta^{r/2}$, making $ℱ _ {r, B, \delta}$ empty!). Take *any* sequence $\lbrace F _ {n}\rbrace _ {n \ge 2} \subseteq ℱ _ {r, B, \delta}$ and form the standardized row-wise i.i.d. triangular array $Y _ {n, i} := (X _ {n, i} - \mu _ {F _ {n}})/\sigma _ {F _ {n}}$ ($1 \le i \le n$) under $F _ {n}^{\otimes n}$, which satisfies $𝔼 _ {F _ {n}}[Y _ {n, i}] = 0$, $\mathop{\mathrm{var}}\nolimits _ {F _ {n}}[Y _ {n, i}] = 1$, and $𝔼 _ {F _ {n}}\vert Y _ {n, i}\vert^{r} \le B/\delta^{r/2} \lt \infty$. (1) *Triangular-array CLT*: Because $\sum _ {i=1}^{n}𝔼 _ {F _ {n}}\vert n^{-1/2}Y _ {n, i}\vert^{r} = n^{1 - r/2}𝔼 _ {F _ {n}}\vert Y _ {n, 1}\vert^{r} \le (B/\delta^{r/2})n^{1 - r/2} \to 0$ since $r \gt 2$, Lyapunov's triangular-array CLT (`Theorem 9.2`; quantitatively via the Berry–Esseen bound of Chen, Goldstein, and Shao (2011, Theorem 3.6) when $r \ge 3$) yields $Z _ {n} := n^{-1/2}\sum _ {i=1}^{n}Y _ {n, i} = \sqrt{n}(\bar{X} _ {n} - \mu _ {F _ {n}})/\sigma _ {F _ {n}} \xrightarrow{d} \mathrm{N}(0, 1)$. (2) *Uniform-integrability WLLN for* $s _ {n}^{2}/\sigma _ {F _ {n}}^{2}$: Since $\sup _ {n}𝔼 _ {F _ {n}}[\vert Y _ {n, 1}^{2}\vert^{r/2}] \le B/\delta^{r/2} \lt \infty$ with $r/2 \gt 1$, the array $\lbrace Y _ {n, i}^{2}\rbrace$ is uniformly integrable (`Theorem 9.6`), so the triangular-array WLLN (`Result (9.5 weak law under uniform integrability)`) gives $n^{-1}\sum _ {i=1}^{n}Y _ {n, i}^{2} \xrightarrow{p} 1$ while $\bar{Y} _ {n} = n^{-1/2}Z _ {n} \xrightarrow{p} 0$, whence $s _ {n}^{2}/\sigma _ {F _ {n}}^{2} = \frac{n}{n-1}(n^{-1}\sum _ {i=1}^{n}Y _ {n, i}^{2} - \bar{Y} _ {n}^{2}) \xrightarrow{p} 1$, $s _ {n}/\sigma _ {F _ {n}} \xrightarrow{p} 1$, and $ℙ _ {F _ {n}}^{(n)}[s _ {n} \gt 0] \to 1$ (`Theorem 7.7`). (3) *Slutsky + Pólya conclusion*: Part 3 of `Theorem 8.7` gives $T _ {n} = Z _ {n}/(s _ {n}/\sigma _ {F _ {n}}) \xrightarrow{d} \mathrm{N}(0, 1)$, and Pólya's theorem (van der Vaart (1998, Lemma 2.11)) gives $ℙ _ {F _ {n}}^{(n)}[\mu _ {F _ {n}} \in C _ {n}] = ℙ _ {F _ {n}}^{(n)}[\vert T _ {n}\vert \le c _ {n}] + o(1) \to 1 - \alpha$ ($c _ {n} = Z _ {1-\alpha/2}$ or $q _ {1-\alpha/2}(n - 1){}$). Since $\lbrace F _ {n}\rbrace \subseteq ℱ _ {r, B, \delta}$ was arbitrary, selecting an infimum-attaining sequence $F _ {n}$ with $ℙ _ {F _ {n}}^{(n)}[\mu _ {F _ {n}} \in C _ {n}] \le \inf _ {F \in ℱ _ {r, B, \delta}}ℙ _ {F}^{(n)}[\mu _ {F} \in C _ {n}] + n^{-1}$ proves $\lim _ {n \to \infty} \inf _ {F \in ℱ _ {r, B, \delta}} ℙ _ {F}^{(n)}[\mu _ {F} \in C _ {n}] = 1 - \alpha$.

**Note.** The final paragraph of Section 14.10 links asymptotically uniform intervals to moment conditions strong enough for a uniform central limit theorem. Section 14.10 Uniform Confidence Intervals. Source passage: Ch_14/Ch_14.md, lines 317-317; manuscript p. 302.

**Note (references).** (1) Chen, L.H.Y., Goldstein, L. and Shao, Q.-M. (2011). "Normal Approximation by Stein's Method." Probability and Its Applications. Springer-Verlag Berlin Heidelberg. · [DOI 10.1007/978-3-642-15007-4](https://doi.org/10.1007/978-3-642-15007-4) · ISBN 978-3-642-15006-7 (2) Romano, Joseph P. and Azeem M. Shaikh (2012): “On the uniform asymptotic validity of subsampling and the bootstrap,” *The Annals of Statistics*, 40, 2798-2822. · [DOI 10.1214/12-aos1051](https://doi.org/10.1214/12-aos1051) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Result (14.10 uniform Student interval under normal sampling)

**Depends on:** Definition 14.7, Result (14.4 exact interval for a normal mean)

**Regime.** Normal sampling over the class of normal distributions. The Student interval is the sample-mean interval with n minus one degrees of freedom.

**Delivers.** Uniform nominal coverage of the Student interval over the normal sampling model.

**Statement.**
Thus (14.3) is a uniform confidence interval.

**Referenced equations:**

$$
    C=\left[\widehat{\theta}-q _ {1-\alpha / 2} s(\widehat{\theta}), \quad \widehat{\theta}+q _ {1-\alpha / 2} s(\widehat{\theta})\right] \qquad (14.3)
$$

**Proof.**
In the case of the normal sampling model the coverage probability of the student interval (14.3) is exact for all distributions.

**Note (addendum).** Mathematical completion: Requires sample size $n \ge 2$, degrees of freedom $r = n - 1$ in (14.3), $\alpha \in (0, 1)$, and the non-degenerate i.i.d. normal model class $ℱ = \lbrace\mathrm{N}(\mu, \sigma^{2}) : \mu \in ℝ, \thinspace \sigma^{2} \gt 0\rbrace$ (`hansen_2022_econometrics :: Theorem 5.9`). Because $T = \sqrt{n}(\bar{X} _ {n} - \mu)/s = [\sqrt{n}(\bar{X} _ {n} - \mu)/\sigma]/[s/\sigma]$ is invariant to affine location-scale transformations $X _ {i} = \mu + \sigma Z _ {i}$ ($Z _ {i} \stackrel{\text{i.i.d.}}{\sim} \mathrm{N}(0, 1)$, ${\sigma \gt 0}$), $T \sim t _ {n-1}$ (`Theorem 6.13`) is an exact distribution-free pivot across $(\mu, \sigma^{2}) \in ℝ \times (0, \infty)$, so `Result (14.4 exact interval for a normal mean)` gives $ℙ _ {F}^{(n)}[\mu \in C] = 1 - \alpha$ identically for every $F \in ℱ$ and hence $\inf _ {F \in ℱ} ℙ _ {F}^{(n)}[\mu \in C] = 1 - \alpha$ at every finite $n \ge 2$ (`Definition 14.7`, and therefore also `Definition 14.9`). (If degenerate point-mass laws $\sigma^{2} = 0$ are adjoined to $ℱ$, the proof's claim of exact coverage $1 - \alpha$ at *every* distribution fails at $\sigma^{2} = 0$ because $C = [\mu, \mu]$ covers $\mu$ with probability $1 \gt 1 - \alpha$, although the uniform coverage infimum $\min(1 - \alpha, 1) = 1 - \alpha$ remains unchanged.)

**Note.** The preceding sentence gives the reason for uniformity. The exact coverage calculation in Section 14.4 holds throughout the normal model. Section 14.10 Uniform Confidence Intervals. Source passage: Ch_14/Ch_14.md, lines 322-322; proof lines 321-321; manuscript p. 302.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch14/TestInversionAndUniform.lean#L382-L409). Also: [`result_14_10_uniform_student_interval_normal`](../../../lean/Hansen_PSE/Ch14/TestInversionAndUniform.lean#L328-L380)

---

[Previous part](part_01.md) · End of [`ch14`](../ch14.md)
