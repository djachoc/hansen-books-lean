[Econometrics: records](../README.md) / [`ch28`](README.md)

### Result (28.11 AIC and BIC selection via likelihood ratio statistic)

**Depends on:** Definition (28.2 likelihood BIC and AIC)

**Regime.** Deterministic algebraic comparison of two nested parametric models $ℳ _ 1 \subset ℳ _ 2$ with $K _ 1 \lt K _ 2$ parameters and $r=K _ 2-K _ 1$.

**Delivers.** Threshold rules showing AIC selects the smaller model when $\mathrm{LR}\lt2r$ ($F\lt2$, or $\vert t\vert\lt\sqrt{2}\approx 1.41$ when $r=1$) and BIC selects the smaller model when $\mathrm{LR}\lt r\log(n)$ ($F\lt\log(n){}$).

**Statement.**
Since the AIC and BIC are penalized log-likelihoods, AIC and BIC selection are related to likelihood ratio testing. Suppose we have two nested models $ℳ _ {1}$ and $ℳ _ {2}$ with log-likelihoods $\ell _ {1 n}\left(\widehat{\theta} _ {1}\right)$ and $\ell _ {2 n}\left(\widehat{\theta} _ {2}\right)$ and $K _ {1}\lt K _ {2}$ estimated parameters. AIC selects $ℳ _ {1}$ if $\mathop{\mathrm{AIC}}\nolimits\left(K _ {1}\right)\lt\mathop{\mathrm{AIC}}\nolimits\left(K _ {2}\right)$ which occurs when

$$
    \mathop{\mathrm{LR}}\nolimits=2\left(\ell _ {2 n}\left(\widehat{\theta} _ {2}\right)-\ell _ {1 n}\left(\widehat{\theta} _ {1}\right)\right)\lt2 r
$$

where $r=K _ {2}-K _ {1}$. Thus AIC selection is similar to selection by likelihood ratio testing with a different critical value. Rather than using a critical value from the chi-square distribution the "critical value" is ${2} r$. This is not to say that AIC selection is testing (it is not). But rather that there is a similar structure in the decision.

There are two useful practical implications. One is that when test statistics are reported in their $F$ form (which divide by the difference in coefficients $r$ ) then the AIC "critical value" is 2. The AIC selects the restricted (smaller) model if $F\lt2$. It selects the unrestricted (larger) model if $F\gt2$.

Another useful implication is in the case of considering a single coefficient (when $r=1$ ). AIC selects the coefficient (the larger model) if $\mathrm{LR}\gt2$. In contrast a 5\% significance test "selects" the larger model (rejects the smaller) if $\mathrm{LR}\gt3.84$. Thus AIC is more generous in terms of selecting larger models. An equivalent way of seeing this is that AIC selects the coefficient if the t-ratio exceeds 1.41 while the 5\% significance test selects if the t-ratio exceeds 1.96.

Similar comments apply to BIC selection though the effective critical values are different. For comparing models with coefficients $K _ {1}\lt K _ {2}$ the BIC selects $ℳ _ {1}$ if $\mathrm{LR}\lt\log (n) r$. The "critical value" for an $F$ statistic is $\log (n)$. Hence BIC selection becomes stricter as sample sizes increase.

**Referenced equations:**

$$
    \mathrm{BIC}=-2 \ell _ {n}(\widehat{\theta})+K \log (n) . \qquad (28.6)
$$

$$
    \mathrm{AIC}=-2 \ell _ {n}(\widehat{\theta})+2 K . \qquad (28.7)
$$

**Proof.**

$$
    \left.-2 \ell _ {1 n}\left(\widehat{\theta} _ {1}\right)+2 K _ {1}\lt-2 \ell _ {2 n}\left(\widehat{\theta} _ {2}\right)\right)+2 K _ {2}
$$

**Note (addendum).** Mathematical completion: For nested models $ℳ _ {1} \subset ℳ _ {2}$ ($\Theta _ {1} \subset \Theta _ {2}$, $r = K _ {2} - K _ {1} \ge 1$, $n \ge 1$) with finite maximized log-likelihoods, $\Theta _ {1} \subset \Theta _ {2}$ implies $\ell _ {2n}(\widehat{\theta} _ {2}) \ge \ell _ {1n}(\widehat{\theta} _ {1})$ so $\mathrm{LR} \ge 0$, and the threshold rules $\mathrm{AIC}(K _ {1}) \lt \mathrm{AIC}(K _ {2}) \iff \mathrm{LR} \lt 2r$ and $\mathrm{BIC}(K _ {1}) \lt \mathrm{BIC}(K _ {2}) \iff \mathrm{LR} \lt r\log(n)$ hold identically (with BIC stricter than AIC iff $\log(n) \gt 2 \iff n \ge 8$). Note, however, that the $F$-statistic and $t$-ratio translations ($F \lt 2$, $\vert t\vert \lt \sqrt{2} \approx 1.4142$ for AIC; $F \lt \log(n)$ for BIC) are *asymptotic* rather than exact in unknown-variance normal linear regression (28.3)–(28.4): with $k _ {2}$ regressors in $ℳ _ {2}$ ($n \gt k _ {2}$), $\mathrm{LR} = n\log(\widehat{\sigma} _ {1}^{2}/\widehat{\sigma} _ {2}^{2}) = n\log(1 + \frac{rF}{n - k _ {2}})$, so $\mathrm{LR} \lt 2r \iff F \lt \frac{n - k _ {2}}{r}(e^{2r/n} - 1) = 2(1 - \frac{k _ {2} - r}{n}) + O(n^{-2})$, converging to $F \lt 2$ (and $\vert t\vert = \sqrt{F} \lt \sqrt{2}$, whose two-sided standard normal $p$-value is $2(1 - \Phi(\sqrt{2})) \approx 0.1573$, compared with $2(1 - \Phi(1.96)) \approx 0.05$) as $n \to \infty$.

**Note.** The intermediate inequality $-2\ell _ {1n}(\widehat{\theta} _ 1)+2K _ 1\lt-2\ell _ {2n}(\widehat{\theta} _ 2)+2K _ 2$ rearranges directly to $\mathrm{LR}\lt2(K _ 2-K _ 1)$. Section 28.11 Relation with Likelihood Ratio Testing. Source passage: Ch_28/Ch_28.md, lines 516-516, 524-534; proof lines 518-520; manuscript p. 882.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch28/Criteria.lean#L33-L44)
