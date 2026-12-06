<!-- Source: Hansen, Bruce E. (2022). Probability and Statistics for Economists. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23594-3 — examples_ch14.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 3 entries (3 Example); 0 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xvi + 383 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Example (14.3 comparison of 95 percent intervals)

**Depends on:** Definition (14.3 default 95 percent interval), Definition (14.3 normal-based interval), Definition (14.3 Student-based interval)

**Statement.**
The default interval (14.1) is similar to the intervals (14.2) and (14.3) for $\alpha=0.05$.
The interval (14.2) is slightly smaller since $Z _ {0.975}=1.96$. The student-based interval (14.3) is identical for $r=59$, larger for $r\lt59$, and slightly smaller for $r\gt59$.
Thus (14.1) is a simplified approximation to (14.2) and (14.3).

**Referenced equations:**

$$
    C=[\widehat{\theta}-2 s(\widehat{\theta}), \quad \widehat{\theta}+2 s(\widehat{\theta})] . \qquad (14.1)
$$

$$
    C=\left[\widehat{\theta}-Z _ {1-\alpha / 2} s(\widehat{\theta}), \quad \widehat{\theta}+Z _ {1-\alpha / 2} s(\widehat{\theta})\right] \qquad (14.2)
$$

$$
    C=\left[\widehat{\theta}-q _ {1-\alpha / 2} s(\widehat{\theta}), \quad \widehat{\theta}+q _ {1-\alpha / 2} s(\widehat{\theta})\right] \qquad (14.3)
$$

**Note (addendum).** The text says the Student interval (14.3) is identical to the default interval (14.1) for $r=59$ and slightly smaller for $r\gt59$. This holds only to rounding: the 0.975 Student quantile is about 2.0010 at $r=59$ and 2.0003 at $r=60$, both slightly above 2, and it first falls below 2 at $r=61$ (about 1.9996).

**Note (addendum).** Mathematical completion: Complementing the rounding remark above ($q _ {0.975}(59) \approx 2.00100$, $q _ {0.975}(60) \approx 2.00030$, and $q _ {0.975}(61) \approx 1.99962 \lt 2$; `hansen_2022_econometrics :: Theorem 5.10`), we give a self-contained proof for all real degrees of freedom $0 \lt r _ {1} \lt r _ {2} \lt \infty$ and $\alpha \in (0, 1)$ that $q _ {1-\alpha/2}(r _ {1}) \gt q _ {1-\alpha/2}(r _ {2}) \gt Z _ {1-\alpha/2}$ (Ghosh (1973)). By `Theorem 5.20` and `Result (3.17 gamma special cases and rescaling)`, for any $r \gt 0$ and $x \gt 0$, conditioning $t _ {r} = Z/\sqrt{Q _ {r}/r}$ on $Q _ {r} \sim \mathop{\mathrm{Gamma}}\nolimits(r/2, 1/2)$ ($Z \sim \mathrm{N}(0, 1)$ independent of $Q _ {r}$) gives $2G _ {r}(x) - 1 = ℙ[\vert t _ {r}\vert \le x] = 𝔼[\psi(Q _ {r}/r)]$, where $\psi(u) := 2\Phi(xu^{1/2}) - 1$ on $(0, \infty)$ has derivatives $\psi'(u) = xu^{-1/2}\phi(xu^{1/2}) \gt 0$ and $\psi''(u) = -\frac{1}{2}xu^{-3/2}\phi(xu^{1/2})(1 + x^{2}u) \lt 0$, so $\psi$ is strictly concave on $(0, \infty)$. For $0 \lt r _ {1} \lt r _ {2}$, write $Q _ {r _ {2}} = Q _ {r _ {1}} + W$ with independent $Q _ {r _ {1}} \sim \mathop{\mathrm{Gamma}}\nolimits(r _ {1}/2, 1/2)$ and $W \sim \mathop{\mathrm{Gamma}}\nolimits((r _ {2} - r _ {1})/2, 1/2)$; standard Beta–Gamma independence gives $Q _ {r _ {1}}/Q _ {r _ {2}} \sim \mathop{\mathrm{Beta}}\nolimits(r _ {1}/2, (r _ {2} - r _ {1})/2)$ independent of $Q _ {r _ {2}}$ with mean $r _ {1}/r _ {2}$ and non-degenerate conditional law given $Q _ {r _ {2}}$, so $𝔼[Q _ {r _ {1}}/r _ {1} \mid Q _ {r _ {2}}] = Q _ {r _ {2}}/r _ {2}$. Applying strict Jensen's inequality (`Theorem 2.9`) conditionally given $Q _ {r _ {2}}$ and then unconditionally with $𝔼[Q _ {r _ {2}}/r _ {2}] = 1$ yields $2G _ {r _ {1}}(x) - 1 = 𝔼[𝔼[\psi(Q _ {r _ {1}}/r _ {1}) \mid Q _ {r _ {2}}]] \lt 𝔼[\psi(Q _ {r _ {2}}/r _ {2})] = 2G _ {r _ {2}}(x) - 1 \lt \psi(1) = 2\Phi(x) - 1$ for every $x \gt 0$. Inverting these strictly increasing CDFs at $1 - \alpha \in (0, 1)$ proves $q _ {1-\alpha/2}(r _ {1}) \gt q _ {1-\alpha/2}(r _ {2}) \gt Z _ {1-\alpha/2}$ (with $\lim _ {r \to \infty} q _ {1-\alpha/2}(r) = Z _ {1-\alpha/2}$ by van der Vaart (1998, Lemma 21.2), here $Z _ {0.975} \approx 1.95996$), and strict set inclusion between (14.2) and (14.3) holds if and only if $s(\widehat{\theta}) \gt 0$ (whereas if $s(\widehat{\theta}) = 0$, all three intervals collapse to $\lbrace\widehat{\theta}\rbrace$).

**Note.** Section 14.3 Simple Confidence Intervals. Source passage: Ch_14/Ch_14.md, lines 61-63; manuscript p. 297.

**Note (references).** (1) Ghosh, B. K. (1973): “Some monotonicity theorems for χ², F and t distributions with applications,” *Journal of the Royal Statistical Society: Series B*, 35, 480-492. · [DOI 10.1111/j.2517-6161.1973.tb00976.x](https://doi.org/10.1111/j.2517-6161.1973.tb00976.x) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Example (14.8 exponential likelihood interval)

**Depends on:** Result (14.8 likelihood-ratio confidence interval)

**Statement.**
To illustrate, Figure 14.1 displays a log-likelihood function for an exponential distribution. The highest point of the likelihood coincides with the MLE. Subtracting the chi-square critical value from this point yields the horizontal line. The value of the parameter $\theta$ for which the log-likelihood exceeds this value are parameter values which are not rejected by the likelihood ratio test. This set is compact because the log-likelihood is single-peaked, and the set is asymmetric because the log-likelihood function is asymmetric about the MLE. The test-inversion asymptotic confidence interval is $[L, U]$, The interval includes more values of $\theta$ to the right of the MLE than to the left. This due to the asymmetry of the log-likelihood function.

*[Figure 14.1: image not reproduced; see manuscript p. 301.]*

Figure 14.1: Confidence Interval by Test Inversion

**Note (addendum).** The text says the horizontal line in Figure 14.1 is found by subtracting the chi-square critical value from the highest point of the log-likelihood, and the figure labels that drop $q _ {0.95}$. Since $\mathop{\mathrm{LR}}\nolimits _ {n}(\theta)$ is twice the log-likelihood difference, the set $\mathop{\mathrm{LR}}\nolimits _ {n}(\theta)\leq q _ {1-\alpha}$ is where the log-likelihood is within $q _ {1-\alpha}/2$ of its maximum. The drop is half the critical value, about 1.92 at the 95 percent level.

**Note (addendum).** Mathematical completion: Complementing the critical-value scaling remark above ($\ell _ {n}(\theta) \ge \ell _ {n}(\widehat{\theta}) - q _ {1-\alpha}/2$, drop ${\approx 1.9207}$ at $1 - \alpha = 0.95$), three analytical properties govern this example for $n \ge 1$ on the $\text{probability-}{1}$ event $\lbrace\bar{X} _ {n} \gt 0\rbrace$: (1) *Compactness requires boundary divergence, not single-peakedness alone*: Being continuous and strictly single-peaked (strictly quasiconcave) on $(0, \infty)$ guarantees superlevel sets are intervals, but does not by itself imply compactness; for example, $g(\theta) := -(\theta - 1)^{2}/(1 + (\theta - 1)^{2})$ on $(0, \infty)$ is continuous and strictly single-peaked at $\theta = 1$, yet $\lbrace\theta \gt 0 : g(\theta) \ge -1.92\rbrace = (0, \infty)$ is neither bounded nor closed in $ℝ$. Compactness $[L, U] \subset (0, \infty)$ holds here because, in addition to continuity and strict quasiconcavity, the exponential log-likelihood satisfies $\lim _ {\theta \downarrow 0}\ell _ {n}(\theta) = \lim _ {\theta \to \infty}\ell _ {n}(\theta) = -\infty$. (2) *Proof of right-skewed asymmetry (*$U - \widehat{\theta} \gt \widehat{\theta} - L$): Under either exponential parameterization, setting $r := \theta/\widehat{\theta} \gt 0$ gives $\mathop{\mathrm{LR}}\nolimits _ {n}(\theta) = 2n\psi(r)$ strictly decreasing on $(0, 1)$ and strictly increasing on $(1, \infty)$ with $\psi(1) = 0$: for the mean/scale density $\theta^{-1}e^{-x/\theta}$ ($\ell _ {n}(\theta) = -n\log\theta - n\bar{X} _ {n}/\theta$, $\widehat{\theta} = \bar{X} _ {n}$), $\psi(r) = \log r + r^{-1} - 1$ satisfies $\frac{d}{d\delta}[\psi(1 - \delta) - \psi(1 + \delta)] = \frac{4\delta^{2}}{(1 - \delta^{2})^{2}} \gt 0$ for all $\delta \in (0, 1)$, while for the rate density $\theta e^{-\theta x}$ ($\ell _ {n}(\theta) = n\log\theta - n\theta\bar{X} _ {n}$, $\widehat{\theta} = \bar{X} _ {n}^{-1}$), $\psi(r) = r - 1 - \log r$ satisfies $\frac{d}{d\delta}[\psi(1 - \delta) - \psi(1 + \delta)] = \frac{2\delta^{2}}{1 - \delta^{2}} \gt 0$ for all $\delta \in (0, 1)$. Integrating from ${0}$ to $\delta \in (0, 1)$ via `Theorem A.20` gives $\psi(1 - \delta) \gt \psi(1 + \delta)$ for every $\delta \in (0, 1)$ (while $1 - \delta \le 0$ for ${\delta \ge 1}$), so $2n\psi(L/\widehat{\theta}) = 2n\psi(U/\widehat{\theta}) = q _ {1-\alpha} \gt 0$ implies $U - \widehat{\theta} \gt \widehat{\theta} - L$ in both parameterizations. (3) *Exact pivotality at finite* $n$: Because $W := \bar{X} _ {n}/\theta _ {0}$ (mean model) or $\theta _ {0}\bar{X} _ {n}$ (rate model) satisfies $2nW \sim \chi^{2} _ {2n}$ (`Result (3.17 gamma special cases and rescaling)`), $\mathop{\mathrm{LR}}\nolimits _ {n}(\theta _ {0}) = 2n(W - 1 - \log W)$ is an *exact* distribution-free pivot for every $n \ge 1$, and $C = [r _ {-}\widehat{\theta}, r _ {+}\widehat{\theta}] \subset (0, \infty)$ automatically respects positivity ${\theta \gt 0}$ at every sample size.

**Note.** Section 14.8 Confidence Intervals by Test Inversion. Source passage: Ch_14/Ch_14.md, lines 284-288; manuscript p. 301.

---

### Example (14.9 imprecise policy effect)

**Depends on:** Definition 14.3

**Statement.**
Wide confidence intervals (relative to the meaning of the parameter) indicate that the parameter estimate is imprecise and therefore does not give useful information.
When confidence intervals are wide they include many values. This can lead to an “acceptance” of a default null hypothesis (such as the hypothesis that a policy effect is zero).
In this context it is a mistake to deduce that the empirical study provides evidence in favor of the null hypothesis of no policy effect. Rather, the correct deduction is that the sample was insufficiently informative to shed light on the question.
Understanding why the sample was insufficiently informative may lead to a substantive finding (for example, that the underlying population is highly heterogeneous) or it may not. In any event this analysis indicates that when testing a policy effect it is important to examine both the p-value and the width of the confidence interval relative to the meaning of the policy effect parameter.

**Note (addendum).** Mathematical completion: Formalizing Section 14.9's Type II error vs. informative precision distinction via `Result (14.8 inversion of t-statistics)` and local asymptotic power (`Result (13.7 interpretation of nonrejection)`; `hansen_2022_econometrics :: Definition (9.6 statistical significance)`; `hansen_2022_econometrics :: Theorem 9.10`): let $C = [\widehat{\theta} - c\thinspace s(\widehat{\theta}), \thinspace \widehat{\theta} + c\thinspace s(\widehat{\theta})]$ ($c = Z _ {1-\alpha/2} \gt 0$, $s(\widehat{\theta}) \gt 0$) have half-width $w := c\thinspace s(\widehat{\theta})$. Non-rejection of $ℍ _ {0} : \theta = 0$ at level $\alpha$ ($\vert T(0)\vert = \vert\widehat{\theta}\vert/s(\widehat{\theta}) \le c$, i.e., $p \ge \alpha$) is samplewise equivalent to $0 \in C$. However, if a policy effect of magnitude ${\Delta \gt 0}$ is substantively important and the study is noisy with $s(\widehat{\theta}) \ge \Delta/c$ (so $w \ge \Delta$), then under $(\widehat{\theta} - \theta)/s(\widehat{\theta}) \approx \mathrm{N}(0, 1)$ at a true policy effect $\theta = \Delta$, the standardized signal $\delta := \Delta/s(\widehat{\theta}) \le c$ yields non-rejection probability $ℙ _ {\Delta}[0 \in C] \approx \Phi(c - \delta) - \Phi(-c - \delta)$—for example, at $\alpha = 0.05$ ($c \approx 1.96$) when $s(\widehat{\theta}) = \Delta$ ($\delta = 1$), $ℙ _ {\Delta}[0 \in C] \approx \Phi(0.96) - \Phi(-2.96) \approx 0.830$, an $83{\char"25}$ Type II error rate! Conversely, certifying that $\vert\theta\vert \lt \Delta$ (substantive negligibility) requires a *narrow* interval strictly contained inside $(-\Delta, \Delta)$ (necessary condition $w \lt \Delta$, i.e., $s(\widehat{\theta}) \lt \Delta/c$; formally, Schuirmann's (1987) two one-sided equivalence test at level $\alpha$ rejects $\vert\theta\vert \ge \Delta$ iff $[\widehat{\theta} - Z _ {1-\alpha}s(\widehat{\theta}), \thinspace \widehat{\theta} + Z _ {1-\alpha}s(\widehat{\theta})] \subset (-\Delta, \Delta){}$).

**Note.** The policy effect is the section’s hypothetical example of how to interpret a wide interval containing zero. Section 14.9 Usage of Confidence Intervals. Source passage: Ch_14/Ch_14.md, lines 298-301; manuscript p. 302.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Schuirmann, Donald J. (1987): “A comparison of the two one-sided tests procedure and the power approach for assessing the equivalence of average bioavailability,” *Journal of Pharmacokinetics and Biopharmaceutics*, 15, 657-680. · [DOI 10.1007/BF01068419](https://doi.org/10.1007/BF01068419)
