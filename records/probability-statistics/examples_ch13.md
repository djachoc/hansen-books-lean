<!-- Source: Hansen, Bruce E. (2022). Probability and Statistics for Economists. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23594-3 — examples_ch13.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 18 entries (18 Example); 0 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xvi + 383 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Example (13.2 zero policy effect)

**Depends on:** Definition (13.2 point hypothesis)

**Statement.**
A common example arises where $\theta$ measures the effect of a proposed policy. A typical question is whether or not the effect is zero. This can be answered by testing the hypothesis that the policy has no effect. The latter is equivalent to the statement that $\theta=0$. This hypothesis is represented by the value $\theta _ {0}=0$.

**Note.** Section 13.2 Hypotheses. Source passage: Ch_13/Ch_13.md, lines 15-15; manuscript p. 271.

---

### Example (13.2 difference between groups)

**Depends on:** Definition (13.2 point hypothesis)

**Statement.**
Another common example is where $\theta$ represents the difference in an average characteristic or choice between groups. The hypothesis that there is no average difference between the groups is the statement that $\theta=0$. This hypothesis is $\theta=\theta _ {0}$ with $\theta _ {0}=0$.

**Note.** Section 13.2 Hypotheses. Source passage: Ch_13/Ch_13.md, lines 17-17; manuscript p. 271.

---

### Example (13.2 early childhood education)

**Depends on:** Definition 13.1, Definition (13.2 one-sided and two-sided alternatives)

**Statement.**
We illustrate by two examples. The first is the question of the impact of an early childhood education program on adult wage earnings. We want to know if participation in the program as a child increases wages years later as an adult. Write $\theta$ as the difference in average wages between the populations of individuals who participated in early childhood education versus individuals who did not. The null hypothesis is that the program has no effect on average wages, so $\theta _ {0}=0$. The alternative hypothesis is that the program increases average wages, so the alternative is one-sided $ℍ _ {1}: \theta\gt0$.

**Note.** Section 13.2 Hypotheses. Source passage: Ch_13/Ch_13.md, lines 39-39; manuscript p. 272.

---

### Example (13.2 bus travel times)

**Depends on:** Definition 13.1, Definition (13.2 one-sided and two-sided alternatives)

**Statement.**
For our second example, suppose there are two bus routes from your home to the university: Bus 1 and Bus 2. You want to know which (on average) is faster. Write $\theta$ as the difference in mean travel times between Bus 1 and 2. A reasonable starting point is the hypothesis that the two buses take the same amount of time. We set this as the null hypothesis, so $\theta _ {0}=0$. The alternative hypothesis is that the two routes have different travel times, which is the two-sided alternative $ℍ _ {1}: \theta \neq 0$.

**Note.** Section 13.2 Hypotheses. Source passage: Ch_13/Ch_13.md, lines 41-41; manuscript p. 272.

---

### Example (13.3 education decision rule)

**Depends on:** Example (13.2 early childhood education), Definition (13.3 acceptance and rejection regions), Definition (13.3 test statistic and critical value)

**Statement.**
Take the early childhood education example. To investigate you find ${2} n$ adults who were raised in similar settings to one another, of whom $n$ attended an early childhood education program. You interview the individuals and (among other questions) determine their current wage earnings. You decide to test the null hypothesis by comparing the average wages of the two groups. Let $\bar{W} _ {1}$ be the average wage in the early childhood education group, and let $\bar{W} _ {2}$ be the average wage in the remaining sample. You decide on the following decision rule. If $\bar{W} _ {1}$ exceeds $\bar{W} _ {2}$ by some threshold, e.g. &#8203;\$A/hour, you reject the null hypothesis that the average in the population is the same; if the difference between $\bar{W} _ {1}$ and $\bar{W} _ {2}$ is less than &#8203;\$A/hour you accept the null hypothesis. The acceptance region $S _ {0}$ is the set $\left\lbrace\bar{W} _ {1}-\bar{W} _ {2} \leq A\right\rbrace$. The rejection region $S _ {1}$ is the set $\left\lbrace\bar{W} _ {1}-\bar{W} _ {2}\gt A\right\rbrace$.

To illustrate, Figure 13.2 displays the acceptance and rejection regions for this example by a plot in $\left(\bar{W} _ {1}, \bar{W} _ {2}\right)$ space. The acceptance region is the light shaded area and the rejection region is the dark shaded region. These regions are rules: they represent how a decision is determined by the data. For example two observation pairs $a$ and $b$ are displayed. Point $a$ satisfies $\bar{W} _ {1}-\bar{W} _ {2} \leq A$ so you "Accept $ℍ _ {0}$". Point $b$ satisfies $\bar{W} _ {1}-\bar{W} _ {2}\gt A$ so you "Reject $ℍ _ {0}$".

*[Figure 13.2: image not reproduced; see manuscript p. 274.]*

Figure 13.2: Acceptance and Rejection Regions: Early Childhood Education Example

In the education example we set $T=\bar{W} _ {1}-\bar{W} _ {2}$ and $c=A$. 

**Note (addendum).** Mathematical completion: Here the ${2}n$-observation sample $(W _ {1,1}, \dots, W _ {1,n}, W _ {2,1}, \dots, W _ {2,n}) \in ℝ^{n} \times ℝ^{n}$ ($n \ge 1$) consists of two group samples with sample means $\bar{W} _ {g} = \frac{1}{n}\sum _ {i=1}^{n}W _ {g,i}$ ($g \in \lbrace1, 2\rbrace$), and for any threshold $A \in ℝ$, $S _ {1} = \lbrace(w _ {1}, w _ {2}) \in ℝ^{n} \times ℝ^{n} : \bar{w} _ {1} - \bar{w} _ {2} \gt A\rbrace$ and $S _ {0} = ℝ^{2n} \setminus S _ {1}$ form a Borel-measurable open/closed half-space partition of $ℝ^{2n}$.

**Note.** Section 13.3 Acceptance and Rejection. Source passage: Ch_13/Ch_13.md, lines 59-61, 65-67, 82-82; manuscript p. 273-274.

---

### Example (13.3 bus travel decision rule)

**Depends on:** Example (13.2 bus travel times), Definition (13.3 acceptance and rejection regions), Definition (13.3 test statistic and critical value)

**Statement.**
Take the bus route example. Suppose you investigate the hypotheses by conducting an experiment. You ride each bus once and record the time it takes to travel from home to the university. Let $X _ {1}$ and $X _ {2}$ be the two recorded travel times. You adopt the following decision rule: If the absolute difference in travel times is greater than $B$ minutes you will reject the hypothesis that the average travel times are the same, otherwise you will accept the hypothesis. The acceptance region $S _ {0}$ is the set $\left\lbrace\left\vert X _ {1}-X _ {2}\right\vert \leq B\right\rbrace$. The rejection region $S _ {1}$ is the set $\left\lbrace\left\vert X _ {1}-X _ {2}\right\vert\gt B\right\rbrace$. These sets are displayed in Figure 13.3. Since the alternative hypothesis is two-sided the rejection region is the union of two disjoint sets. To illustrate how decisions are made, three observation pairs $a, b$, and $c$ are displayed. Point $a$ satisfies $X _ {2}-X _ {1}\gt B$ so you "Reject $ℍ _ {0}$". Point $c$ satisfies $X _ {1}-X _ {2}\gt B$ so you also "Reject $ℍ _ {0}$". Point $b$ satisfies $\left\vert X _ {1}-X _ {2}\right\vert \leq B$ so you "Accept $ℍ _ {0}$".

In the bus route example we set $T=X _ {1}-X _ {2}$ and $C=\lbrace x\lt-B$ and $x\gt B\rbrace$.

*[Figure 13.3: image not reproduced; see manuscript p. 275.]*

Figure 13.3: Acceptance and Rejection Regions: Bus Travel Example

**Note (printed slip).** The bus example joins the two rejection tails with “and”. Read “or”, as in the absolute-difference rule and Figure 13.3.

**Note (addendum).** Mathematical completion: Complementing the union/intersection slip in $C = \lbrace x \in ℝ : x \lt -B \text{ or } x \gt B\rbrace$, the geometric claim that $S _ {1} = \lbrace(x _ {1}, x _ {2}) \in ℝ^{2} : \vert x _ {1} - x _ {2}\vert \gt B\rbrace = \lbrace x _ {1} - x _ {2} \lt -B\rbrace \cup \lbrace x _ {1} - x _ {2} \gt B\rbrace$ is the union of two **disjoint** sets (with nonempty acceptance strip $S _ {0} = \lbrace\vert x _ {1} - x _ {2}\vert \le B\rbrace$) requires $B \ge 0$ (if $B \lt 0$, the two open half-planes overlap on $\lbrace\vert x _ {1} - x _ {2}\vert \lt -B\rbrace$, $S _ {1} = ℝ^{2}$, and $S _ {0} = \emptyset$).

**Note.** Section 13.3 Acceptance and Rejection. Source passage: Ch_13/Ch_13.md, lines 63-63, 83-83, 87-89; manuscript p. 273-275.

---

### Example (13.4 education policy errors)

**Depends on:** Example (13.2 early childhood education), Definition (13.4 Type I and Type II errors)

**Statement.**
In the early education example a Type I error is the incorrect decision that "early childhood education increases adult wages" when the truth is that the policy has no effect. A Type II error is the incorrect decision that "early childhood education does not increase adult wages" when the truth is that it does increase wages.

While both Type I and Type II errors are mistakes they are different types of mistakes and lead to different consequences. They should not be viewed symmetrically. In the education example a Type I error may lead to the decision to implement early childhood education. This means that resources will be devoted to a policy which does not accomplish the intended $\text{goal}{ }^{1}$. On the other hand, a Type II error may lead to a decision to not implement early childhood education. This means that the benefits of the intervention will not be realized. Both errors lead to negative outcomes, but they are different types of errors and not symmetric.

**Note.** The footnote on manuscript p. 276 reads “We are abstracting from other potential benefits of an early childhood education program.” Section 13.4 Type I and II Error. Source passage: Ch_13/Ch_13.md, lines 102-102, 112-112; manuscript p. 275-276.

---

### Example (13.4 bus travel errors)

**Depends on:** Example (13.2 bus travel times), Definition (13.4 Type I and Type II errors)

**Statement.**
In our bus route example a Type I error is the incorrect decision that the average travel times are different when the truth is that they are the same. A Type II error is the incorrect decision that the average travel times are the same when the truth is that they are different.

Again consider the bus route question. A Type I error may lead to the decision to exclusively take Bus 1. The cost is inconvenience due to avoiding Bus 2. A Type II error may lead to the decision to take whichever bus is more convenient. The cost is the differential travel time between the routes.

The importance or seriousness of the error depends on the (unknown) truth. In the bus route example if both buses are equally convenient then the cost of a Type I error may be negligible. If the difference in average travel times is small (e.g. one minute) then the cost of a Type II error may be small. But if the difference in convenience and/or travel times is greater, then a Type I and/or Type II error may have a more significant cost.

**Note.** Section 13.4 Type I and II Error. Source passage: Ch_13/Ch_13.md, lines 104-104, 114-116; manuscript p. 275-276.

---

### Example (13.5 normal power function)

**Depends on:** Theorem 13.1, Result (13.5 one-sided power and size), Definition 13.5, Definition 13.7

**Statement.**
Figure 13.5 illustrates a null sampling distribution and critical region for a test with 5\% size. The critical region $T\gt c$ is shaded and has 5\% of the probability mass. The acceptance region $T \leq c$ is unshaded and has 95\% of the probability mass.

*[Figure 13.6: image not reproduced; see manuscript p. 279.]*

Figure 13.6: Sampling Distribution Under the Alternative for a One-Sided Test

The power of the test is

$$
    \pi(F)=1-G\left(G _ {0}^{-1}(1-\alpha) \mid F\right) .
$$

This depends on $\alpha$ and the distribution $F$. For illustration again take the case of a normal sample mean where $G(x \mid F)=\Phi((x-\theta) / \sigma)$. In this case the power equals

$$
    \begin{aligned}
    \pi(F) & =1-\Phi\left(\left(\sigma Z _ {1-\alpha}-\theta\right) / \sigma\right) \cr
    & =1-\Phi\left(Z _ {1-\alpha}-\theta / \sigma\right) .
    \end{aligned}
$$

Given $\alpha$ this is a monotonically increasing function of $\theta / \sigma$. The power of the test is the probability of rejection when the alternative hypothesis is true. We see from this expression that the power is increasing as $\theta$ increases and as $\sigma$ decreases.

Figure 13.6 illustrates the sampling distribution under one value of the alternative. The density marked $\text{"}\mathrm{F} _ {0}$" is the null distribution. The density marked $\text{"}\mathrm{F} _ {1}$" is the distribution under the alternative hypothesis. The critical region is the shaded region. The dark shaded region is 5\% of the probability mass of the critical region under the null. The full shaded region is the probability mass of the critical region under this alternative, and in this case equals 37\%. This means that for this particular alternative $\theta _ {1}$ the power of the test equals 37\% – the probability of rejecting the null is slightly higher than one in three.

*[Figure 13.7: image not reproduced; see manuscript p. 280.]*

Figure 13.7: Power Function

In Figure 13.7 we plot the normal power function as a function of $\theta / \sigma$ for $\alpha=0.1,0.05$ and 0.005. At $\theta / \sigma=0$ the function equals the size $\alpha$. The power function is monotonically increasing in $\theta / \sigma$ and asymptotes to 1. The three power functions are strictly ranked. This shows how increasing the size of the test (the probability of a Type I error) increases the power (the complement of the probability of a Type II error). In particular, you can see that the power of the test with size 0.005 is much lower than the other power functions.

**Note (printed slip).** In the discussion of Figure 13.6, the text calls the dark shaded area “5% of the probability mass of the critical region under the null”; read 5% of the total probability mass under the null (the entire null probability mass of the critical region).

**Note (addendum).** Mathematical completion: Here $\theta _ {0} = 0$, ${\sigma \gt 0}$ is the standard deviation of the normal statistic $T \sim \mathrm{N}(\theta, \sigma^{2})$ (e.g., $\sigma = \sigma _ {X}/\sqrt{n}$ for an i.i.d. sample mean), and $\delta := \theta/\sigma$. Writing $\pi(\theta, \sigma) = 1 - \Phi(Z _ {1-\alpha} - \delta) = \Phi(\delta - Z _ {1-\alpha})$, since $\Phi^{\prime}(u) = \phi(u) = (2\pi)^{-1/2}e^{-u^{2}/2} \gt 0$ on $ℝ$ (`Definition (5.2 standard normal distribution function)`), we have $\partial \pi / \partial \delta = \phi(Z _ {1-\alpha} - \delta) \gt 0$ for all $\delta \in ℝ$ (so $\pi$ is strictly increasing in $\theta$ for every ${\sigma \gt 0}$, with $\lim _ {\delta \to -\infty} \pi = 0$, $\pi\big\vert _ {\delta=0} = \alpha$, and $\lim _ {\delta \to +\infty} \pi = 1$). However, $\partial \pi / \partial \sigma = -\phi(Z _ {1-\alpha} - \theta/\sigma)(\theta/\sigma^{2})$, so the claim that power increases as $\sigma$ decreases holds specifically on the one-sided alternative region ${\theta \gt 0}$ (for ${\theta \lt 0}$, rejection probability decreases toward ${0}$ as ${\sigma \downarrow 0}$). Finally, for $0 \lt \alpha _ {1} \lt \alpha _ {2} \lt 1$, strict monotonicity of $\Phi^{-1}$ gives $Z _ {1-\alpha _ {1}} \gt Z _ {1-\alpha _ {2}}$, hence $1 - \Phi(Z _ {1-\alpha _ {1}} - \delta) \lt 1 - \Phi(Z _ {1-\alpha _ {2}} - \delta)$ for every $\delta \in ℝ$ (and in Figure 13.6, $37{\char"25}$ power at $\alpha = 0.05$ corresponds to $\theta _ {1}/\sigma = Z _ {0.95} - \Phi^{-1}(0.63) \approx 1.3130$).

**Note.** Figure 13.5 appears on folio 278. Figures 13.6 and 13.7 appear on folios 279 and 280. Section 13.5 One-Sided Tests. Source passage: Ch_13/Ch_13.md, lines 194-223; manuscript p. 279-280.

---

### Example (13.6 normal two-sided rejection regions)

**Depends on:** Result (13.6 two-sided critical value), Definition 13.7

**Statement.**
When $G _ {0}(x)=\Phi(x / \sigma)$ the two-sided critical value (13.4) equals $c=\sigma Z _ {1-\alpha / 2}$. For $\alpha=0.05$ this implies $Z _ {1-\alpha / 2}=1.96$. The test accepts $ℍ _ {0}$ if $\vert T\vert \leq c$ and rejects $ℍ _ {0}$ if $\vert T\vert\gt c$.

*[Figure 13.8: image not reproduced; see manuscript p. 281.]*

Figure 13.8: Null Sampling Distribution for a Two-Sided Test

Figure 13.8 illustrates a null sampling distribution and critical region for a two-sided test with 5\% size. The critical region is the union of the two tails of the sampling distribution. Each of the sub-rejection regions has 2.5\% of the probability mass.

Figure 13.9 illustrates the sampling distribution under the alternative. The alternative shown has $\theta _ {1}\gt\theta _ {0}$ so the sampling density is shifted to the right. This means that the distribution under the alternative has very little probability mass for the left rejection region $T\lt-c$ but instead has all probability mass in the right tail. In this case the power of the test is 26\%.

*[Figure 13.9: image not reproduced; see manuscript p. 282.]*

Figure 13.9: Sampling Distribution Under Alternative for a Two-Sided Test

**Referenced equations:**

$$
    c=G _ {0}^{-1}(1-\alpha) . \qquad (13.4)
$$

**Note (printed slip).** The example cites (13.4) for the two-sided critical value. The two-sided quantile is in the unnumbered display immediately preceding the example, and (13.4) gives the one-sided quantile.

**Note (printed slip).** Figures 13.8 and 13.9 label both cutoffs c. The left cutoff in both figures represents −c.

**Note (addendum).** Mathematical completion: Under $T \sim \mathrm{N}(\theta - \theta _ {0}, \sigma^{2})$ with ${\sigma \gt 0}$ and $\alpha \in (0, 1)$, setting $\delta := (\theta - \theta _ {0})/\sigma$, the exact two-sided power function is $\pi _ {2}(\delta) = ℙ[\vert T\vert \gt \sigma Z _ {1-\alpha/2}] = 1 - \Phi(Z _ {1-\alpha/2} - \delta) + \Phi(-Z _ {1-\alpha/2} - \delta)$ (at $\alpha = 0.05$, $Z _ {0.975} \approx 1.95996$, and at ${\delta \approx 1.3130}$ from `Example (13.5 normal power function)` where one-sided power was $37{\char"25}$, two-sided power drops to $1 - \Phi(0.6470) + \Phi(-3.2730) \approx 0.2594 \approx 26{\char"25}$ as in Figure 13.9; compare `hansen_2022_econometrics :: Theorem 9.10`). Notice that $\pi _ {2}$ is even ($\pi _ {2}(-\delta) = \pi _ {2}(\delta){}$) and strictly increasing on $[0, \infty)$ because $\pi _ {2}^{\prime}(\delta) = \phi(Z _ {1-\alpha/2} - \delta) - \phi(Z _ {1-\alpha/2} + \delta) \gt 0$ for all ${\delta \gt 0}$ (since $Z _ {1-\alpha/2} \gt 0$ implies $\vert Z _ {1-\alpha/2} - \delta\vert \lt \vert Z _ {1-\alpha/2} + \delta\vert$), so $\pi _ {2}(\delta) \gt \alpha$ for all ${\delta \ne 0}$ (strict unbiasedness; Lehmann and Romano (2005, Theorem 5.1.1)); moreover, for every ${\delta \gt 0}$, $\pi _ {2}(\delta) \lt 1 - \Phi(Z _ {1-\alpha} - \delta)$ strictly by $\mu$-a.e. uniqueness in `Theorem 13.5`.

**Note.** Section 13.6 Two-Sided Tests. Source passage: Ch_13/Ch_13.md, lines 257-269; manuscript p. 281-282.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Lehmann, Erich L. and Joseph P. Romano (2005): *Testing Statistical Hypotheses*, Third Edition, Springer. · [DOI 10.1007/0-387-27605-X](https://doi.org/10.1007/0-387-27605-X)

---

### Example (13.7 early childhood education)

**Depends on:** Result (13.7 interpretation of nonrejection), Example (13.2 early childhood education)

**Statement.**
Take the early childhood education example. If we test the hypothesis $\theta=0$ we are seeking evidence that the program had a positive effect on adult wages. Suppose we fail to reject the null hypothesis given the sample. This could be because there is indeed no effect of the early childhood education program on adult wages. It could also be because the effect is small relative to the spread of wages in the population. It could also be because the sample size was insufficiently large to be able to measure the effect sufficiently precisely. All of these are valid possibilities, and we do no know which is which without more information. If the test statistic fails to reject $\theta=0$, it is categorically incorrect to state "The evidence shows that early childhood education has no effect on wages". Instead you can state "The study failed to find evidence that there is an effect on wages." More information can be obtained by examining a confidence interval for $\theta$, which is discussed in the following chapter.

**Note.** Section 13.7 What Does "Accept $ℍ _ {0}$" Mean About $ℍ _ {0}$? Source passage: Ch_13/Ch_13.md, lines 279-279; manuscript p. 282-283.

---

### Example (13.10 normal mean known variance)

**Depends on:** Definition (13.10 likelihood ratio statistic for simple hypotheses), Theorem 13.1

**Statement.**
**Example**: $X \sim \mathrm{\nobreakspace N}\left(\theta, \sigma^{2}\right)$ with $\sigma^{2}$ known. The log-likelihood function is

$$
    \ell _ {n}(\theta)=-\frac{n}{2} \log \left(2 \pi \sigma^{2}\right)-\frac{1}{2 \sigma^{2}} \sum _ {i=1}^{n}\left(X _ {i}-\theta\right)^{2} .
$$

The likelihood ratio statistic for $ℍ _ {0}: \theta=\theta _ {0}$ against $ℍ _ {1}: \theta=\theta _ {1}\gt\theta _ {0}$ is

$$
    \begin{aligned}
    \mathrm{LR} _ {n} & =2\left(\ell _ {n}\left(\theta _ {1}\right)-\ell _ {n}\left(\theta _ {0}\right)\right) \cr
    & =\frac{1}{\sigma^{2}} \sum _ {i=1}^{n}\left(\left(X _ {i}-\theta _ {0}\right)^{2}-\left(X _ {i}-\theta _ {1}\right)^{2}\right) \cr
    & =\frac{2 n}{\sigma^{2}} \bar{X} _ {n}\left(\theta _ {1}-\theta _ {0}\right)+\frac{n}{\sigma^{2}}\left(\theta _ {0}^{2}-\theta _ {1}^{2}\right) .
    \end{aligned}
$$

The test rejects $ℍ _ {0}$ in favor of $ℍ _ {1}$ if $\mathrm{LR} _ {n}\gt c$ for some $c$, which is the same as rejecting if

$$
    T=\sqrt{n}\left(\frac{\bar{X} _ {n}-\theta _ {0}}{\sigma}\right)\gt b
$$

for some $b$. Set $b=Z _ {1-\alpha}$ so that

$$
    ℙ\left[T\gt Z _ {\alpha} \mid \theta _ {0}\right]=1-\Phi\left(Z _ {1-\alpha}\right)=\alpha .
$$

We find that the likelihood ratio test of simple hypotheses for the normal model with known variance is identical to a t-test with known variance.

**Note (printed slip).** The null rejection probability prints ℙ[T > Zα &#124; θ₀] on the left; read ℙ[T > Z₁₋α &#124; θ₀], matching b = Z₁₋α and 1 − Φ(Z₁₋α) on the right.

**Note (addendum).** Mathematical completion: Requires ${\sigma \gt 0}$ and $\theta _ {1} \gt \theta _ {0}$. Expanding $(X _ {i} - \theta _ {0})^{2} - (X _ {i} - \theta _ {1})^{2} = 2X _ {i}(\theta _ {1} - \theta _ {0}) + \theta _ {0}^{2} - \theta _ {1}^{2}$ and substituting $\bar{X} _ {n} = \theta _ {0} + (\sigma/\sqrt{n})T$ with $\theta _ {0}^{2} - \theta _ {1}^{2} = -(\theta _ {1} - \theta _ {0})(\theta _ {1} + \theta _ {0})$ yields the exact affine identity $\mathrm{LR} _ {n} = \frac{2\sqrt{n}(\theta _ {1} - \theta _ {0})}{\sigma}T - \frac{n(\theta _ {1} - \theta _ {0})^{2}}{\sigma^{2}}$. Because $\theta _ {1} - \theta _ {0} \gt 0$ and ${\sigma \gt 0}$, the slope $\frac{2\sqrt{n}(\theta _ {1} - \theta _ {0})}{\sigma}$ is strictly positive, so $\mathrm{LR} _ {n} \gt c \iff T \gt b := \frac{\sigma c}{2\sqrt{n}(\theta _ {1} - \theta _ {0})} + \frac{\sqrt{n}(\theta _ {1} - \theta _ {0})}{2\sigma}$, and choosing $b = Z _ {1-\alpha}$ corresponds to $c = \frac{2\sqrt{n}(\theta _ {1} - \theta _ {0})}{\sigma}Z _ {1-\alpha} - \frac{n(\theta _ {1} - \theta _ {0})^{2}}{\sigma^{2}}$ (if instead $\theta _ {1} \lt \theta _ {0}$, the negative slope reverses the inequality to $T \lt b = Z _ {\alpha}$).

**Note.** Section 13.10 Likelihood Ratio Test for Simple Hypotheses. Source passage: Ch_13/Ch_13.md, lines 419-447; manuscript p. 285-286.

---

### Example (13.12 exponential likelihood ratio)

**Depends on:** Definition (13.12 two-sided likelihood ratio test)

**Statement.**
To illustrate, Figure 13.10 displays an exponential log-likelihood function along with a hypothesized value $\theta _ {0}$ and the MLE $\widehat{\theta}$. The likelihood ratio statistic is twice the difference between the log-likelihood function at the two values. The likelihood ratio test rejects the null hypothesis if this difference is sufficiently large.

*[Figure 13.10: image not reproduced; see manuscript p. 287.]*

Figure 13.10: Likelihood Ratio

**Note (printed slip).** Figure 13.10 labels the vertical difference between log-likelihoods LRₙ. The statistic defined in the adjacent text is twice that difference.

**Note (addendum).** Mathematical completion: Under `Definition (3.9 exponential distribution)` ($f(x \mid \theta) = \theta^{-1}\exp(-x/\theta)$ for $x \ge 0$, ${\theta \gt 0}$), on the probability-one event $\lbrace\bar{X} _ {n} \gt 0\rbrace$ we have $\ell _ {n}(\theta) = -n\log \theta - n\bar{X} _ {n}/\theta$ with derivative $\ell _ {n}^{\prime}(\theta) = n(\bar{X} _ {n} - \theta)/\theta^{2}$ (strictly positive on $(0, \bar{X} _ {n})$ and strictly negative on $(\bar{X} _ {n}, \infty){}$), so $\widehat{\theta} = \bar{X} _ {n}$ is the unique global maximizer on $(0, \infty)$ and $\mathrm{LR} _ {n} = 2(\ell _ {n}(\bar{X} _ {n}) - \ell _ {n}(\theta _ {0})) = 2n(\bar{X} _ {n}/\theta _ {0} - 1 - \log(\bar{X} _ {n}/\theta _ {0})) \ge 0$ (strictly positive for $\bar{X} _ {n} \ne \theta _ {0}$ since $\log u \lt u - 1$ for $u \gt 0$, $u \ne 1$).

**Note.** Section 13.12 Likelihood Ratio Test Against Composite Alternatives. Source passage: Ch_13/Ch_13.md, lines 502-506; manuscript p. 287.

---

### Example (13.12 uniformly most powerful normal test)

**Depends on:** Example (13.10 normal mean known variance), Theorem 13.5, Result (13.11 most powerful normal mean test)

**Statement.**
**Example**: $X \sim \mathrm{\nobreakspace N}\left(\theta, \sigma^{2}\right)$ with $\sigma^{2}$ known. We found before that the LR test of $ℍ _ {0}: \theta=\theta _ {0}$ against $ℍ _ {1}: \theta=\theta _ {1}\gt\theta _ {0}$ rejects for $T\gt Z _ {1-\alpha}$ where $T=\sqrt{n}\left(\bar{X} _ {n}-\theta _ {0}\right) / \sigma$. This does not depend on the specific alternative $\theta _ {1}$. Thus this t-ratio is also the test against the one-sided alternative $ℍ _ {1}: \theta\gt\theta _ {0}$. Furthermore, the Neyman-Pearson Lemma showed that this test is the most powerful test against $ℍ _ {1}: \theta=\theta _ {1}$ for every $\theta _ {1}\gt\theta _ {0}$. This means that the t-ratio test is the uniformly most powerful test against the one-sided alternative $ℍ _ {1}: \theta\gt\theta _ {0}$.

**Note (addendum).** Mathematical completion: Formally, a test $\phi^{\ast}$ is **uniformly most powerful (UMP)** of level $\alpha \in (0, 1)$ for $\Theta _ {0}$ against $\Theta _ {1}$ if $\sup _ {\theta \in \Theta _ {0}} 𝔼 _ {\theta}[\phi^{\ast}] \le \alpha$ and $𝔼 _ {\theta _ {1}}[\phi^{\ast}] \ge 𝔼 _ {\theta _ {1}}[\phi]$ simultaneously for every $\theta _ {1} \in \Theta _ {1}$ and every measurable test $\phi : 𝒳^{n} \to [0, 1]$ satisfying $\sup _ {\theta \in \Theta _ {0}} 𝔼 _ {\theta}[\phi] \le \alpha$ (van der Vaart (1998, Proposition 15.2)). For ${\sigma \gt 0}$ known, $\phi^{\ast}(X) = \mathbb{1}\lbrace T \gt Z _ {1-\alpha}\rbrace$ is UMP not only for the simple null $\Theta _ {0} = \lbrace\theta _ {0}\rbrace$ against $\Theta _ {1} = (\theta _ {0}, \infty)$, but also for the composite one-sided null $\Theta _ {0} = (-\infty, \theta _ {0}]$: since $\theta \mapsto 𝔼 _ {\theta}[\phi^{\ast}] = 1 - \Phi(Z _ {1-\alpha} - \sqrt{n}(\theta - \theta _ {0})/\sigma)$ is nondecreasing, $\sup _ {\theta \le \theta _ {0}} 𝔼 _ {\theta}[\phi^{\ast}] = 𝔼 _ {\theta _ {0}}[\phi^{\ast}] = \alpha$, and any test with $\sup _ {\theta \le \theta _ {0}} 𝔼 _ {\theta}[\phi] \le \alpha$ satisfies $𝔼 _ {\theta _ {0}}[\phi] \le \alpha$ and is therefore dominated by $\phi^{\ast}$ at every $\theta _ {1} \gt \theta _ {0}$ by `Theorem 13.5` (more generally, by the Karlin-Rubin theorem in Lehmann and Romano (2005, Theorem 3.4.1), upper-tail tests in $T(X)$ are UMP one-sided in any one-parameter family with monotone likelihood ratio in $T(X)$, and attain the local asymptotic normal power envelope in van der Vaart (1998, Theorem 15.4)). By contrast, **no** UMP $\text{level-}\alpha$ test exists against the two-sided alternative $ℍ _ {1} : \theta \ne \theta _ {0}$, because a.e. uniqueness in `Theorem 13.5` forces any test achieving maximal power at $\theta _ {1} \gt \theta _ {0}$ to equal $\mathbb{1}\lbrace T \gt Z _ {1-\alpha}\rbrace$ a.e., whereas maximal power at $\theta _ {2} \lt \theta _ {0}$ forces $\mathbb{1}\lbrace T \lt Z _ {\alpha}\rbrace$ a.e., which disagree on a set of positive Lebesgue measure.

**Note.** Section 13.12 Likelihood Ratio Test Against Composite Alternatives. Source passage: Ch_13/Ch_13.md, lines 529-529; manuscript p. 288.

**Note (references).** (1) Lehmann, Erich L. and Joseph P. Romano (2005): *Testing Statistical Hypotheses*, Third Edition, Springer. · [DOI 10.1007/0-387-27605-X](https://doi.org/10.1007/0-387-27605-X) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Example (13.15 p-values near a threshold)

**Depends on:** Result (13.15 p-value rejection rule)

**Statement.**
Reporting p-values also allows inference to be continuous rather than discrete. Suppose that based on a 5\% level you find that one statistic "Rejects" and another statistic "Accepts". At first reading that seems clear. But then on further examination you find that the first statistic has the p-value 0.049 and the second statistic has the p-value 0.051. These are essentially the same. The fact that one crosses the 0.05 boundary and the other does not is partly an artifact of the 0.05 boundary. If you had selected $\alpha=0.052$ both would would be "significant". If you had selected $\alpha=0.048$ neither would be. It seems more sensible to treat these two results identically. Both are (essentially) 0.05, both are suggestive of a statistically significant effect, but neither is strongly persuasive. Looking at the p-value we are led to treat the two statistics symmetrically rather than differently.

**Note (addendum).** Mathematical completion: Mathematically, when $G _ {0}$ has a bounded density $g _ {0}$ (e.g., $\Vert\phi\Vert _ {\infty} = (2\pi)^{-1/2}$ for $\mathrm{N}(0, 1){}$), the p-value mapping $t \mapsto p(t) = 1 - G _ {0}(t)$ is globally Lipschitz continuous ($\vert p(t _ {1}) - p(t _ {2})\vert \le \Vert g _ {0}\Vert _ {\infty}\vert t _ {1} - t _ {2}\vert$), whereas the binary test indicator $t \mapsto \mathbb{1}\lbrace t \gt G _ {0}^{-1}(1 - \alpha)\rbrace$ has a unit jump discontinuity at the arbitrary cutoff $c = G _ {0}^{-1}(1 - \alpha)$ (compare `hansen_2022_econometrics :: Example (9.7 marriage wage t-statistics)`).

**Note.** Section 13.15 P-Value. Source passage: Ch_13/Ch_13.md, lines 604-604; manuscript p. 290.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Example (13.15 marginal significance value)

**Depends on:** Result (13.15 p-value rejection rule)

**Statement.**
A p-value can be interpreted as the "marginal significance value". That is, it tells you how small $\alpha$ would need to be in order to reject the null hypothesis. Suppose, for example, that $p=0.11$. This tells you that if $\alpha=0.12$ you would have "rejected" the null hypothesis, but not if $\alpha=0.10$. On the other hand, suppose that $p=0.005$. This tells you that you would have rejected the null for $\alpha$ as small as 0.006. Thus the p-value can be interpreted as the "degree of evidence" against the null hypothesis. The smaller the p-value, the stronger the evidence.

**Note (addendum).** Mathematical completion: Formally, given any nested family of $\text{level-}\alpha$ rejection regions $\lbrace R(\alpha) : \alpha \in (0, 1)\rbrace$ ($R(\alpha _ {1}) \subseteq R(\alpha _ {2})$ for $\alpha _ {1} \le \alpha _ {2}$ and $\sup _ {F _ {0} \in ℱ _ {0}} P _ {F _ {0}}^{\otimes n}(R(\alpha)) \le \alpha$; Lehmann and Romano (2005, Problem 3.9)), the marginal significance level is the variational functional $\widehat{p}(X) := \inf\lbrace\alpha \in (0, 1) : X \in R(\alpha)\rbrace$ ($\inf \emptyset := 1$). Nesting implies $\lbrace\widehat{p}(X) \lt \alpha\rbrace \subseteq R(\alpha) \subseteq \lbrace\widehat{p}(X) \le \alpha\rbrace$, and for every $u \in (0, 1)$, $\lbrace\widehat{p}(X) \le u\rbrace = \bigcap _ {m=1}^{\infty} R(\min\lbrace u + 1/m, 1\rbrace)$ yields uniform super-uniformity $\sup _ {F _ {0} \in ℱ _ {0}} P _ {F _ {0}}^{\otimes n}(\lbrace\widehat{p}(X) \le u\rbrace) \le \inf _ {m \ge 1} \min\lbrace u + 1/m, 1\rbrace = u$.

**Note.** Section 13.15 P-Value. Source passage: Ch_13/Ch_13.md, lines 606-606; manuscript p. 290.

**Note (references).** (1) Lehmann, Erich L. and Joseph P. Romano (2005): *Testing Statistical Hypotheses*, Third Edition, Springer. · [DOI 10.1007/0-387-27605-X](https://doi.org/10.1007/0-387-27605-X)

---

### Example (13.16 composite mean hypotheses)

**Depends on:** Definition 13.4

**Statement.**
A parametric example is the normal sampling model $X \sim \mathrm{\nobreakspace N}\left(\mu, \sigma^{2}\right)$. The null hypothesis $ℍ _ {0}: \mu=\mu _ {0}$ does not specify the variance $\sigma^{2}$, so the null is composite. A nonparametric example is $X \sim F$ with null hypothesis $ℍ _ {0}: 𝔼[X]=\mu _ {0}$. This null hypothesis does not restrict $F$ other than restricting its mean.

**Note.** Section 13.16 Composite Null Hypothesis. Source passage: Ch_13/Ch_13.md, lines 616-616; manuscript p. 290.

---

### Example (13.16 normal mean with unknown variance)

**Depends on:** Definition (13.16 likelihood ratio test for a composite null), Definition (13.8 t statistic for a mean), Theorem 13.2

**Statement.**
In some cases, however, we can obtain specific simplications and insight. The primary example is the normal sampling model $X \sim \mathrm{\nobreakspace N}\left(\mu, \sigma^{2}\right)$ under a test of $ℍ _ {0}: \mu=\mu _ {0}$ against $ℍ _ {1}: \mu \neq \mu _ {0}$. The log-likelihood function is

$$
    \ell _ {n}(\beta)=-\frac{n}{2} \log \left(2 \pi \sigma^{2}\right)-\frac{1}{2 \sigma^{2}} \sum _ {i=1}^{n}\left(X _ {i}-\mu\right)^{2} .
$$

The unconstrained MLE is $\widehat{\beta}=\left(\bar{X} _ {n}, \widehat{\sigma}^{2}\right)$ with maximized log-likelihood

$$
    \ell _ {n}(\widehat{\beta})=-\frac{n}{2} \log (2 \pi)-\frac{n}{2} \log \left(\widehat{\sigma}^{2}\right)-\frac{n}{2} .
$$

The constrained estimator sets $\mu=\mu _ {0}$ and then maximizes the likelihood over $\sigma^{2}$ alone. This yields $\widetilde{\beta}=\left(\mu _ {0}, \widetilde{\sigma}^{2}\right)$ where

$$
    \tilde{\sigma}^{2}=\frac{1}{n} \sum _ {i=1}^{n}\left(X _ {i}-\mu _ {0}\right)^{2} .
$$

The maximized log-likelihood is

$$
    \ell _ {n}(\widetilde{\beta})=-\frac{n}{2} \log (2 \pi)-\frac{n}{2} \log \left(\widetilde{\sigma}^{2}\right)-\frac{n}{2} .
$$

The likelihood ratio statistic is

$$
    \begin{aligned}
    \mathrm{LR} _ {n} & =2\left(\ell _ {n}(\widehat{\beta})-\ell _ {n}(\widetilde{\beta})\right) \cr
    & =-n \log \left(\widehat{\sigma}^{2}\right)+n \log \left(\widetilde{\sigma}^{2}\right) \cr
    & =n \log \left(\frac{\widetilde{\sigma}^{2}}{\widehat{\sigma}^{2}}\right) .
    \end{aligned}
$$

The test rejects if $\mathrm{LR} _ {n}\gt c$ which is the same as

$$
    n\left(\frac{\widetilde{\sigma}^{2}-\widehat{\sigma}^{2}}{\widehat{\sigma}^{2}}\right)\gt b^{2}
$$

for some $b^{2}$. We can write

$$
    n\left(\frac{\widetilde{\sigma}^{2}-\widehat{\sigma}^{2}}{\widehat{\sigma}^{2}}\right)=\frac{\sum _ {i=1}^{n}\left(X _ {i}-\mu _ {0}\right)^{2}-\sum _ {i=1}^{n}\left(X _ {i}-\bar{X} _ {n}\right)^{2}}{\widehat{\sigma}^{2}}=\frac{n\left(\bar{X} _ {n}-\mu _ {0}\right)^{2}}{\widehat{\sigma}^{2}}=T^{2}
$$

where

$$
    T=\frac{\bar{X} _ {n}-\mu _ {0}}{\sqrt{\widehat{\sigma}^{2} / n}}
$$

is the t-ratio for the sample mean centered at the hypothesized value. Rejection if $T^{2}\gt b^{2}$ is the same as rejection if $\vert T\vert\gt b$. To summarize, we have shown that the LR test is equivalent to the absolute t-ratio.

Since the t-ratio has an exact student t distribution with $n-1$ degrees of freedom, we deduce that the probability of a Type I error is

$$
    ℙ\left[\vert T\vert\gt b \mid \mu _ {0}\right]=2 ℙ\left[t _ {n-1}\gt b\right]=2\left(1-G _ {n-1}(b)\right)
$$

where $G _ {n-1}(x)$ is the student t distribution function. To achieve a test of size $\alpha$ we set

$$
    2\left(1-G _ {n-1}(b)\right)=\alpha
$$

or

$$
    G _ {n-1}(b)=1-\alpha / 2 .
$$

This means that $b$ equals the $1-\alpha / 2$ quantile of the $t _ {n-1}$ distribution.

**Note (addendum).** The example uses the maximum-likelihood variance with divisor n in T and then assigns T a Student t distribution with n − 1 degrees of freedom. With this denominator T has the distribution of a Student t variable multiplied by √(n/(n − 1)).

**Note (addendum).** Mathematical completion: Well-posedness requires $n \ge 2$ and $\sigma^{2} \gt 0$ (if $n = 1$, $\widehat{\sigma}^{2} = 0$ identically so $\ell _ {1}(\bar{X} _ {1}, \sigma^{2}) \to +\infty$ as $\sigma^{2} \downarrow 0$ and $\widetilde{\sigma}^{2}/\widehat{\sigma}^{2}$ divides by zero; for $n \ge 2$ and $\sigma^{2} \gt 0$, $0 \lt \widehat{\sigma}^{2} \le \widetilde{\sigma}^{2}$ holds with probability ${1}$). To verify global maximization on $ℝ \times (0, \infty)$, note $\sum _ {i=1}^{n}(X _ {i} - \mu)^{2} = n\widehat{\sigma}^{2} + n(\bar{X} _ {n} - \mu)^{2} \ge n\widehat{\sigma}^{2}$ (strict unless $\mu = \bar{X} _ {n}$), and for any $S \gt 0$ the profile function $g(v) := -\frac{n}{2}\log(2\pi v) - \frac{nS}{2v}$ on $(0, \infty)$ has derivative $g^{\prime}(v) = \frac{n}{2v^{2}}(S - v)$, strictly positive on $(0, S)$ and strictly negative on $(S, \infty)$, proving $v = \widehat{\sigma}^{2}$ and $v = \widetilde{\sigma}^{2}$ uniquely maximize the unconstrained and constrained log-likelihoods (compare `hansen_2022_econometrics :: Result (5.13 normal regression log-likelihood ratio)`). Furthermore, writing $W _ {\mathrm{ML}} := T^{2} = n(\bar{X} _ {n} - \mu _ {0})^{2}/\widehat{\sigma}^{2}$ for the MLE Wald statistic and $\mathrm{LM} _ {n} := n(\bar{X} _ {n} - \mu _ {0})^{2}/\widetilde{\sigma}^{2} = W _ {\mathrm{ML}}/(1 + W _ {\mathrm{ML}}/n)$ for the expected-information score statistic at $\widetilde{\beta}$ (`hansen_2022_econometrics :: Result (9.16 score and F test equivalence)`), $\widetilde{\sigma}^{2}/\widehat{\sigma}^{2} = 1 + W _ {\mathrm{ML}}/n$ gives $\mathrm{LR} _ {n} = n\log(1 + W _ {\mathrm{ML}}/n)$ with the exact **deterministic finite-sample inequality** $\mathrm{LM} _ {n} \le \mathrm{LR} _ {n} \le W _ {\mathrm{ML}}$ (since $\frac{u}{1+u} \le \log(1+u) \le u$ for all $u \ge 0$, strict for $\bar{X} _ {n} \ne \mu _ {0}$), and strict monotonicity of $u \mapsto n\log(1 + u)$ on $[0, \infty)$ gives $\mathrm{LR} _ {n} \gt c \iff T^{2} \gt b^{2}$ with $b = \sqrt{n(e^{c/n} - 1)}$ for any $c \ge 0$.

**Note.** Section 13.16 Composite Null Hypothesis. Source passage: Ch_13/Ch_13.md, lines 646-718; manuscript p. 291-292.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
