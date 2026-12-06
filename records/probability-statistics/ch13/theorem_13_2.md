[Probability and Statistics: records](../README.md) / [`ch13`](README.md)

### Theorem 13.2

**Depends on:** Definition (13.8 t statistic for a mean), Theorem 13.1, Result (13.6 two-sided critical value), Definition 13.8

**Regime.** i.i.d. normal observations with unknown variance, Student t statistic based on the sample variance.

**Delivers.** Exact size for the upper-tail, lower-tail and two-sided Student t tests for a mean.

**Statement.**
**Theorem 13.2** In the normal sampling model $X \sim \mathrm{\nobreakspace N}\left(\mu, \sigma^{2}\right)$:

1. The t test of $ℍ _ {0}: \mu=\mu _ {0}$ against $ℍ _ {1}: \mu\gt\mu _ {0}$ rejects if $T\gt q _ {1-\alpha}$ where $q _ {1-\alpha}$ is the $1-\alpha$ quantile of the $t _ {n-1}$ distribution.
2. The t test of $ℍ _ {0}: \mu=\mu _ {0}$ against $ℍ _ {1}: \mu\lt\mu _ {0}$ rejects if $T\lt q _ {\alpha}$.
3. The t test of $ℍ _ {0}: \mu=\mu _ {0}$ against $ℍ _ {1}: \mu \neq \mu _ {0}$ rejects if $\vert T\vert\gt q _ {1-\alpha / 2}$.

These tests have exact size $\alpha$.

**Proof.**
It is desirable to select the critical value to control the size. This requires that we know the null sampling distribution $G _ {0}(x)$ of the statistic $T$. This is possible for the normal sampling model. That is, when $X \sim \mathrm{\nobreakspace N}\left(\mu, \sigma^{2}\right)$ the exact distribution $G _ {0}(x)$ of $T$ is student t with $n-1$ degress of freedom.

Let's consider the test against $ℍ _ {1}: \mu\gt\mu _ {0}$. As described in the previous sections, for a given significance level $\alpha$ the goal is to find $c$ so that

$$
    1-G _ {0}(c) \leq \alpha
$$

which has the solution

$$
    c=G _ {0}^{-1}(1-\alpha)=q _ {1-\alpha},
$$

the $1-\alpha$ quantile of the student t distribution with $n-1$ degrees of freedom. Similarly, the test against $ℍ _ {1}: \mu\lt\mu _ {0}$ rejects if $T\lt q _ {\alpha}$.

Now consider a two-sided test. As previously described, the goal is to find $c$ so that

$$
    2\left(1-G _ {0}(c)\right) \leq \alpha
$$

which has the solution

$$
    c=G _ {0}^{-1}(1-\alpha / 2)=q _ {1-\alpha / 2} .
$$

The test rejects if $\vert T\vert\gt q _ {1-\alpha / 2}$. Equivalently, the test rejects if $T^{2}\gt q _ {1-\alpha / 2}^{2}$.

**Note (addendum).** Mathematical completion: Assume $(X _ {1}, \dots, X _ {n})$ are i.i.d. $\mathrm{N}(\mu, \sigma^{2})$ with $n \ge 2$, unknown $\sigma^{2} \in (0, \infty)$ (if $\sigma^{2} = 0$, $s^{2} = 0$ a.s. and $T = 0/0$ is undefined), and $\alpha \in (0, 1)$. Under any null distribution $\mathrm{N}(\mu _ {0}, \sigma^{2})$ ($\sigma^{2} \gt 0$), $s^{2} \gt 0$ a.s. and `Theorem 6.13` gives $T = \sqrt{n}(\bar{X} _ {n} - \mu _ {0})/s \sim t _ {n-1}$ (compare the normal linear regression generalization in `hansen_2022_econometrics :: Theorem 5.8`), whose law is independent of the nuisance parameter $\sigma^{2} \gt 0$; thus $T$ is **pivotal** and all three tests are **similar** with exact uniform size $\sup _ {\sigma^{2} \gt 0} ℙ _ {\mu _ {0}, \sigma^{2}}[\text{Reject}] = \alpha$ (`Definition 13.10`). Because the $t _ {n-1}$ density is continuous, strictly positive, and even on $ℝ$, its CDF $G _ {n-1}$ is continuous and strictly increasing with $G _ {n-1}(-x) = 1 - G _ {n-1}(x)$ and $q _ {\alpha} = -q _ {1-\alpha}$: (1) $ℙ _ {\mu _ {0}, \sigma^{2}}[T \gt q _ {1-\alpha}] = 1 - G _ {n-1}(q _ {1-\alpha}) = \alpha$ by `Theorem 13.1`; (2) continuity at $q _ {\alpha}$ gives $ℙ _ {\mu _ {0}, \sigma^{2}}[T \lt q _ {\alpha}] = G _ {n-1}(q _ {\alpha}-) = G _ {n-1}(q _ {\alpha}) = \alpha$; and (3) since $\alpha \in (0, 1)$ implies $q _ {1-\alpha/2} \gt 0$, `Result (13.6 two-sided critical value)` gives $ℙ _ {\mu _ {0}, \sigma^{2}}[\vert T\vert \gt q _ {1-\alpha/2}] = 2(1 - G _ {n-1}(q _ {1-\alpha/2})) = \alpha$. Under general $\mu \in ℝ$, $T \sim t _ {n-1}(\delta)$ (noncentral $t$ with $\delta = \sqrt{n}(\mu - \mu _ {0})/\sigma$), and in this two-parameter exponential family all three Student $t$-tests are **uniformly most powerful unbiased (UMPU)** (and UMP scale-invariant) of level $\alpha$ (Lehmann and Romano (2005, Theorem 5.1.1); van der Vaart (1998, Example 15.8)).

**Note.** The preceding discussion gives the Student null law and inverts its one-sided and two-sided tail probabilities. Section 13.8 t Test with Normal Sampling. Source passage: Ch_13/Ch_13.md, lines 327-333; proof lines 297-325; manuscript p. 283.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Lehmann, Erich L. and Joseph P. Romano (2005): *Testing Statistical Hypotheses*, Third Edition, Springer. · [DOI 10.1007/0-387-27605-X](https://doi.org/10.1007/0-387-27605-X) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch13/SizePowerAndExactT.lean#L320-L373). Also: [`theorem_13_2_similar`](../../../lean/Hansen_PSE/Ch13/SizePowerAndExactT.lean#L375-L409)
