[Probability and Statistics: records](../README.md) / [`ch13`](README.md)

### Procedure (13.5 one-sided test)

**Depends on:** Definition (13.5 classical approach), Definition 13.8, Definition (13.4 null sampling distribution), Definition (13.3 test statistic and critical value), Result (13.5 one-sided power and size)

**Statement.**
Let's describe how the classical approach works for a one-sided test. You first select the significance level $\alpha$. Following convention we will illustrate with $\alpha=0.05$. Second, you select a test statistic $T$ and determine its null sampling distribution $G _ {0}$. For example, if $T$ is a sample mean from a normal population it has the null sampling distribution $G _ {0}(x)=\Phi(x / \sigma)$ for some $\sigma$. Third, you select the critical value $c$ so that the size of the test is smaller than the signficance level

$$
    1-G _ {0}(c) \leq \alpha . \qquad (13.3)
$$

Since $G _ {0}$ is monotonically increasing we can invert the function. The inverse $G _ {0}^{-1}$ of a distribution is its quantile function. We can write the solution to (13.3) as

$$
    c=G _ {0}^{-1}(1-\alpha) . \qquad (13.4)
$$

This is the $1-\alpha$ quantile of the null sampling distribution. For example, when $G _ {0}(x)=\Phi(x / \sigma)$ the critical value (13.4) equals $c=\sigma Z _ {1-\alpha}$ where $Z _ {1-\alpha}$ is is the $1-\alpha$ quantile of N(0,1), e.g. $Z _ {.95}=1.645$. Fourth, you calculate the statistic $T$ on the dataset. Finally, you accept $ℍ _ {0}$ if $T \leq c$ and reject $ℍ _ {0}$ if $T\gt c$. This approach yields a test with size equal to $\alpha$ as desired.

**Note (addendum).** Mathematical completion: For a general right-continuous nondecreasing null CDF $G _ {0}$, the quantile function in (13.4) must be defined as the **generalized inverse** $G _ {0}^{-1}(u) := \inf\lbrace x \in ℝ : G _ {0}(x) \ge u\rbrace$ for $u \in (0, 1)$ (`Definition (2.9 quantiles and percentiles)`; van der Vaart (1998, Lemma 21.1)). By right-continuity of $G _ {0}$, the exact Galois switching equivalence $G _ {0}(c) \ge 1 - \alpha \iff c \ge G _ {0}^{-1}(1 - \alpha)$ holds for all $c \in ℝ$ and $\alpha \in (0, 1)$ (van der Vaart (1998, Lemma 21.1)), so $c = G _ {0}^{-1}(1 - \alpha)$ is always the smallest critical value satisfying the $\text{level-}\alpha$ constraint $1 - G _ {0}(c) \le \alpha$ in (13.3); however, exact equality $1 - G _ {0}(c) = \alpha$ holds if and only if $1 - \alpha \in G _ {0}(ℝ)$ (`Theorem 13.1`). In the illustrating normal example $G _ {0}(x) = \Phi(x/\sigma)$, $\mu _ {0} = 0$ is assumed and ${\sigma \gt 0}$ denotes the null standard deviation of $T$ (e.g., $\sigma _ {X}/\sqrt{n}$ for an i.i.d. sample mean, with $Z _ {0.95} = \Phi^{-1}(0.95) \approx 1.64485$).

**Note.** Section 13.5 One-Sided Tests. Source passage: Ch_13/Ch_13.md, lines 174-186; manuscript p. 278-279.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)
