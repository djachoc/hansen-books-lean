[Probability and Statistics: records](../README.md) / [`ch13`](README.md)

### Theorem 13.1

**Depends on:** Procedure (13.5 one-sided test), Definition 13.6, Result (13.5 one-sided power and size)

**Regime.** Random sample, upper-tail rejection rule with critical value given by the null quantile, no moment condition.

**Delivers.** Exact size at the selected significance level.

**Statement.**
**Theorem 13.1** If $c=G _ {0}^{-1}(1-\alpha)$ the size of a hypothesis test equals the significance level $\alpha$.

$$
    ℙ\left[\text { Reject } ℍ _ {0} \mid F _ {0}\right]=\alpha .
$$

**Proof.**
Let's describe how the classical approach works for a one-sided test. You first select the significance level $\alpha$. Following convention we will illustrate with $\alpha=0.05$. Second, you select a test statistic $T$ and determine its null sampling distribution $G _ {0}$. For example, if $T$ is a sample mean from a normal population it has the null sampling distribution $G _ {0}(x)=\Phi(x / \sigma)$ for some $\sigma$. Third, you select the critical value $c$ so that the size of the test is smaller than the signficance level

$$
    1-G _ {0}(c) \leq \alpha . \qquad (13.3)
$$

Since $G _ {0}$ is monotonically increasing we can invert the function. The inverse $G _ {0}^{-1}$ of a distribution is its quantile function. We can write the solution to (13.3) as

$$
    c=G _ {0}^{-1}(1-\alpha) . \qquad (13.4)
$$

This is the $1-\alpha$ quantile of the null sampling distribution. For example, when $G _ {0}(x)=\Phi(x / \sigma)$ the critical value (13.4) equals $c=\sigma Z _ {1-\alpha}$ where $Z _ {1-\alpha}$ is is the $1-\alpha$ quantile of N(0,1), e.g. $Z _ {.95}=1.645$. Fourth, you calculate the statistic $T$ on the dataset. Finally, you accept $ℍ _ {0}$ if $T \leq c$ and reject $ℍ _ {0}$ if $T\gt c$. This approach yields a test with size equal to $\alpha$ as desired.

**Note (addendum).** Mathematical completion: For a fixed $\alpha \in (0, 1)$ and a unique null CDF $G _ {0}$ (simple $ℍ _ {0}$ or pivotal $T$), setting $c = G _ {0}^{-1}(1 - \alpha) := \inf\lbrace x \in ℝ : G _ {0}(x) \ge 1 - \alpha\rbrace$ guarantees level control $ℙ[T \gt c \mid F _ {0}] = 1 - G _ {0}(c) \le \alpha$ unconditionally, and yields **exact size $\alpha$ if and only if $1 - \alpha \in G _ {0}(ℝ)$**—hence for **all** $\alpha \in (0, 1)$ **if and only if $G _ {0}$ is continuous on $ℝ$** (van der Vaart (1998, Lemma 21.1)). *Proof*: Since $\lim _ {x \to -\infty} G _ {0}(x) = 0 \lt 1 - \alpha \lt 1 = \lim _ {x \to +\infty} G _ {0}(x)$, $c \in ℝ$ is finite and right-continuity gives $G _ {0}(c) \ge 1 - \alpha$, while $G _ {0}(x) \lt 1 - \alpha$ for all $x \lt c$ gives $G _ {0}(c-) = \lim _ {x \uparrow c} G _ {0}(x) \le 1 - \alpha$. If $G _ {0}$ is continuous at $c$, $G _ {0}(c-) = G _ {0}(c)$ forces $G _ {0}(c) = 1 - \alpha$ and $ℙ[T \gt c \mid F _ {0}] = \alpha$; conversely, if $G _ {0}$ has a jump at $x _ {0}$ with $G _ {0}(x _ {0}-) \lt G _ {0}(x _ {0})$, then for every $\alpha \in (1 - G _ {0}(x _ {0}), 1 - G _ {0}(x _ {0}-))$ we have $c = G _ {0}^{-1}(1 - \alpha) = x _ {0}$ and $ℙ[T \gt c \mid F _ {0}] = 1 - G _ {0}(x _ {0}) \lt \alpha$ (e.g., for $T \sim \mathrm{Bernoulli}(0.5)$ and $\alpha = 0.05$, $c = G _ {0}^{-1}(0.95) = 1$ gives $ℙ[T \gt 1 \mid F _ {0}] = 0 \lt 0.05$; achieving exact size $\alpha$ requires the boundary-randomized test $\psi(X) = \mathbb{1}\lbrace T \gt c\rbrace + \gamma\mathbb{1}\lbrace T = c\rbrace$ with $\gamma = (G _ {0}(c) - (1 - \alpha))/(G _ {0}(c) - G _ {0}(c-)) \in (0, 1){}$).

**Note.** The preceding five-step construction gives the argument by inverting the upper-tail size constraint. Section 13.5 One-Sided Tests. Source passage: Ch_13/Ch_13.md, lines 188-192; proof lines 174-186; manuscript p. 279.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch13/SizePowerAndExactT.lean#L109-L154). Also: [`theorem_13_1_randomized`](../../../lean/Hansen_PSE/Ch13/SizePowerAndExactT.lean#L156-L207)
