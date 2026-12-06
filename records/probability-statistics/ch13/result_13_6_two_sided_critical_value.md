[Probability and Statistics: records](../README.md) / [`ch13`](README.md)

### Result (13.6 two-sided critical value)

**Depends on:** Definition 13.5, Definition 13.6, Definition 13.8, Definition (13.4 null sampling distribution)

**Regime.** Random sample, two-sided rejection for an absolute statistic above a cutoff, null distribution symmetric about zero, no moment condition.

**Delivers.** The symmetric two-sided critical value as a null quantile.

**Statement.**
For a two-sided test the critical value $c$ is selected so that the size equals the significance level. Assuming $G _ {0}$ is symmetric about zero this is

$$
    2\left(1-G _ {0}(c)\right) \leq \alpha
$$

which has solution

$$
    c=G _ {0}^{-1}(1-\alpha / 2) .
$$

**Proof.**
Take the case of two-sided tests where the critical region is $\vert T\vert\gt c$. In this case the power function equals

$$
    \pi(F)=1-G(c \mid F)+G(-c \mid F) .
$$

The size is

$$
    \pi\left(F _ {0}\right)=1-G _ {0}(c)+G _ {0}(-c) .
$$

When the null sampling distribution is symmetric about zero (as in the case of the normal distribution) then the latter can be written as

$$
    \pi\left(F _ {0}\right)=2\left(1-G _ {0}(c)\right) .
$$

**Note (addendum).** Mathematical completion: Three regularity details are needed in the derivation and statement: (1) *Nonnegativity* $c \ge 0$: Only for $c \ge 0$ are $\lbrace T \gt c\rbrace$ and $\lbrace T \lt -c\rbrace$ disjoint; for $c \lt 0$, $\lbrace\vert T\vert \gt c\rbrace = ℝ$ has probability ${1}$ while $1 - G(c \mid F) + G(-c \mid F)$ can exceed ${1}$. Under symmetry about zero ($T \stackrel{d}{=} -T$ under $F _ {0}$), $ℙ[T \lt 0 \mid F _ {0}] = ℙ[T \gt 0 \mid F _ {0}] \le 1/2$, so for any $\alpha \in (0, 1)$ and every $x \lt 0$ we have $G _ {0}(x) \le ℙ[T \lt 0 \mid F _ {0}] \le 1/2 \lt 1 - \alpha/2$ and hence $c = G _ {0}^{-1}(1 - \alpha/2) := \inf\lbrace x \in ℝ : G _ {0}(x) \ge 1 - \alpha/2\rbrace \ge 0$ (van der Vaart (1998, Lemma 21.1)). (2) *Atom at* $-c$ *in the intermediate displays*: Because $ℙ[T \lt -c \mid F] = G((-c)- \mid F) = G(-c \mid F) - ℙ[T = -c \mid F]$, the first two displays $\pi(F) = 1 - G(c \mid F) + G(-c \mid F)$ and $\pi(F _ {0}) = 1 - G _ {0}(c) + G _ {0}(-c)$ require $ℙ[T = -c] = 0$ (e.g., if $T = 0$ a.s. under $F _ {0}$ and $c = 0$, $ℙ[\vert T\vert \gt 0] = 0$ whereas $1 - G _ {0}(0) + G _ {0}(0) = 1$). Nevertheless, for $c \ge 0$ and any $T$ symmetric about zero under $F _ {0}$, $ℙ[T \lt -c \mid F _ {0}] = ℙ[-T \lt -c \mid F _ {0}] = ℙ[T \gt c \mid F _ {0}] = 1 - G _ {0}(c)$ holds directly without continuity, so $\pi(F _ {0}) = 2(1 - G _ {0}(c))$ is always valid and $c = G _ {0}^{-1}(1 - \alpha/2)$ always yields level $\pi(F _ {0}) \le \alpha$. (3) *Exact size* $\alpha$: Achieving $\pi(F _ {0}) = \alpha$ requires $1 - \alpha/2 \in G _ {0}(ℝ)$, which holds for all $\alpha \in (0, 1)$ if and only if $G _ {0}$ is continuous on $[0, \infty)$.

**Note.** The preceding displays calculate the two tails of the power function and simplify the null probability using symmetry. Section 13.6 Two-Sided Tests. Source passage: Ch_13/Ch_13.md, lines 245-255; proof lines 227-243; manuscript p. 281.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch13/SizePowerAndExactT.lean#L217-L279). Also: [`result_13_6_two_sided_critical_value_iff`](../../../lean/Hansen_PSE/Ch13/SizePowerAndExactT.lean#L281-L302)
