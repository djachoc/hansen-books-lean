[Probability and Statistics: records](../README.md) / [`ch13`](README.md)

### Result (13.5 one-sided power and size)

**Depends on:** Definition 13.5, Definition 13.6, Definition 13.7, Definition (13.4 null sampling distribution)

**Regime.** Upper-tail test with rejection rule T > c and sampling distribution G under F. No moment condition.

**Delivers.** One-sided power and size as upper-tail probabilities and their trade-off as the critical value varies.

**Statement.**
Let's focus on one-sided tests with rejection region $T\gt c$. In this case the power function has the simple expression

$$
    \pi(F)=1-G(c \mid F) \qquad (13.2)
$$

and the size of the test is the power function evaluated at the null distribution $F _ {0}$. This is

$$
    \pi\left(F _ {0}\right)=1-G _ {0}(c) .
$$

Thus the choice of $c$ induces a trade-off between the two error types. Decreasing the probability of one error necessarily increases the other.

**Proof.**
Since any distribution function is monotonically increasing, the expression (13.2) shows that the power function is monotonically decreasing in the critical value $c$. This means that the probability of Type I error is monotonically decreasing in $c$ and the probability of Type II error is monotonically increasing in $c$ (the latter since the probability of Type II error is one minus the power function).

**Note (addendum).** Mathematical completion: Because $\lbrace T \gt c\rbrace = \lbrace T \le c\rbrace^{c}$, the identities $\pi(F) = 1 - G(c \mid F)$ and $\pi(F _ {0}) = 1 - G _ {0}(c)$ hold exactly for every (continuous, discrete, or mixed) CDF without continuity assumptions. However, a general CDF is **nondecreasing** (weakly increasing), not strictly increasing on intervals of zero probability mass: thus $c \mapsto \pi(F _ {0}) = 1 - G _ {0}(c)$ is nonincreasing and $c \mapsto 1 - \pi(F) = G(c \mid F)$ is nondecreasing, while the strict trade-off claim ("Decreasing the probability of one error necessarily increases the other") holds if and only if every interval carrying positive $G _ {0}$-mass also carries positive $G(\cdot \mid F)$-mass and vice versa (e.g., when $G _ {0}$ and $G(\cdot \mid F)$ are both strictly increasing on all of $ℝ$, as for normal or Student $t$ sampling distributions; strict increase on a common open interval alone is not enough, as the following counterexample shows with the common interval $(1, 2){}$). Counterexample without common support density: if $T \sim \mathrm{Uniform}(0, 2)$ under $F _ {0}$ and $T \sim \mathrm{Uniform}(1, 2)$ under $F _ {1}$, raising $c$ from ${0.5}$ to ${1}$ strictly decreases Type I error from ${0.75}$ to ${0.50}$ while Type II error $G(c \mid F _ {1}) = 0$ stays zero.

**Note.** Immediately after the displays the book uses monotonicity of the distribution function to compare the two error probabilities as c varies. Section 13.5 One-Sided Tests. Source passage: Ch_13/Ch_13.md, lines 149-159, 162-162; proof lines 161-161; manuscript p. 277.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch13/SizePowerAndExactT.lean#L73-L92)
