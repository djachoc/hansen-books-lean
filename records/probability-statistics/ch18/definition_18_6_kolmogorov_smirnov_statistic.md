[Probability and Statistics: records](../README.md) / [`ch18`](README.md)

### Definition (18.6 Kolmogorov-Smirnov statistic)

**Depends on:** Definition (18.3 empirical distribution function), Definition (18.6 normalized empirical distribution function)

**Statement.**
For example, to test the hypothesis that the distribution $F(\theta)$ is a specific distribution we can reject for large values of the Kolmogorov-Smirnov statistic $\mathrm{KS} _ {n}=\max _ {\theta}\left\vert\nu _ {n}(\theta)\right\vert$. This is the largest discrepancy between the EDF and a null distribution $F(\theta)$.

**Referenced equations:**

$$
    \nu _ {n}(\theta)=\sqrt{n}\left(F _ {n}(\theta)-F(\theta)\right) . \qquad (18.5)
$$

**Note (addendum).** Mathematical completion: Even when $F$ is continuous, $\max _ {\theta \in ℝ}\vert\nu _ {n}(\theta)\vert$ can fail to exist because $F _ {n}$ is right-continuous with upward jumps rather than continuous: for $n = 1$, $F = \mathrm{Uniform}[0, 1]$, and realization $X _ {1} = 0.6$, $\vert\nu _ {1}(\theta)\vert = \theta$ on $[0, 0.6)$ and $\vert\nu _ {1}(\theta)\vert = 1 - \theta \le 0.4$ on $[0.6, 1]$, so $\sup _ {\theta \in ℝ}\vert\nu _ {1}(\theta)\vert = \lim _ {\theta \uparrow 0.6}\vert\nu _ {1}(\theta)\vert = 0.6$ is never attained. Defining $\mathrm{KS} _ {n} := \sup _ {\theta \in ℝ}\vert\nu _ {n}(\theta)\vert$ makes $\mathrm{KS} _ {n}$ well-defined and $(\Omega, ℱ)$-measurable for every $F$ (since right-continuity gives $\sup _ {\theta \in ℝ}\vert\nu _ {n}(\theta)\vert = \sup _ {q \in ℚ}\vert\nu _ {n}(q)\vert$), and when $F$ is continuous with order statistics $X _ {(1)} \le \dots \le X _ {(n)}$ it reduces to the finite maximum $\sqrt{n}\max _ {1 \le i \le n}\max(\vert i/n - F(X _ {(i)})\vert, \vert(i - 1)/n - F(X _ {(i)})\vert)$.

**Note.** In Theorem 18.9 the book writes $\sup _ {0 \leq \theta \leq 1}$ in place of $\max _ {\theta}$ for the limit functional; for a step function $F _ {n}$ and a discontinuous or continuous $F$, $\sup _ {\theta} \vert\nu _ {n}(\theta)\vert$ is the standard general definition when the maximum need not be attained. Section 18.6 Functional Central Limit Theory. Source passage: Ch_18/Ch_18.md, lines 211-211; manuscript p. 364.
