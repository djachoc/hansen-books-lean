[Econometrics: records](../README.md) / [`ch09`](README.md)

### Procedure (9.7 asymptotic hypothesis testing)

**Depends on:** Definition (9.2 test statistic and critical value), Definition (9.3 significance level and asymptotic critical value), Definition (9.7 asymptotic p-value)

**Statement.**
We now summarize the main features of hypothesis testing.

1. Select a significance level $\alpha$.
2. Select a test statistic $T$ with asymptotic distribution $T \underset{d}{\longrightarrow} \xi$ under $ℍ _ {0}$.
3. Set the asymptotic critical value $c$ so that $1-G(c)=\alpha$, where $G$ is the distribution function of $\xi$.
4. Calculate the asymptotic p-value $p=1-G(T)$.
5. Reject $ℍ _ {0}$ if $T\gt c$, or equivalently $p\lt\alpha$.
6. Accept $ℍ _ {0}$ if $T \leq c$, or equivalently $p \geq \alpha$.
7. Report $p$ to summarize the evidence concerning $ℍ _ {0}$ versus $ℍ _ {1}$.

**Note (addendum).** Mathematical completion: Steps 3–6 are jointly well-posed and equivalent when $\alpha \in (0, 1)$, $T$ is asymptotically pivotal under $ℍ _ {0}$ (`Definition (9.3 asymptotically pivotal statistic)`), and the limit CDF $G$ is continuous on $ℝ$ and strictly increasing on $\lbrace u \in ℝ : 0 \lt G(u) \lt 1\rbrace$ (satisfied by $Z \sim \mathrm{N}(0, 1)$ on $ℝ$, $\vert Z\vert$ on $(0, \infty)$, and $\chi _ {q}^{2}$ on $(0, \infty){}$): then $c = G^{-1}(1 - \alpha)$ uniquely solves $1 - G(c) = \alpha$, $\lbrace T \gt c\rbrace = \lbrace p \lt \alpha\rbrace$ holds identically, and $\lim _ {n \to \infty} ℙ _ {ℍ _ {0}}[p \lt \alpha] = \alpha$ by `Result (9.7 uniform null limit of the p-value)`.

**Note.** Section 9.7 P-Values. Source passage: Ch_09/Ch_09.md, lines 216-224; manuscript p. 228.
