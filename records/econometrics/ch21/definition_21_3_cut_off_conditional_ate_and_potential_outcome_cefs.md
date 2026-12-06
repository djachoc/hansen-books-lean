[Econometrics: records](../README.md) / [`ch21`](README.md)

### Definition (21.3 cut-off conditional ATE and potential outcome CEFs)

**Depends on:** Definition (21.2 sharp regression discontinuity design)

**Statement.**
Recall that $\theta$ is the random individual treatment effect and $\theta(x)=𝔼[\theta \mid X=x]$ is the conditional ATE. Set $\bar{\theta}=\theta(c)$, the conditional ATE for the subpopulation at the cut-off. This is the subpopulation affected at the margin by the decision to set the cut-off at $c$.

Let $m(x)=𝔼[Y \mid X=x], m _ {0}(x)=𝔼\left[Y _ {0} \mid X=x\right]$, and $m _ {1}(x)=𝔼\left[Y _ {1} \mid X=x\right]$. Note that $\theta(x)=m _ {1}(x)-$ $m _ {0}(x)$. Set $m(x+)=\lim _ {z \downarrow x} m(z)$ and $m(x-)=\lim _ {z \uparrow x} m(z)$.

**Note (addendum).** Mathematical completion: Under $𝔼\vert Y _ {0}\vert \lt \infty$ and $𝔼\vert Y _ {1}\vert \lt \infty$, the conditional expectations $m(X) = 𝔼[Y \mid X]$ and $m _ {d}(X) = 𝔼[Y _ {d} \mid X]$ ($d \in \lbrace0, 1\rbrace$) are defined measure-theoretically only up to $P _ {X}$-null sets. When $X$ has no atom at $c$ ($ℙ[X = c] = 0$), pointwise evaluation $\bar{\theta} = \theta(c) = m _ {1}(c) - m _ {0}(c)$ and the one-sided limits $m(c+) = \lim _ {z \downarrow c} m(z)$, $m(c-) = \lim _ {z \uparrow c} m(z)$ are invariant to $P _ {X}$-null modifications if and only if $c$ is a two-sided point of support of $P _ {X}$ in the sense that $ℙ[X \in (c - \delta, c)] \gt 0$ and $ℙ[X \in (c, c + \delta)] \gt 0$ for every ${\delta \gt 0}$ (for example, $X$ admits a Lebesgue density $f(x) \gt 0$ on $(c - \delta _ {0}, c) \cup (c, c + \delta _ {0})$ for some $\delta _ {0} \gt 0$), with $m _ {0}, m _ {1}$ denoting versions continuous at $c$ and $m$ denoting a version continuous on $(c - \delta _ {0}, c)$ and $(c, c + \delta _ {0})$.

**Note.** Section 21.3 Identification. Source passage: Ch_21/Ch_21.md, lines 32-32, 35-35; manuscript p. 747.
