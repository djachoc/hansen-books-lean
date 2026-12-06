[Probability and Statistics: records](../README.md) / [`examples_ch07`](README.md)

### Example (7.10 mapping a convergent sequence)

**Depends on:** Example (7.10 continuity at a point), Theorem 7.7

**Statement.**
We can again use the graphs of Figure 7.2 to illustrate the point. Supose that $Z _ {n} \xrightarrow[p]{ } c$ is displayed the $x$-axis and $Y _ {n}=h\left(Z _ {n}\right)$ on the $y$-axis. In panel (a) we see that for large $n, Z _ {n}$ is within $\delta$ of the plim $c$. Thus the map $Y _ {n}=h\left(Z _ {n}\right)$ is within $\epsilon$ of $h(c)$. Hence $Y _ {n} \xrightarrow[p]{ } h(c)$. In panel (b), however, this is not the case. While $Z _ {n}$ is within $\delta$ of the plim $c$, the discontinuity at $c$ means that $Y _ {n}$ is not within $\epsilon$ of $h(c)$. Hence $Y _ {n}$ does not converge in probability to $h(c)$.

**Note (addendum).** Mathematical completion: In panel (b), discontinuity of $h$ at $c$ alone does not force $Y _ {n} = h(Z _ {n})$ to fail to converge in probability to $h(c)$: if $h(x) = \mathbb{1}\lbrace x \ge c\rbrace$ (which is right-continuous at $c$ with a left jump as in panel (b)) and $Z _ {n} = c + 1 / n \to c$ (or $Z _ {n} \sim U[c, c + 1/n]$), then $Z _ {n} \xrightarrow{p} c$ and $Y _ {n} = 1 = h(c)$ identically, so $Y _ {n} \xrightarrow{p} h(c)$ still holds. For a left jump discontinuity where $\vert h(x) - h(c)\vert \gt \epsilon _ {0}$ on $[c - \delta _ {0}, c)$, $Y _ {n}$ fails to converge in probability to $h(c)$ if and only if $\limsup _ {n \to \infty} ℙ[Z _ {n} \in [c - \delta, c)] \gt 0$ for small $\delta \in (0, \delta _ {0}]$ (for instance when $Z _ {n} \sim \mathrm{N}(c, 1/n)$, where $ℙ[Z _ {n} \in [c - \delta, c)] \to 1 / 2$).

**Note.** Section 7.10 Continuous Mapping Theorem. Source passage: Ch_07/Ch_07.md, lines 308-308; manuscript p. 157.
