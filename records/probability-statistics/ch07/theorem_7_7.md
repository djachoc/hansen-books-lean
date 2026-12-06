[Probability and Statistics: records](../README.md) / [`ch07`](README.md)

### Theorem 7.7

**Depends on:** Definition 7.2, Definition 7.4

**Regime.** Convergence in probability to a constant, transformation continuous at that constant, no moment condition.

**Delivers.** Convergence in probability after continuous transformation.

**Statement.**
**Theorem 7.7 Continuous Mapping Theorem (CMT)**. If $Z _ {n} \xrightarrow[p]{ } c$ as $n \rightarrow \infty$ and $h(\cdot)$ is continuous at $c$ then $h\left(Z _ {n}\right) \xrightarrow[p]{ } h(c)$ as $n \rightarrow \infty$.

**Proof.**
Fix ${\epsilon\gt0}$. Continuity of $h(u)$ at $c$ means that there exists ${\delta\gt0}$ such that $\Vert u-c\Vert \leq \delta$ implies $\Vert h(u)-h(c)\Vert \leq \epsilon$. Evaluated at $u=Z _ {n}$ we find

$$
    ℙ\left[\left\Vert h\left(Z _ {n}\right)-h(c)\right\Vert \leq \epsilon\right] \geq ℙ\left[\left\Vert Z _ {n}-c\right\Vert \leq \epsilon\right] \longrightarrow 1
$$

where the final convergence holds as $n \rightarrow \infty$ by the assumption that $Z _ {n} \xrightarrow[p]{ } c$. This implies $h\left(Z _ {n}\right) \xrightarrow[p]{ }$ $h(c)$.

**Note (printed slip).** In the proof the display reads P[‖h(Z_n) − h(c)‖ ≤ ε] ≥ P[‖Z_n − c‖ ≤ ε]. By the continuity implication stated just before it, the event on the right is ‖Z_n − c‖ ≤ δ; read δ there.

**Note (addendum).** Mathematical completion: Assume $Z _ {n}$ ($n \ge 1$) are Borel-measurable random vectors in $ℝ^{m}$, $c \in D \subseteq ℝ^{m}$ ($D$ Borel), and $h : D \to ℝ^{\ell}$ ($m, \ell \ge 1$) is Borel-measurable as well as continuous at $c$ (Davidson (1994, Theorem 18.10); companion `hansen_2022_econometrics :: Theorem 6.6`): continuity at $c$ without Borel measurability away from $c$ is insufficient because $h(Z _ {n})$ need not be measurable (for a non-Borel set $E \subset [1, 2]$, $h(u) = u\mathbb{1} _ {E}(u)$ vanishes on $(-1, 1)$ and so is smooth at $c = 0$, yet for $Z _ {n} \sim \mathrm{N}(0, 1/n) \xrightarrow{p} 0$, $\lbrace h(Z _ {n}) \gt 1/2\rbrace = \lbrace Z _ {n} \in E\rbrace$ is not an event). When $c \in \mathop{\mathrm{int}}\nolimits(D)$ and $ℙ[Z _ {n} \notin D] \gt 0$ at finite $n$, extending $h$ Borel-measurably to $ℝ^{m}$ (e.g., $h(u) = 0$ for $u \notin D$) and choosing ${\delta \gt 0}$ with $\lbrace u : \Vert u - c\Vert \le \delta\rbrace \subseteq D$ and $\Vert u - c\Vert \le \delta \implies \Vert h(u) - h(c)\Vert \le \epsilon$ (reading $\delta$ for the printed $\epsilon$ on the right) gives $1 \ge ℙ[\Vert h(Z _ {n}) - h(c)\Vert \le \epsilon] \ge ℙ[\Vert Z _ {n} - c\Vert \le \delta] \to 1$ via `Definition (7.9 vector convergence in probability)`. *Extension to random limits at continuity set* $ℙ[Z \in C _ {h}] = 1$ (van der Vaart (1998, Theorem 2.3); Billingsley (1999, Theorem 2.7); Davidson (1994, Theorem 18.8); `hansen_2022_econometrics :: Theorem 6.7`): let $h : ℝ^{m} \to ℝ^{\ell}$ be Borel-measurable with continuity set $C _ {h}$ (its complement $D _ {h} = \bigcup _ {k=1}^{\infty} \lbrace x : \inf _ {\delta \gt 0}\sup _ {y,z \in B(x,\delta)} \Vert h(y) - h(z)\Vert \ge 1/k\rbrace$ is $F _ {\sigma}$, hence Borel) and $ℙ[Z \in C _ {h}] = 1$. If $Z _ {n} \overset{a.s.\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} Z$, then $h(Z _ {n}) \to h(Z)$ on $\lbrace\lim _ {n} Z _ {n} = Z\rbrace \cap \lbrace Z \in C _ {h}\rbrace$, giving $h(Z _ {n}) \overset{a.s.\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} h(Z)$. If $Z _ {n} \xrightarrow{p} Z$, fix ${\epsilon \gt 0}$ and for ${\delta \gt 0}$ define $G _ {\epsilon,\delta} := \lbrace x \in ℝ^{m} : \exists y, z \in B(x, \delta),\thinspace \Vert h(y) - h(z)\Vert \gt \epsilon\rbrace$, which is *open* (if $y, z \in B(x _ {0}, \delta)$, setting $r = \delta - \max(\Vert y - x _ {0}\Vert, \Vert z - x _ {0}\Vert) \gt 0$ gives $y, z \in B(x, \delta)$ for all $x \in B(x _ {0}, r){}$) and hence Borel; since $\lbrace\Vert h(Z _ {n}) - h(Z)\Vert \gt \epsilon\rbrace \subseteq \lbrace Z \in G _ {\epsilon,\delta}\rbrace \cup \lbrace\Vert Z _ {n} - Z\Vert \ge \delta\rbrace$ and $\bigcap _ {k=1}^{\infty}(G _ {\epsilon,1/k} \cap C _ {h}) = \varnothing$, letting $n \to \infty$ gives $\limsup _ {n \to \infty} ℙ[\Vert h(Z _ {n}) - h(Z)\Vert \gt \epsilon] \le ℙ[Z \in G _ {\epsilon,1/k}] \to 0$ as $k \to \infty$.

**Note.** Section 7.10 Continuous Mapping Theorem. Source passage: Ch_07/Ch_07.md, lines 286-286; proof lines 532-538; manuscript p. 156.

**Note (references).** (1) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, New York: Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962) (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (4) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch07/ConvergenceAndWeakLaws.lean#L517-L526)
