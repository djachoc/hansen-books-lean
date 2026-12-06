[Probability and Statistics: records](../README.md) / [`ch08`](README.md)

### Result (8.14 distributional convergence implies stochastic boundedness)

**Depends on:** Definition (8.14 boundedness in probability), Definition 8.1

**Regime.** A sequence of random variables with a limit in distribution, no moment condition.

**Delivers.** Boundedness in probability.

**Statement.**
If a random variable $Z _ {n}$ converges in distribution then $Z _ {n}=O _ {p}(1)$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof, vector extension, and Prohorov equivalence): Let $Z _ n \xrightarrow{d} Z$ in $ℝ$ with CDFs $G _ n(u) = ℙ(Z _ n \le u)$ and $G(u) = ℙ(Z \le u)$. Fix ${\epsilon \gt 0}$. Because $\lim _ {u \to +\infty}G(u) = 1$, $\lim _ {u \to -\infty}G(u) = 0$, and the nondecreasing function $G$ has at most countably many jump discontinuities (so $C(G)$ is unbounded above and below), there exist continuity points $u _ {+} \in C(G) \cap (0, \infty)$ and $v _ {-} \in C(G) \cap (-\infty, 0)$ such that $1 - G(u _ {+}) \le \epsilon/2$ and $G(v _ {-}) \le \epsilon/2$. Setting $M _ \epsilon := \max(u _ {+}, -v _ {-}) \gt 0$ gives $\lbrace\vert Z _ n\vert \gt M _ \epsilon\rbrace = \lbrace Z _ n \gt M _ \epsilon\rbrace \cup \lbrace Z _ n \lt -M _ \epsilon\rbrace \subseteq \lbrace Z _ n \gt u _ {+}\rbrace \cup \lbrace Z _ n \le v _ {-}\rbrace$, whence $\limsup _ {n \to \infty}ℙ(\vert Z _ n\vert \gt M _ \epsilon) \le \lim _ {n \to \infty}(1 - G _ n(u _ {+})) + \lim _ {n \to \infty}G _ n(v _ {-}) = (1 - G(u _ {+})) + G(v _ {-}) \le \epsilon$, proving $Z _ n = O _ p(1)$. More generally, if $Z _ n \xrightarrow{d} Z$ in $ℝ^k$ ($k \ge 1$), applying `Theorem 8.6` to the continuous norm $z \mapsto \Vert z\Vert$ gives $\Vert Z _ n\Vert \xrightarrow{d} \Vert Z\Vert$ in $ℝ$ and hence $\Vert Z _ n\Vert = O _ p(1)$ (cf. `hansen_2022_econometrics :: Definition (6.7 big O in probability)`). While the full-sequence converse fails (e.g., deterministic $Z _ n = (-1)^n = O _ p(1)$ does not converge in distribution), Prohorov's Theorem in van der Vaart (1998, Theorem 2.4), Billingsley (1999, Theorem 5.1), and Billingsley (1999, Theorem 5.2) (cf. Davidson (1994, Theorem 22.21) and Davidson (1994, Theorem 22.22)) establishes the exact subsequential equivalence on $ℝ^k$: for finite $ℝ^k$-valued random vectors $Z _ n$, $Z _ n = O _ p(1)$ holds if and only if every subsequence $(Z _ {n _ m})$ admits a further subsequence $(Z _ {n _ {m _ j}})$ converging in distribution to some $ℝ^k$-valued random vector.

**Note.** Section 8.14 Stochastic Order Symbols. Source passage: Ch_08/Ch_08.md, lines 377-377; manuscript p. 174.

**Note (references).** (1) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, New York: Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962) (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (4) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch08/StochasticOrders.lean#L117-L128)
