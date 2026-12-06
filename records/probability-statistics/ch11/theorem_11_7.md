[Probability and Statistics: records](../README.md) / [`ch11`](README.md)

### Theorem 11.7

**Depends on:** Definition (11.13 empirical quantile), Theorem 11.8, Definition 11.2

**Regime.** Strict increase at the population quantile. The source invokes the i.i.d. result of Theorem 11.8.

**Delivers.** Convergence in probability of the sample quantile to the population quantile.

**Statement.**
**Theorem 11.7** If $F(x)$ is strictly increasing at $q(\alpha)$ then $\widehat{q}(\alpha) \xrightarrow[p]{ } q(\alpha)$ as $n \rightarrow \infty$.

**Proof.** Not proved in source. The book says: “Theorem 11.7 is a special case of Theorem 11.8 presented below so its proof is omitted.”

**Note (addendum).** Mathematical completion (omitted proof of sample quantile consistency): Assume $X _ {1}, \dots, X _ {n} \in ℝ$ are i.i.d. with CDF $F$, $\alpha \in (0, 1)$, and $q(\alpha)$ is the unique population $\alpha$-quantile in the sense that $F(q(\alpha) - \epsilon) \lt \alpha \lt F(q(\alpha) + \epsilon)$ for every ${\epsilon \gt 0}$ (equivalently $q^{+}(\alpha) = q(\alpha)$ in `Definition (11.13 quantile interval)`, which holds whenever $F(q(\alpha)) \lt F(q(\alpha) + \epsilon)$ for all ${\epsilon \gt 0}$ since $F(q(\alpha) - \epsilon) \lt \alpha \le F(q(\alpha))$ always holds by Definition 11.2; note that a discrete jump strictly straddling $\alpha$ with $F(q(\alpha)-) \lt \alpha \lt F(q(\alpha))$ also satisfies this condition, whereas a flat plateau $F \equiv \alpha$ on $[q(\alpha), q^{+}(\alpha)]$ with $q(\alpha) \lt q^{+}(\alpha)$ causes $\widehat{q}(\alpha)$ to fail point consistency; cf. `hansen_2022_econometrics :: Theorem 24.3`). *Direct proof* (cf. van der Vaart (1998, Lemma 21.1) and van der Vaart (1998, Lemma 21.2)): Fix ${\epsilon \gt 0}$, so $\eta _ {1} := \alpha - F(q(\alpha) - \epsilon) \gt 0$ and $\eta _ {2} := F(q(\alpha) + \epsilon / 2) - \alpha \gt 0$. By the sample Galois equivalence $\widehat{q}(\alpha) \le x \iff \alpha \le F _ {n}(x)$, we have $\lbrace\widehat{q}(\alpha) \lt q(\alpha) - \epsilon\rbrace \subseteq \lbrace\widehat{q}(\alpha) \le q(\alpha) - \epsilon\rbrace = \lbrace F _ {n}(q(\alpha) - \epsilon) - F(q(\alpha) - \epsilon) \ge \eta _ {1}\rbrace$ and $\lbrace\widehat{q}(\alpha) \gt q(\alpha) + \epsilon\rbrace \subseteq \lbrace\widehat{q}(\alpha) \gt q(\alpha) + \epsilon / 2\rbrace = \lbrace F(q(\alpha) + \epsilon / 2) - F _ {n}(q(\alpha) + \epsilon / 2) \gt \eta _ {2}\rbrace$. Applying Theorem 7.4 (WLLN) to both bounded indicator averages gives $ℙ[\vert\widehat{q}(\alpha) - q(\alpha)\vert \gt \epsilon] \to 0$ (and applying Theorem 7.12 SLLN across rational $\epsilon \in ℚ _ {\gt0}$ strengthens this to $\widehat{q}(\alpha) \overset{a.s.\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} q(\alpha){}$). *Deduction from Theorem 11.8*: Since $F^{+}(q(\alpha) + \epsilon) \ge F(q(\alpha) + \epsilon / 2) \gt \alpha$ for all ${\epsilon \gt 0}$, we have $q^{+}(\alpha) = q(\alpha)$, and Theorem 11.6 gives $X _ {(j-1)} \le \widehat{q}(\alpha) = X _ {(j)} \le X _ {(j+1)}$ ($j = \lceil n\alpha \rceil$ for $n \gt \max(1/\alpha, 1/(1 - \alpha)){}$), so Theorem 11.8 yields $\widehat{q}(\alpha) \xrightarrow{p} [q(\alpha), q(\alpha)] = \lbrace q(\alpha)\rbrace$.

**Note.** Section 11.13 Sample Quantiles. Source passage: Ch_11/Ch_11.md, lines 944-944; manuscript p. 243.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch11/QuantileAsymptotics.lean#L25-L93)
