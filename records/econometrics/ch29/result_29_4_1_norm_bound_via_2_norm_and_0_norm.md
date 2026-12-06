[Econometrics: records](../README.md) / [`ch29`](README.md)

### Result (29.4 1-norm bound via 2-norm and 0-norm)

**Depends on:** Definition (29.4 vector p-norms and 0-norm), Result (29.4 Holder inequality)

**Regime.** Deterministic; real k-vector.

**Delivers.** Upper bound &#124;&#124;a&#124;&#124;\_1 <= &#124;&#124;a&#124;&#124;\_2 &#124;&#124;a&#124;&#124;\_0^{1/2}.

**Statement.**

$$
    \Vert a\Vert _ {1}=\sum _ {j=1}^{k}\left\vert a _ {j}\right\vert \mathbb{1}\left\lbrace a _ {j} \neq 0\right\rbrace \leq\Vert a\Vert _ {2}\Vert a\Vert _ {0}^{1 / 2} . \qquad (29.4)
$$

**Referenced equations:**

$$
    \left\vert a^{\prime} b\right\vert \leq\Vert a\Vert _ {p}\Vert b\Vert _ {q} . \qquad (29.1)
$$

**Proof.**
Applying Hölder's (29.1) we also have the inequality

$$
    \Vert a\Vert _ {1}=\sum _ {j=1}^{k}\left\vert a _ {j}\right\vert \mathbb{1}\left\lbrace a _ {j} \neq 0\right\rbrace \leq\Vert a\Vert _ {2}\Vert a\Vert _ {0}^{1 / 2} . \qquad (29.4)
$$

**Note (addendum).** Mathematical completion: Assume $k \ge 1$ and $a \in ℝ^{k}$. To invoke `Result (29.4 Holder inequality)` (29.1) explicitly at $p = q = 2$ (`Result (Schwarz Inequality B.12)`), define $\tilde{a} := (\vert a _ {1}\vert, \dots, \vert a _ {k}\vert)^{\prime} \in ℝ^{k}$ and the support indicator vector $d := (\mathbb{1}\lbrace a _ {1} \ne 0\rbrace, \dots, \mathbb{1}\lbrace a _ {k} \ne 0\rbrace)^{\prime} \in \lbrace0, 1\rbrace^{k}$. Because $\vert a _ {j}\vert\mathbb{1}\lbrace a _ {j} \ne 0\rbrace = \vert a _ {j}\vert$ for every $j$ and $\mathbb{1}\lbrace a _ {j} \ne 0\rbrace^{2} = \mathbb{1}\lbrace a _ {j} \ne 0\rbrace$, we have $\Vert a\Vert _ {1} = \tilde{a}^{\prime}d \le \Vert\tilde{a}\Vert _ {2}\Vert d\Vert _ {2} = \Vert a\Vert _ {2}(\sum _ {j=1}^{k} \mathbb{1}\lbrace a _ {j} \ne 0\rbrace)^{1/2} = \Vert a\Vert _ {2}\Vert a\Vert _ {0}^{1/2}$, with equality iff all nonzero entries of $a$ share a common magnitude $\vert a _ {j}\vert = c \gt 0$. More generally, for any index set $S \supseteq \mathop{\mathrm{supp}}\nolimits(a)$ of cardinality $\vert S\vert = s$, replacing $d$ by $(\mathbb{1}\lbrace j \in S\rbrace) _ {j=1}^{k}$ yields $\Vert a\Vert _ {1} \le \sqrt{s}\thinspace\Vert a\Vert _ {2}$ (used when $\widehat{\beta} _ {1} - \beta _ {1}$ has zeros at coordinates where $\widehat{\beta} _ {1,j} = \beta _ {1,j}$ in `Theorem 29.3`).

**Note.** The derivation via Holder's inequality (29.1) is given inline in the lead-in sentence and display. Section 29.4 p-norms. Source passage: Ch_29/Ch_29.md, lines 104-106; proof lines 102-106; manuscript p. 924.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch29/VectorNorms.lean#L69-L81)
