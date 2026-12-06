[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Definition 4.4

**Depends on:** Definition 4.2

**Statement.**
**Definition 4.4** The **marginal distribution** of $X$ is

$$
    F _ {X}(x)=ℙ[X \leq x]=ℙ[X \leq x, Y \leq \infty]=\lim _ {y \rightarrow \infty} F(x, y) .
$$

**Note (addendum).** Mathematical completion: Because $Y : \Omega \to ℝ$ is real-valued ($ℙ[\vert Y\vert \lt \infty] = 1$), the informal event $\lbrace Y \le \infty\rbrace$ represents $\Omega = \bigcup _ {n=1}^{\infty}\lbrace Y \le n\rbrace$ (Davidson (1994, Section 8.4)). For fixed $x \in ℝ$, the events $E _ {n} := \lbrace X \le x, Y \le n\rbrace$ satisfy $E _ {1} \subseteq E _ {2} \subseteq \cdots$ with $\bigcup _ {n=1}^{\infty} E _ {n} = \lbrace X \le x\rbrace$; continuity of $ℙ$ from below (Bass (2024, Proposition 3.5)) gives $\lim _ {n \to \infty} F(x, n) = ℙ[X \le x]$, and since $y \mapsto F(x, y)$ is weakly increasing (`Result (4.3 joint distribution bounds and monotonicity)`), $\lim _ {y \to \infty} F(x, y) = ℙ[X \le x] = F _ {X}(x)$, the marginal distribution function of Davidson (1994, Section 8.5) (and symmetrically $F _ {Y}(y) = \lim _ {x \to \infty} F(x, y)$; in `Mathlib`, $ℙ _ {X} = \mathop{\mathrm{Prod.fst}}\nolimits _ {\ast}ℙ _ {X, Y}$).

**Note.** Section 4.6 Marginal Distribution. Source passage: Ch_04/Ch_04.md, lines 170-174; manuscript p. 81.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)
