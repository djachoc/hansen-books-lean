[Probability and Statistics: records](../README.md) / [`ch07`](README.md)

### Definition 7.5

**Depends on:** Definition 7.1, Definition (7.13 almost sure event)

**Statement.**
**Definition 7.5** A sequence of random variables $Z _ {n} \in ℝ$ **converges almost surely** to $c$ as $n \rightarrow \infty$, denoted $Z _ {n} \underset{\rule{0pt}{1.6ex}a.s.}{\longrightarrow} c$, if

$$
    ℙ\left[\lim _ {n \rightarrow \infty} Z _ {n}=c\right]=1 . \qquad (7.4)
$$

**Note (addendum).** Mathematical completion: Unlike `Definition 7.2`, almost sure convergence requires all $(Z _ {n}) _ {n \ge 1}$ to be Borel-measurable real random variables defined on a single common probability space $(\Omega, ℱ, ℙ)$ (`∀ᵐ ω ∂ℙ, Filter.Tendsto (fun n => Z n ω) Filter.atTop (nhds c)` under `MeasureTheory.ae` in `Mathlib`; Bass (2024, Definition 10.1)). The convergence set in (7.4) is guaranteed to belong to $ℱ$ because rational/reciprocal thresholds $\delta = 1 / k$ ($k \in ℕ _ {\gt0}$) represent it as a countable intersection-union-intersection of measurable events: $\lbrace\omega \in \Omega : \lim _ {n \to \infty} Z _ {n}(\omega) = c\rbrace = \bigcap _ {k=1}^{\infty} \bigcup _ {m=1}^{\infty} \bigcap _ {n=m}^{\infty} \lbrace\omega \in \Omega : \vert Z _ {n}(\omega) - c\vert \le 1 / k\rbrace \in ℱ$. By continuity of probability from above, (7.4) is equivalent to the tail-supremum condition $\lim _ {m \to \infty} ℙ[\sup _ {n \ge m} \vert Z _ {n} - c\vert \gt \epsilon] = 0$ for every ${\epsilon \gt 0}$ (Davidson (1994, Theorem 18.3)), and extends to random or vector limits via $ℙ[\lim _ {n \to \infty} \Vert Z _ {n} - Z\Vert = 0] = 1$ (Davidson (1994, Lemma 18.7)).

**Note.** Section 7.13 Almost Sure Convergence and the Strong Law. Source passage: Ch_07/Ch_07.md, lines 418-422; manuscript p. 159.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)
