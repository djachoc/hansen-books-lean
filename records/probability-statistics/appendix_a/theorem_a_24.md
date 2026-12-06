[Probability and Statistics: records](../README.md) / [`appendix_a`](README.md)

### Theorem A.24

**Depends on:** Definition A.3, Definition A.17

**Regime.** deterministic; sequence of non-negative functions f_n

**Delivers.** inequality int liminf f_n(x) dx <= liminf int f_n(x) dx

**Statement.**
**Theorem A.24** **Fatou's Lemma**. If $f _ {n}$ is a sequence of non-negative functions then

$$
    \int \liminf _ {n \rightarrow \infty} f _ {n}(x) d x \leq \liminf _ {n \rightarrow \infty} \int f _ {n}(x) d x .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.24): This is a Lebesgue-integral theorem on a measure space $(𝒳, ℱ, \mu)$ (`MeasureTheory.lintegral_liminf_le` in `Mathlib`; Bass (2024, Theorem 7.8) and Davidson (1994, Lemma 4.11)), requiring each $f _ {n} : 𝒳 \to [0, \infty]$ to be $(ℱ, ℬ([0, \infty]))$-measurable and $f _ {n} \ge 0$ $\mu$-a.e. (more generally $f _ {n} \ge -h$ $\mu$-a.e. for a fixed nonnegative $h \in ℒ^{1}(\mu)$, proved by applying the nonnegative case to $f _ {n} + h \ge 0$ and subtracting $\int h\thinspace d\mu \lt \infty$). Nonnegativity (or an $ℒ^{1}(\mu)$ lower bound) cannot be dropped: for $f _ {n} = -\mathbb{1} _ {[n, n+1]}$ on $ℝ$, $\int _ {-\infty}^{\infty} \liminf _ {n \to \infty} f _ {n}(x)\thinspace dx = 0 \gt -1 = \liminf _ {n \to \infty} \int _ {-\infty}^{\infty} f _ {n}(x)\thinspace dx$, while $f _ {n} = \mathbb{1} _ {[n, n+1]} \ge 0$ shows strict inequality ${0 \lt 1}$ can occur. *Proof* via `Theorem A.25`: define $g _ {n}(x) := \inf _ {m \ge n} f _ {m}(x)$; each $g _ {n}$ is measurable with $0 \le g _ {n} \le g _ {n+1}$ and $g _ {n}(x) \uparrow \liminf _ {n \to \infty} f _ {n}(x)$ by `Definition A.3`. For every $m \ge n$, $g _ {n} \le f _ {m}$ gives $\int g _ {n}\thinspace d\mu \le \int f _ {m}\thinspace d\mu$ (Bass (2024, Proposition 7.5)), so $\int g _ {n}\thinspace d\mu \le \inf _ {m \ge n} \int f _ {m}\thinspace d\mu$; letting $n \to \infty$ and applying `Theorem A.25` to $(g _ {n})$ yields $\int \liminf _ {n \to \infty} f _ {n}\thinspace d\mu = \lim _ {n \to \infty} \int g _ {n}\thinspace d\mu \le \liminf _ {n \to \infty} \int f _ {n}\thinspace d\mu$.

**Note.** Section A.8 Integration. Source passage: Appendix_A/Appendix_A.md, lines 294-298; manuscript p. 378.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L325-L331)
