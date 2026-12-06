[Probability and Statistics: records](../README.md) / [`appendix_a`](README.md)

### Theorem A.25

**Depends on:** Definition A.1, Definition A.17

**Regime.** deterministic; increasing sequence of functions f_n(x) converging pointwise to f(x)

**Delivers.** convergence of integrals int f_n(x) dx -> int f(x) dx as n -> infinity

**Statement.**
**Theorem A.25** **Monotone Convergence Theorem**. If $f _ {n}(x)$ is an increasing sequence of functions which converges pointwise to $f(x)$ then $\int f _ {n}(x) d x \rightarrow \int f(x) d x$ as $n \rightarrow \infty$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.25): The literal statement omits nonnegativity (or an integrable lower bound) and measurability, without which it is false: on $ℝ$, $f _ {n} = -\mathbb{1} _ {[n, \infty)}$ (or $f _ {n} = -(1/n)\mathbb{1} _ {[0, \infty)}$ in Bass (2024, Example 7.2)) satisfies $f _ {1} \le f _ {2} \le \cdots$ and $f _ {n}(x) \uparrow 0$ pointwise everywhere, yet $\int f _ {n}(x)\thinspace dx = -\infty \not\to 0 = \int 0\thinspace dx$, while for Riemann integrals on $[0, 1]$ enumerating $ℚ \cap [0, 1] = \lbrace q _ {1}, q _ {2}, \dots\rbrace$ and setting $f _ {n} = \mathbb{1} _ {\lbrace q _ {1}, \dots, q _ {n}\rbrace} \uparrow \mathbb{1} _ {ℚ \cap [0, 1]}$ fails because the pointwise limit is not Riemann integrable (`Definition A.17`; Bass (2024, Example 9.2)). Exact Lebesgue statement and proof (`MeasureTheory.lintegral_iSup` in `Mathlib`; Bass (2024, Theorem 7.1), Davidson (1994, Theorem 4.5), and Davidson (1994, Corollary 4.9)): on a measure space $(𝒳, ℱ, \mu)$, let $(f _ {n}) _ {n \ge 1}$ be measurable functions with $0 \le f _ {1} \le f _ {2} \le \cdots$ $\mu$-a.e. and $f _ {n} \uparrow f$ $\mu$-a.e. in $[0, \infty]$ (or $f _ {1} \ge -h$ $\mu$-a.e. with $h \in ℒ^{1}(\mu)$, proved by shifting $f _ {n} + h \ge 0$). Modifying $(f _ {n})$ and $f$ to ${0}$ on the $\mu$-null exceptional set leaves all integrals unchanged (Bass (2024, Proposition 7.5)), so assume $0 \le f _ {n}(x) \le f _ {n+1}(x) \uparrow f(x)$ everywhere. Monotonicity gives $\int f _ {n}\thinspace d\mu \le \int f _ {n+1}\thinspace d\mu \le \int f\thinspace d\mu$, so $L := \lim _ {n \to \infty} \int f _ {n}\thinspace d\mu \le \int f\thinspace d\mu$ in $[0, \infty]$. Conversely, for any nonnegative simple measurable function $s = \sum _ {j=1}^{m} \alpha _ {j}\mathbb{1} _ {E _ {j}} \le f$ and any $c \in (0, 1)$, the measurable sets $A _ {n} := \lbrace x \in 𝒳 : f _ {n}(x) \ge c s(x)\rbrace$ satisfy $A _ {1} \subseteq A _ {2} \subseteq \cdots$ and $\bigcup _ {n=1}^{\infty} A _ {n} = 𝒳$ (since if $s(x) = 0$ then $x \in A _ {1}$, while if $s(x) \gt 0$ then $f(x) \ge s(x) \gt cs(x)$ implies $f _ {n}(x) \ge cs(x)$ for large $n$); continuity of $\mu$ from below gives $L \ge \lim _ {n \to \infty} \int _ {A _ {n}} f _ {n}\thinspace d\mu \ge c \lim _ {n \to \infty} \sum _ {j=1}^{m} \alpha _ {j}\mu(E _ {j} \cap A _ {n}) = c\sum _ {j=1}^{m} \alpha _ {j}\mu(E _ {j}) = c\int s\thinspace d\mu$. Letting $c \uparrow 1$ and taking the supremum over all simple $0 \le s \le f$ gives $L \ge \int f\thinspace d\mu$, hence $\lim _ {n \to \infty} \int f _ {n}\thinspace d\mu = \int f\thinspace d\mu$ (also yielding termwise series integration $\int \sum _ {k=1}^{\infty} u _ {k}\thinspace d\mu = \sum _ {k=1}^{\infty} \int u _ {k}\thinspace d\mu$ for measurable $u _ {k} \ge 0$; Bass (2024, Proposition 7.6)).

**Note.** Section A.8 Integration. Source passage: Appendix_A/Appendix_A.md, lines 300-300; manuscript p. 378.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L333-L342). Also: [`theorem_A_25_bochner`](../../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L344-L352)
