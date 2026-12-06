[Probability and Statistics: records](../README.md) / [`ch10`](README.md)

### Theorem 10.12

**Depends on:** Definition 10.11, Theorem 2.9

**Regime.** Deterministic comparison of probability densities using Kullback-Leibler divergence, no moment condition stated.

**Delivers.** Nonnegative divergence, zero at equality, and minimization by the true density.

**Statement.**
**Theorem 10.12** **Properties of KLIC**

1. $\mathop{\mathrm{KLIC}}\nolimits(f, f)=0$.
2. $\mathop{\mathrm{KLIC}}\nolimits(f, g) \geq 0$.
3. $f=\underset{g}{\mathop{\mathrm{argmin}}\nolimits} \mathop{\mathrm{KLIC}}\nolimits(f, g)$.

**Proof.**
Part 1 holds since $\log (f(x) / f(x))=0$. For part 2, let $X$ be a random variable with density $f(x)$. Then since the logarithm is concave, using Jensen's inequality (Theorem 2.9)

$$
    -\mathop{\mathrm{KLIC}}\nolimits(f, g)=𝔼\left[\log \left(\frac{g(X)}{f(X)}\right)\right] \leq \log 𝔼\left[\frac{g(X)}{f(X)}\right]=\log \int g(x) d x=0
$$

which is part 2. Part 3 follows from the first two parts. That is, $\mathop{\mathrm{KLIC}}\nolimits(f, g)$ is non-negative and $\mathop{\mathrm{KLIC}}\nolimits(f, f)=$ 0. So $\mathop{\mathrm{KLIC}}\nolimits(f, g)$ is minimized over $g$ by setting $g=f$.

**Note (addendum).** Mathematical completion: Let $f = dP/d\mu$ and $g = dQ/d\mu$ be probability densities with respect to a $\sigma$-finite measure $\mu$ (Bass (2024, Theorem 13.4)), and set $S _ {f} = \lbrace x \in 𝒳 : f(x) \gt 0\rbrace$. (1) In part 1, restricting the integral to $S _ {f}$ (equivalently $0\log(0/0) := 0$) avoids ${0}/0$ on $S _ {f}^{c}$ and gives $\int _ {S _ {f}} f\log(f/f)\thinspace d\mu = 0$. (2) In part 2, the printed equality $𝔼[g(X)/f(X)] = \int g(x)\thinspace dx = 1$ fails whenever $Q(S _ {f}^{c}) = \int _ {\lbrace f=0\rbrace} g\thinspace d\mu \gt 0$ (then $𝔼[g(X)/f(X)] = \int _ {S _ {f}} g\thinspace d\mu = Q(S _ {f}) \lt 1$), and `Theorem 2.9` also requires $\log(g(X)/f(X)) \in L^{1}(P)$. Both gaps are resolved unconditionally (van der Vaart (1998, Lemma 5.35)): if $P(\lbrace g = 0\rbrace) \gt 0$ then $\mathop{\mathrm{KLIC}}\nolimits(f, g) = +\infty \ge 0$; otherwise $g \gt 0$ $P$-a.s., and applying $-\log u \ge 1 - u$ ($u \gt 0$, with equality iff $u = 1$) to $u = g(x)/f(x)$ on $S _ {f}$ gives $\mathop{\mathrm{KLIC}}\nolimits(f, g) = \int _ {S _ {f}} f(x)\big(-\log\frac{g(x)}{f(x)}\big)\thinspace d\mu(x) \ge \int _ {S _ {f}} (f(x) - g(x))\thinspace d\mu(x) = 1 - Q(S _ {f}) \ge 0$ (and even more sharply, $\mathop{\mathrm{KLIC}}\nolimits(f, g) \ge \int _ {𝒳}(\sqrt{f} - \sqrt{g})^{2}\thinspace d\mu$ by van der Vaart (1998, Lemma 5.35)). (3) In part 3, the printed proof shows only weak minimization ($\mathop{\mathrm{KLIC}}\nolimits(f, g) \ge 0 = \mathop{\mathrm{KLIC}}\nolimits(f, f){}$); strict Gibbs uniqueness up to $\mu$-null sets ($\mathop{\mathrm{KLIC}}\nolimits(f, g) = 0 \iff g = f$ $\mu$-a.e., i.e., $Q = P$) follows because $\mathop{\mathrm{KLIC}}\nolimits(f, g) = 0$ forces both $1 - Q(S _ {f}) = 0$ (so $g = 0 = f$ $\mu$-a.e. on $S _ {f}^{c}$) and $-\log(g/f) - (1 - g/f) = 0$ $\mu$-a.e. on $S _ {f}$ (so $g = f$ $\mu$-a.e. on $S _ {f}$).

**Note.** Section 10.16 Kullback-Leibler Divergence. Source passage: Ch_10/Ch_10.md, lines 983-987; proof lines 989-995; manuscript p. 214.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch10/KullbackLeibler.lean#L41-L74). Also: [`theorem_10_12_bridge`](../../../lean/Hansen_PSE/Ch10/KullbackLeibler.lean#L19-L39)
