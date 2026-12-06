[Probability and Statistics: records](../README.md) / [`ch12`](README.md)

### Result (12.4 golden-section bracket length)

**Depends on:** Procedure (12.4 golden-section search)

**Regime.** Deterministic one-dimensional golden-section search on an initial bracket [a,b] for a unimodal function, with N bracket reductions.

**Delivers.** Bracket length after N iterations and the percentage reduction per iteration.

**Statement.**
At each iteration the bracket length is reduced by $100(1-1 / \phi) \simeq 38 {\char"25}$. Precision is $(b-a) \varphi^{-N}$ where $N$ is the number of iterations.

**Proof.**
Section search is a generalization of the bisection rule. The idea is to bracket the minimum, evaluate the function at two intermediate points, and move the bracket so that it brackets the lowest intermediate points. Golden-section search makes clever use of the "golden ratio" $\varphi=(1+\sqrt{5}) / 2 \simeq 1.62$ to select the intermediate points so that the relative spacing between the brackets and intermediate points are preserved across iterations, thus reducing the number of function evaluations.

1. Start with a bracket $[a, b]$ which contains $x _ {0}$.

    (a) Compute $c=b-(b-a) / \varphi$.

    (b) Compute $d=a+(b-a) / \varphi$.

    (c) Compute $f(c)$ and $f(d)$.

    (d) These points (by construction) satisfy $a\lt c\lt d\lt b$.
2. Check if $f(a)\gt f(c)$ and $f(d)\lt f(b)$. These inequalities should hold if $[a, b]$ brackets $x _ {0}$ and $f(x)$ is unimodal.

    (a) If these inequalities do not hold, increase the bracket $[a, b]$. If the bracket cannot be further increased, either try a different (reduced) bracket or switch to an alternative method. Return to step 1.
3. Check whether $f(c)\lt f(d)$ or $f(c)\gt f(d)$. If $f(c)\lt f(d)$ :

    (a) Reset the bracket as $[a, d]$.

    (b) Rename $d$ as $b$ and drop the old $b$.

    (c) Rename $c$ as $d$.

    (d) Compute a new $c=b-(b-a) / \varphi$.

    (e) Compute $f(c)$.
4. Otherwise, if $f(c)\gt f(d)$ :

    (a) Reset the bracket as $[c, b]$.

    (b) Rename $c$ as $a$ and drop the old $a$.

    (c) Rename $d$ as $c$.

    (d) Compute a new $d=a+(b-a) / \varphi$.

    (e) Compute $f(d)$.
5. Iterate 3\&4 until convergence. Convergence obtains when $\vert b-a\vert$ is smaller than a pre-determined threshold.

**Note (printed slip).** The percentage-reduction formula prints straight ϕ in 1 − 1/ϕ for the golden ratio, which the algorithm and the precision formula denote by cursive φ.

**Note (addendum).** Mathematical completion (omitted proof of golden-ratio optimality, point reuse, and bracket length): To see why the contraction ratio $\tau := \varphi^{-1} = (\sqrt{5} - 1)/2 \approx 0.61803$ (where $\varphi = (1 + \sqrt{5})/2 \approx 1.61803$) is *uniquely* determined by symmetric single-evaluation reuse, place symmetric interior testpoints $c _ {k} = b _ {k} - \tau L _ {k}$ and $d _ {k} = a _ {k} + \tau L _ {k}$ with $\tau \in (1/2, 1)$ on $[a _ {k}, b _ {k}]$ of length $L _ {k} = b _ {k} - a _ {k} \gt 0$, so both candidate sub-brackets $[a _ {k}, d _ {k}]$ and $[c _ {k}, b _ {k}]$ have length $L _ {k+1} = \tau L _ {k}$. If $[a _ {k+1}, b _ {k+1}] = [a _ {k}, d _ {k}]$, the surviving interior point $c _ {k}$ sits at relative offset $(c _ {k} - a _ {k+1})/L _ {k+1} = (1 - \tau)/\tau \in (0, 1)$; reusing $c _ {k}$ as one of $\lbrace c _ {k+1}, d _ {k+1}\rbrace = \lbrace a _ {k+1} + (1 - \tau)L _ {k+1},\thinspace a _ {k+1} + \tau L _ {k+1}\rbrace$ requires either $(1 - \tau)/\tau = 1 - \tau$ (giving $\tau = 1$, no reduction) or $(1 - \tau)/\tau = \tau \iff \tau^{2} + \tau - 1 = 0$, whose unique positive root is $\tau = (\sqrt{5} - 1)/2 = \varphi^{-1}$ (Kiefer (1953)), with per-step reduction $1 - \tau = \tau^{2} = \varphi^{-2} \approx 0.38197$ ($38.20{\char"25}$). Indeed, with $\tau = \varphi^{-1}$ and $1 - \tau = \varphi^{-2}$, on $[a _ {k+1}, b _ {k+1}] = [a _ {k}, d _ {k}]$ we have $c _ {k} - a _ {k+1} = \varphi^{-2}L _ {k} = \varphi^{-1}L _ {k+1}$, so $c _ {k} = d _ {k+1}$; symmetrically on $[a _ {k+1}, b _ {k+1}] = [c _ {k}, b _ {k}]$ we have $b _ {k+1} - d _ {k} = \varphi^{-2}L _ {k} = \varphi^{-1}L _ {k+1}$, so $d _ {k} = c _ {k+1}$. By induction over $N \ge 0$ reductions ($N + 2$ interior evaluations), $b _ {N} - a _ {N} = (b - a)\varphi^{-N}$, and for strictly unimodal $f$ on $[a, b]$, $x _ {0} \in [a _ {N}, b _ {N}]$ gives $\max(\vert a _ {N} - x _ {0}\vert, \vert b _ {N} - x _ {0}\vert) \le (b - a)\varphi^{-N}$ and $\vert(a _ {N} + b _ {N})/2 - x _ {0}\vert \le \frac{1}{2}(b - a)\varphi^{-N}$.

**Note.** The preceding passage explains the preserved relative spacing and specifies the two possible bracket updates. It gives the geometric rationale for the factor without a separate algebraic derivation. Section 12.4 Minimization in One Dimension. Source passage: Ch_12/Ch_12.md, lines 348-348; proof lines 310-346; manuscript p. 257.

**Note (references).** (1) Kiefer, Jack (1953): “Sequential minimax search for a maximum,” *Proceedings of the American Mathematical Society*, 4, 502-506. · [DOI 10.1090/s0002-9939-1953-0055639-3](https://doi.org/10.1090/s0002-9939-1953-0055639-3)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch12.lean#L107-L139)
