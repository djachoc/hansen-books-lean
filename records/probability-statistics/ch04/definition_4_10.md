[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Definition 4.10

**Depends on:** none

**Statement.**
**Definition 4.10** For continuous $X$ and $Y$ the **conditional distribution** of $Y$ given $X=x$ is

$$
    F _ {Y \mid X}(y \mid x)=\lim _ {\epsilon \downarrow 0} ℙ[Y \leq y \mid x-\epsilon \leq X \leq x+\epsilon] .
$$

**Note (addendum).** Mathematical completion: For $ℙ[Y \le y \mid x - \epsilon \le X \le x + \epsilon]$ to be defined for all ${\epsilon \gt 0}$, $x$ must belong to the topological support $\mathop{\mathrm{supp}}\nolimits(ℙ _ {X}) := \lbrace x \in ℝ : \forall \epsilon \gt 0,\thinspace ℙ[\vert X - x\vert \le \epsilon] \gt 0\rbrace$. Even when $(X, Y)$ has a joint Lebesgue density $f \in L^{1}(ℝ^{2})$, this symmetric shrinking-interval limit need not exist at *every* $x \in \mathop{\mathrm{supp}}\nolimits(ℙ _ {X})$ (for instance, at jump discontinuities of $f _ {X}$ where symmetric intervals average left and right limits), but by the Lebesgue Differentiation Theorem (Bass (2024, Theorem 14.4)), for every $y \in ℝ$ we have $\frac{1}{2\epsilon}\int _ {x-\epsilon}^{x+\epsilon}\left(\int _ {-\infty}^{y} f(u, v)\thinspace dv\right)du \to \int _ {-\infty}^{y} f(x, v)\thinspace dv$ and $\frac{1}{2\epsilon}\int _ {x-\epsilon}^{x+\epsilon} f _ {X}(u)\thinspace du \to f _ {X}(x)$ as ${\epsilon \downarrow 0}$ for $\lambda _ {1}$-almost every $x \in ℝ$, so the ratio converges to $\int _ {-\infty}^{y} \frac{f(x, v)}{f _ {X}(x)}\thinspace dv$ for $ℙ _ {X}$-almost every $x \in ℝ$.

**Note.** The limit uses the ordinary conditional probability of a shrinking interval around x. Section 4.9 Conditional Distribution for Continuous $X$. Source passage: Ch_04/Ch_04.md, lines 395-399; manuscript p. 86.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.
