[Probability and Statistics: records](../README.md) / [`examples_ch04`](README.md)

### Example (4.10 Example 2 continued)

**Depends on:** Example (4.5 Example 2), Example (4.6 Example 2 continued), Definition 4.9

**Statement.**
**Example 2**: (continued). The joint density was displayed in Figure 4.6. To visualize the conditional density select a value of $x$. Trace the shape of the joint density as a function of $y$. After re-normalization this is the conditional density function. As you vary $x$ you obtain different conditional density functions.

To explicitly calculate the conditional density we devide the joint density by the marginal density. We find

$$
    \begin{aligned}
    f _ {Y \mid X}(y \mid x) & =\frac{f(x, y)}{f _ {X}(x)} \cr
    & =\frac{\frac{1}{4}(x+y) x y \exp (-x-y)}{\frac{1}{4}\left(x^{2}+2 x\right) \exp (-x)} \cr
    & =\frac{\left(x y+y^{2}\right) \exp (-y)}{x+2} .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Because $f _ {X}(x) = \frac{1}{4}(x^{2} + 2x)\exp(-x)\mathbb{1}\lbrace x \ge 0\rbrace$ vanishes for $x \le 0$ (in particular $f _ {X}(0) = 0$), `Definition 4.9` and cancellation of $x$ apply for $x \gt 0$, and the conditional density on all of $y \in ℝ$ must retain the support indicator $\mathbb{1}\lbrace y \ge 0\rbrace$: $f _ {Y \mid X}(y \mid x) = \frac{(xy + y^{2})\exp(-y)}{x + 2}\mathbb{1}\lbrace y \ge 0\rbrace$ for $x \gt 0$ (with continuous limit $\frac{1}{2}y^{2}\exp(-y)\mathbb{1}\lbrace y \ge 0\rbrace$ as $x \downarrow 0$).

**Note.** Section 4.10 Visualizing Conditional Densities. Source passage: Ch_04/Ch_04.md, lines 446-456; manuscript p. 87-88.
