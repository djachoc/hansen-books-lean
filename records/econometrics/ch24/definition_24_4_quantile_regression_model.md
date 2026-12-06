[Econometrics: records](../README.md) / [`ch24`](README.md)

### Definition (24.4 quantile regression model)

**Depends on:** Definition 24.2, Definition (24.4 quantile regression function)

**Statement.**
We define the **quantile regression model** analogously to the median regression model:

$$
    \begin{aligned}
    Y & =q _ {\tau}(X)+e \cr
    ℚ _ {\tau}[e \mid X] & =0 .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Note that the error $e = e _ {\tau} := Y - q _ {\tau}(X)$ depends on the quantile index $\tau \in (0, 1)$ (even when the subscript $\tau$ on $e$ is suppressed), requires Borel measurability of $x \mapsto q _ {\tau}(x)$, and satisfies $F _ {e \mid X}(0- \mid X) \le \tau \le F _ {e \mid X}(0 \mid X)$ $P _ {X}$-a.s. (with $ℙ[e \le 0 \mid X] = \tau$ $P _ {X}$-a.s. when $F(\cdot \mid X)$ is continuous at $q _ {\tau}(X){}$) without requiring any finite moment $𝔼\vert Y\vert \lt \infty$; in general $𝔼[e \mid X] \ne 0$ whenever $e \mid X$ is asymmetric or ${\tau \ne 0.5}$.

**Note.** Section 24.4 Quantile Regression. Source passage: Ch_24/Ch_24.md, lines 176-183; manuscript p. 794.
