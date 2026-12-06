[Probability and Statistics: records](../README.md) / [`examples_ch04`](README.md)

### Example (4.23 sum of exponentials)

**Depends on:** Theorem 4.25

**Statement.**
**Example**: Suppose $X$ and $Y$ are independent each with density $\lambda^{-1} \exp (-x / \lambda)$ on $x \geq 0$, and $Z=X+Y$. $Z$ has support $[0, \infty)$. By the convolution theorem

$$
    \begin{aligned}
    f _ {Z}(z) & =\int _ {-\infty}^{\infty} f _ {X}(t) f _ {Y}(z-t) d t \cr
    & =\int _ {-\infty}^{\infty} \mathbb{1}\lbrace t \geq 0\rbrace \mathbb{1}\lbrace z-t \geq 0\rbrace \frac{1}{\lambda} e^{-t / \lambda} \frac{1}{\lambda} e^{-(z-t) / \lambda} d t \cr
    & =\int _ {0}^{z} \frac{1}{\lambda^{2}} e^{-z / \lambda} d t \cr
    & =\frac{z}{\lambda^{2}} e^{-z / \lambda} .
    \end{aligned}
$$

This is a gamma density with parameters $\alpha=2$ and $\beta=1 / \lambda$.

**Note (addendum).** Mathematical completion: Requires scale parameter ${\lambda \gt 0}$ (`Definition (3.9 exponential distribution)`), and because $\lbrace t \ge 0\rbrace \cap \lbrace z - t \ge 0\rbrace = \lbrace0 \le t \le z\rbrace$ is empty when $z \lt 0$, the full density on $ℝ$ is $f _ {Z}(z) = \frac{z}{\lambda^{2}}e^{-z/\lambda}\mathbb{1}\lbrace z \ge 0\rbrace$ ($\mathop{\mathrm{gamma}}\nolimits(2, 1/\lambda)$ in `Definition (3.17 gamma distribution)`).

**Note.** Sections 3.9 and 3.17 give the exponential scale and gamma rate conventions. Section 4.23 Convolutions. Source passage: Ch_04/Ch_04.md, lines 1380-1391; manuscript p. 105.
