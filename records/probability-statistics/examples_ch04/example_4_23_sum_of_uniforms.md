[Probability and Statistics: records](../README.md) / [`examples_ch04`](README.md)

### Example (4.23 sum of uniforms)

**Depends on:** Theorem 4.25

**Statement.**
**Example**: Suppose $X \sim U[0,1]$ and $Y \sim U[0,1]$ are independent and $Z=X+Y$. $Z$ has support [0,2]. By the convolution theorem $Z$ has density

$$
    \begin{aligned}
    \int _ {-\infty}^{\infty} f _ {X}(s) f _ {Y}(z-s) d s & =\int _ {-\infty}^{\infty} \mathbb{1}\lbrace0 \leq s \leq 1\rbrace \mathbb{1}\lbrace0 \leq z-s \leq 1\rbrace d s \cr
    & =\int _ {0}^{1} \mathbb{1}\lbrace0 \leq z-s \leq 1\rbrace d s \cr
    & =\left\lbrace\begin{array}{cc}
    \int _ {0}^{z} d s & z \leq 1 \cr
    \int _ {z-1}^{1} d s & 1 \leq z \leq 2
    \end{array}\right. \cr
    & =\left\lbrace\begin{array}{cc}
    z & z \leq 1 \cr
    2-z & 1 \leq z \leq 2 .
    \end{array}\right.
    \end{aligned}
$$

Thus the density of $Z$ has a triangle or "tent" shape on [0,1].

**Note (printed slip).** The closing sentence states that the density of Z has a triangle (“tent”) shape on [0, 1]; read [0, 2], matching the stated support and two-branch formula above.

**Note (addendum).** Mathematical completion: Complementing the $[0, 2]$ support slip (cf. Davidson (1994, Example 11.2)), the intersection $\lbrace0 \le s \le 1\rbrace \cap \lbrace0 \le z - s \le 1\rbrace = \lbrace\max(0, z - 1) \le s \le \min(1, z)\rbrace$ is nonempty if and only if $0 \le z \le 2$; thus the first branch $f _ {Z}(z) = z$ holds for $0 \le z \le 1$ (not for all $z \le 1$, where $z \lt 0$ would yield negative values), $f _ {Z}(z) = 2 - z$ holds for $1 \le z \le 2$, and $f _ {Z}(z) = 0$ for $z \lt 0$ or $z \gt 2$.

**Note.** Section 3.8 gives the uniform law. Section 4.23 Convolutions. Source passage: Ch_04/Ch_04.md, lines 1361-1378; manuscript p. 105.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)
