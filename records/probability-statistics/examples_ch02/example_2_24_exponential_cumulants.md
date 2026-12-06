[Probability and Statistics: records](../README.md) / [`examples_ch02`](README.md)

### Example (2.24 exponential cumulants)

**Depends on:** Definition (2.24 cumulants), Example (2.23 exponential MGF)

**Statement.**
**Example**: Exponential Distribution. The MGF is $M(t)=(1-\lambda t)^{-1}$. The cumulant generating function is $K(t)=-\log (1-\lambda t)$. The first four derivatives are

$$
    \begin{aligned}
    & K^{(1)}(t)=\frac{\lambda}{1-\lambda t} \cr
    & K^{(2)}(t)=\frac{\lambda^{2}}{(1-\lambda t)^{2}} \cr
    & K^{(3)}(t)=\frac{2 \lambda^{3}}{(1-\lambda t)^{3}} \cr
    & K^{(4)}(t)=\frac{6 \lambda^{4}}{(1-\lambda t)^{4}} .
    \end{aligned}
$$

Thus the first four cumulants of the distribution are $\lambda, \lambda^{2}, 2 \lambda^{3}$ and $6 \lambda^{4}$.

**Note (addendum).** Mathematical completion: Assumes ${\lambda \gt 0}$ (so $K(t) = -\log(1 - \lambda t)$ is smooth on $(-\infty, 1/\lambda){}$). More generally, expanding $-\log(1 - \lambda t) = \sum _ {r=1}^{\infty}\frac{(\lambda t)^{r}}{r} = \sum _ {r=1}^{\infty}(r - 1)!\thinspace\lambda^{r}\frac{t^{r}}{r!}$ for $\vert t\vert \lt 1/\lambda$ gives all cumulants $\kappa _ {r} = (r - 1)!\thinspace\lambda^{r}$ for $r \ge 1$ ($r = 1, 2, 3, 4$ giving $\lambda, \lambda^{2}, 2\lambda^{3}, 6\lambda^{4}$).

**Note.** Section 2.24 Cumulants. Source passage: Ch_02/Ch_02.md, lines 1319-1330; manuscript p. 51.
