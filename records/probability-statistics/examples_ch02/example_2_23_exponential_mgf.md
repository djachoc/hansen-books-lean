[Probability and Statistics: records](../README.md) / [`examples_ch02`](README.md)

### Example (2.23 exponential MGF)

**Depends on:** Definition 2.21, Definition 2.12

**Statement.**
**Example**: Exponential Distribution. The density is $f(x)=\lambda^{-1} \exp (x / \lambda)$ for $x \geq 0$. The MGF is

$$
    M(t)=\int _ {-\infty}^{\infty} \exp (t x) f(x) d x=\frac{1}{\lambda} \int _ {0}^{\infty} \exp (t x) \exp \left(-\frac{x}{\lambda}\right) d x=\frac{1}{\lambda} \int _ {0}^{\infty} \exp \left(\left(t-\frac{1}{\lambda}\right) x\right) d x.
$$

This integral is only convergent if $t\lt1 / \lambda$. Assuming this holds make the change of variables $y=\left(t-\frac{1}{\lambda}\right) x$ and we find the above integral equals

$$
    M(t)=-\frac{1}{\lambda\left(t-\frac{1}{\lambda}\right)}=\frac{1}{1-\lambda t} .
$$

In this example the MGF is finite only on the region $t\lt1 / \lambda$.

**Note (printed slip).** The density is printed as f(x) = λ^(−1) exp(x/λ). Read λ^(−1) exp(−x/λ), the exponential density that the integral on the next line uses.

**Note (addendum).** Mathematical completion: Assumes scale parameter ${\lambda \gt 0}$. In the change of variables $y = (t - 1/\lambda)x$ for $t \lt 1/\lambda$, note that $t - 1/\lambda \lt 0$ reverses orientation, mapping $x \in [0, \infty)$ onto $y \in (-\infty, 0]$ with $dx = (t - 1/\lambda)^{-1}\thinspace dy$, so $\frac{1}{\lambda}\int _ {0}^{\infty}e^{(t - 1/\lambda)x}\thinspace dx = \frac{1}{\lambda(t - 1/\lambda)}\int _ {0}^{-\infty}e^{y}\thinspace dy = \frac{1}{\lambda(1/\lambda - t)}\int _ {-\infty}^{0}e^{y}\thinspace dy = \frac{1}{1 - \lambda t}$; at the boundary $t = 1/\lambda$ (and for $t \gt 1/\lambda$), $\exp((t - 1/\lambda)x) \ge 1$ on $[0, \infty)$ gives $M(t) = +\infty$, so $𝒟 _ {M} = (-\infty, 1/\lambda)$ (which contains the open neighborhood $(-1/\lambda, 1/\lambda)$ of ${0}$).

**Note.** Section 2.23 Moment Generating Function. Source passage: Ch_02/Ch_02.md, lines 1149-1161; manuscript p. 48.
