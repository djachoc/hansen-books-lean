[Econometrics: records](../README.md) / [`examples_ch04`](README.md)

### Example (4.8 tilted auxiliary density)

**Depends on:** none

**Statement.**
To illustrate, take the case $X=1$. Figure 4.1 displays an example density $f(y)=(3 / 4)\left(1-y^{2}\right)$ on [-1, 1] with auxiliary density $f _ {\beta}(y)=f(y)(1+y)$. We can see how the auxiliary density is a tilted version of the original density $f(y)$.

*[Figure 4.1: image not reproduced; see manuscript p. 106.]*
Figure 4.1: Original and Auxiliary Density

In Figure 4.1, the means of the two densities are indicated by the arrows to the x-axis. In this example we can see how the auxiliary density has a larger expected value, because the density has been tilted to the right.

**Note (addendum).** Mathematical completion: For $f(y) = \frac{3}{4}(1 - y^{2})\mathbb{1} _ {[-1,1]}(y)$, direct integration gives $\int _ {-1}^{1}f(y)\thinspace dy = \frac{3}{4}\bigl[y - \frac{y^{3}}{3}\bigr] _ {-1}^{1} = 1$, $𝔼 _ {0}[Y] = 0$, and $\sigma^{2} = \int _ {-1}^{1}y^{2}\cdot\frac{3}{4}(1 - y^{2})\thinspace dy = \frac{3}{2}\bigl(\frac{1}{3} - \frac{1}{5}\bigr) = \frac{1}{5}$. Consequently, (4.15) reads $f _ {\beta}(y) = f(y)(1 + 5\beta y)$ for $\beta \in (-\frac{1}{5}, \frac{1}{5})$, and the illustrated formula $f _ {\beta}(y) = f(y)(1 + y)$ evaluates the upper boundary $\beta = \sigma^{2} = \frac{1}{5} = 0.2$, shifting the mean from $𝔼 _ {0}[Y] = 0$ to $𝔼 _ {1/5}[Y] = \frac{1}{5}$ while changing the variance from $\sigma^{2} = \frac{1}{5} = 0.20$ to $\mathop{\mathrm{var}}\nolimits _ {1/5}[Y] = \int _ {-1}^{1}y^{2}f(y)(1 + y)\thinspace dy - \bigl(\frac{1}{5}\bigr)^{2} = \frac{1}{5} - \frac{1}{25} = \frac{4}{25} = 0.16 \ne \sigma^{2}$.

**Note.** The arrows in Figure 4.1 locate the means of the original and tilted densities. Section 4.8 Gauss-Markov Theorem. Source passage: Ch_04/Ch_04.md, lines 431-434, 444-444; manuscript p. 106-107.
