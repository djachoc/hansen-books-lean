[Probability and Statistics: records](../README.md) / [`examples_ch02`](README.md)

### Example (2.25 exponential characteristic function)

**Depends on:** Definition 2.22, Definition 2.12

**Statement.**
**Example**: Exponential Distribution. The density is $f(x)=\lambda^{-1} \exp (-x / \lambda)$ for $x \geq 0$. The CF is

$$
    C(t)=\int _ {0}^{\infty} \exp (i t x) \frac{1}{\lambda} \exp \left(-\frac{x}{\lambda}\right) d x=\frac{1}{\lambda} \int _ {0}^{\infty} \exp \left(\left(i t-\frac{1}{\lambda}\right) x\right) d x.
$$

Making the change of variables $y=\left(i t-\frac{1}{\lambda}\right) x$ we find the above integral equals

$$
    M(t)=-\frac{1}{\lambda\left(i t-\frac{1}{\lambda}\right)}=\frac{1}{1-\lambda i t} .
$$

This is finite for all $t$.

**Note (printed slip).** The final display is labelled M(t). It is the characteristic function: read C(t) = 1/(1 − λit).

**Note (addendum).** Mathematical completion: Assumes ${\lambda \gt 0}$. Note that for $t \ne 0$, $y = (it - 1/\lambda)x$ maps $[0, \infty)$ onto a ray in the complex plane $ℂ$ rather than a real interval, so treating it as an ordinary real substitution skips complex-integration justification. To prove $C(t) = (1 - i\lambda t)^{-1}$ rigorously by real calculus alone, apply Theorem A.20 separately to the real and imaginary parts of the complex antiderivative $G(x) := (it - 1/\lambda)^{-1}\exp((it - 1/\lambda)x)$ on $[0, B]$ ($it - 1/\lambda \ne 0$ since ${\lambda \gt 0}$ and $t \in ℝ$, with $G'(x) = (\cos(tx) + i\sin(tx))e^{-x/\lambda}$): $\frac{1}{\lambda}\int _ {0}^{B}e^{(it - 1/\lambda)x}\thinspace dx = \frac{1}{\lambda(it - 1/\lambda)}[e^{(it - 1/\lambda)B} - 1]$. Since $\vert e^{(it - 1/\lambda)B}\vert = \vert e^{itB}\vert e^{-B/\lambda} = e^{-B/\lambda} \to 0$ as $B \to \infty$, letting $B \to \infty$ gives $C(t) = -\frac{1}{\lambda(it - 1/\lambda)} = \frac{1}{1 - i\lambda t} = \frac{1 + i\lambda t}{1 + \lambda^{2}t^{2}}$ for all $t \in ℝ$.

**Note.** Section 2.25 Characteristic Function. Source passage: Ch_02/Ch_02.md, lines 1346-1358; manuscript p. 51.
