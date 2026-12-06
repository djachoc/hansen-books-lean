[Econometrics: records](../README.md) / [`ch14`](README.md)

### Definition (14.18 infinite-order autoregressive representation and polynomial roots)

**Depends on:** Definition 14.7

**Statement.**
Equation (14.23) is known as an infinite-order **autoregressive** representation with autoregressive coefficients $a _ {j}$.

A solution to the equation $b(z)=0$ is a **root** of the polynomial $b(z)$. The assumption $\vert b(z)\vert\gt0$ for $\vert z\vert \leq 1$ means that the roots of $b(z)$ lie outside the unit circle $\vert z\vert=1$ (the circle in the complex plane with radius one). Theorem 14.19 makes the stronger restriction that $\vert b(z)\vert$ is bounded away from 0 for $z$ on or within the unit circle. The need for this strengthening is less intuitive but essentially excludes the possibility of an infinite number of roots outside but arbitrarily close to the unit circle. The summability assumption on the Wold coefficients ensures convergence of the autoregressive coefficients $a _ {j}$.

**Referenced equations:**

$$
    Y _ {t}=\mu+\sum _ {j=1}^{\infty} a _ {j} Y _ {t-j}+e _ {t} \qquad (14.23)
$$

**Note (addendum).** Mathematical completion: Distinguish finite-degree polynomials from infinite power series on the closed unit disk $\overline{𝔻} = \lbrace z \in ℂ : \vert z\vert \le 1\rbrace$. For a finite polynomial $b(z) = 1 + b _ 1 z + \cdots + b _ q z^q$ ($b _ q \ne 0$), by the Fundamental Theorem of Algebra $b(z) = \prod _ {j=1}^q (1 - z/z _ j)$ where $z _ 1, \dots, z _ q \in ℂ \setminus \lbrace0\rbrace$ are all complex roots of $b(z) = 0$; since $b$ is continuous and $\overline{𝔻}$ is compact, the Extreme Value Theorem implies $(\exists \delta \gt 0,\thinspace \forall \vert z\vert \le 1,\thinspace \vert b(z)\vert \ge \delta) \iff (\forall \vert z\vert \le 1,\thinspace b(z) \ne 0) \iff \min _ {1 \le j \le q} \vert z _ j\vert \gt 1$ ("all roots lie strictly outside the unit circle"). For an infinite series $b(z) = \sum _ {k=0}^\infty b _ k z^k$ with $\sum _ {k=0}^\infty \vert b _ k\vert \lt \infty$, $b$ is continuous on compact $\overline{𝔻}$ and analytic on $\vert z\vert \lt 1$, so $\vert b(z)\vert \ge \delta \gt 0$ on $\overline{𝔻}$ is again equivalent to $b(z) \ne 0$ for all $\vert z\vert \le 1$.

**Note.** Section 14.18 Autoregressive Wold Representation. Source passage: Ch_14/Ch_14.md, lines 686-688; manuscript p. 463.
