[Probability and Statistics: records](../README.md) / [`ch05`](README.md)

### Definition (5.10 Hermite polynomials)

**Depends on:** Definition 5.1

**Statement.**
The $j^{t h}$ Hermite polynomial is defined as

$$
    H e _ {j}(x)=(-1)^{j} \frac{\phi^{(j)}(x)}{\phi(x)} .
$$

An explicit formula is

$$
    H e _ {j}(x)=j!\sum _ {m=0}^{\lfloor j / 2\rfloor} \frac{(-1)^{m}}{m!(j-2 m)!} \frac{x^{j-2 m}}{2^{m}} .
$$

The first Hermite polynomials are

$$
    \begin{aligned}
    & H e _ {0}(x)=1 \cr
    & H e _ {1}(x)=x \cr
    & H e _ {2}(x)=x^{2}-1 \cr
    & H e _ {3}(x)=x^{3}-3 x \cr
    & H e _ {4}(x)=x^{4}-6 x^{2}+3 \cr
    & H e _ {5}(x)=x^{5}-10 x^{3}+15 x \cr
    & H e _ {6}(x)=x^{6}-15 x^{4}+45 x^{2}-15 .
    \end{aligned}
$$

An alternative scaling used in physics is

$$
    H _ {j}(x)=2^{j / 2} H e _ {j}(\sqrt{2} x) .
$$

**Note (addendum).** Mathematical completion: Because $\phi(x) \gt 0$ and $\phi$ is entire real-analytic on $ℝ$, the Rodrigues ratio $He _ {j}(x) = (-1)^{j}\phi^{(j)}(x)/\phi(x)$ is well-defined for every integer $j \ge 0$ and $x \in ℝ$ (Bobkov, Chistyakov, and Götze (2023, Proposition 4.7.1)). To prove the unproved claim that this Rodrigues ratio equals the displayed explicit polynomial sum, observe that for all $(x, t) \in ℝ^{2}$, $\frac{\phi(x - t)}{\phi(x)} = \exp\bigl(\frac{x^{2} - (x - t)^{2}}{2}\bigr) = \exp(xt - t^{2}/2) = \bigl(\sum _ {r=0}^{\infty}\frac{(xt)^{r}}{r!}\bigr)\bigl(\sum _ {m=0}^{\infty}\frac{(-t^{2}/2)^{m}}{m!}\bigr)$; expanding the entire function $t \mapsto \phi(x - t)/\phi(x)$ in its Taylor series $\sum _ {j=0}^{\infty}(-1)^{j}\frac{\phi^{(j)}(x)}{\phi(x)}\frac{t^{j}}{j!} = \sum _ {j=0}^{\infty}He _ {j}(x)\frac{t^{j}}{j!}$ around $t = 0$ and equating coefficients of $t^{j}/j!$ against the absolutely convergent Cauchy product ($r + 2m = j$, $0 \le m \le \lfloor j/2 \rfloor$) yields $He _ {j}(x) = j!\sum _ {m=0}^{\lfloor j/2 \rfloor}\frac{(-1)^{m}}{m!(j - 2m)!}\frac{x^{j - 2m}}{2^{m}}$, a monic polynomial of degree $j$ with parity $H e _ {j}(-x) = (-1)^{j}H e _ {j}(x)$. Differentiating the generating function $\exp(xt - t^{2}/2) = \sum _ {j=0}^{\infty}He _ {j}(x)\frac{t^{j}}{j!}$ with respect to $x$ and $t$ immediately gives the Appell derivative rule $H e _ {j}'(x) = j H e _ {j-1}(x)$ ($j \ge 1$) and the three-term recurrence $H e _ {j+1}(x) = x H e _ {j}(x) - j H e _ {j-1}(x)$ ($j \ge 1$, with $H e _ {0}(x) = 1, H e _ {1}(x) = x$), while the chain rule verifies the physicists' Rodrigues formula $H _ {j}(x) = 2^{j/2}He _ {j}(\sqrt{2}x) = (-1)^{j}e^{x^{2}}\frac{d^{j}}{dx^{j}}(e^{-x^{2}})$.

**Note.** The passage gives the derivative definition, the explicit sum, the polynomials of degrees zero through six, and the alternative scaling used in physics. Section 5.10 Hermite Polynomials. Source passage: Ch_05/Ch_05.md, lines 326-356; manuscript p. 119-120.

**Note (references).** (1) Bobkov, S.G., Chistyakov, G.P. and Götze, F. (2023). "Concentration and Gaussian Approximation for Randomized Sums." Probability Theory and Stochastic Modelling 104. Springer. · [DOI 10.1007/978-3-031-31149-9](https://doi.org/10.1007/978-3-031-31149-9)
