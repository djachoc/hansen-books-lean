[Probability and Statistics: records](../README.md) / [`ch05`](README.md)

### Definition (5.2 standard normal distribution function)

**Depends on:** Definition 5.1

**Statement.**
The standard normal density is typically written with the symbol $\phi(x)$. The distribution function is not available in closed form but is written as

$$
    \Phi(x)=\int _ {-\infty}^{x} \phi(u) d u .
$$

**Note (addendum).** Mathematical completion: Because $\phi \in C^{\infty}(ℝ)$ satisfies $\phi(u) \gt 0$ everywhere and $\int _ {-\infty}^{\infty}\phi(u)\thinspace du = 1$ (`Theorem 5.1`), the improper Lebesgue integral $\Phi(x) = \int _ {-\infty}^{x}\phi(u)\thinspace du$ converges for every $x \in ℝ$, takes values strictly in $(0, 1)$, and by `Theorem A.19` and `Theorem A.20` satisfies $\Phi \in C^{\infty}(ℝ)$ with $\Phi'(x) = \phi(x) \gt 0$. Consequently, $\Phi : ℝ \to (0, 1)$ is a strictly increasing $C^{\infty}$ diffeomorphism with $\lim _ {x \to -\infty}\Phi(x) = 0$ and $\lim _ {x \to +\infty}\Phi(x) = 1$, ensuring both that division by $\Phi(x)$ and $1 - \Phi(x)$ is valid at every finite $x \in ℝ$ (`Definition 5.3`, `Theorem 5.8`) and that the quantile inverse $\Phi^{-1} : (0, 1) \to ℝ$ is uniquely defined and smooth with $(\Phi^{-1})'(p) = 1/\phi(\Phi^{-1}(p))$ (while $\Phi$ has no elementary antiderivative by Liouville's theorem, $\Phi(x) = \frac{1}{2}[1 + \mathop{\mathrm{erf}}\nolimits(x/\sqrt{2})]$). Furthermore, for all $x \gt 0$ the upper tail obeys the Gordon–Birnbaum Mills-ratio bounds $\frac{x}{1 + x^{2}}\phi(x) \le 1 - \Phi(x) \le \frac{1}{x}\phi(x)$ (Chen, Goldstein, and Shao (2011, Equation (2.82)), in the proof of their Lemma 2.3), and both $\Phi$ and $1 - \Phi$ are strictly log-concave on $ℝ$ since $(\log \Phi)''(x) = -\frac{\phi(x)}{\Phi(x)}\bigl(x + \frac{\phi(x)}{\Phi(x)}\bigr) \lt 0$ (`Theorem 5.7`; Bagnoli and Bergstrom (2005, Theorem 1); `hansen_2022_econometrics :: Result (25.5 global concavity of probit and logit log-likelihoods)`).

**Note.** Section 5.2 Univariate Normal. Source passage: Ch_05/Ch_05.md, lines 17-21; manuscript p. 113.

**Note (references).** (1) Bagnoli, Mark and Ted Bergstrom (2005): “Log-concave probability and its applications,” *Economic Theory*, 26, 445-469. · [DOI 10.1007/s00199-004-0514-4](https://doi.org/10.1007/s00199-004-0514-4) (2) Chen, L.H.Y., Goldstein, L. and Shao, Q.-M. (2011). "Normal Approximation by Stein's Method." Probability and Its Applications. Springer-Verlag Berlin Heidelberg. · [DOI 10.1007/978-3-642-15007-4](https://doi.org/10.1007/978-3-642-15007-4) · ISBN 978-3-642-15006-7 (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
