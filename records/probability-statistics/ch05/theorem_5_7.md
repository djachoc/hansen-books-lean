[Probability and Statistics: records](../README.md) / [`ch05`](README.md)

### Theorem 5.7

**Depends on:** Definition 5.3

**Regime.** Standard normal inverse Mills ratio on the real line, with item-specific sign restrictions on x. No additional moment condition is stated.

**Delivers.** Reflection, positivity, bounds, derivative, monotonicity, and convexity of the inverse Mills ratio.

**Statement.**
**Theorem 5.7 Properties of the Inverse Mills Ratio**.

1. $\lambda(-x)=\phi(x) /(1-\Phi(x))$
2. $\lambda(x)\gt0$ for $x \in ℝ$
3. $\lambda(0)=\sqrt{2 / \pi}$
4. For $x\gt0, \lambda(x)\lt\sqrt{2 / \pi} \exp \left(-x^{2} / 2\right)$
5. For $x\lt0,0\lt x+\lambda(x)\lt1$
6. For $x \in ℝ, \lambda(x)\lt1+\vert x\vert$
7. $\lambda^{\prime}(x)=-\lambda(x)(x+\lambda(x))$ satisfies $-1\lt\lambda^{\prime}(x)\lt0$
8. $\lambda(x)$ is strictly decreasing and convex on $ℝ$.

**Proof.** Not proved in source. The book says: "We do not provide a proof as these results are not essential."

**Note (addendum).** Mathematical completion (omitted proof of parts 1–8): (1) By `Result (5.2 standard normal symmetry)`, $\phi(-x) = \phi(x)$ and $\Phi(-x) = 1 - \Phi(x) \gt 0$, so $\lambda(-x) = \phi(x)/(1 - \Phi(x))$. (2)–(3) Since $\phi(x) \gt 0$ and $\Phi(x) \gt 0$ on $ℝ$, $\lambda(x) \gt 0$; at $x = 0$, $\phi(0) = (2\pi)^{-1/2}$ and $\Phi(0) = 1/2$ give $\lambda(0) = \sqrt{2/\pi}$. (4) For $x \gt 0$, $\Phi(x) \gt \Phi(0) = 1/2$, so $\lambda(x) = \phi(x)/\Phi(x) \lt 2\phi(x) = \sqrt{2/\pi}\exp(-x^{2}/2)$. (7) Differentiating $\lambda = \phi/\Phi$ via the quotient rule with $\Phi' = \phi$ and $\phi'(x) = -x\phi(x)$ gives $\lambda'(x) = \frac{-x\phi(x)\Phi(x) - \phi(x)^{2}}{\Phi(x)^{2}} = -\lambda(x)(x + \lambda(x))$ (`hansen_2022_econometrics :: Definition (27.3 inverse Mills ratio)`). For any $x \in ℝ$, let $U _ {x}$ have the upper-truncated standard normal density $p _ {x}(u) = \frac{\phi(u)}{\Phi(x)}\mathbb{1}\lbrace u \lt x\rbrace$; integrating $\phi'(u) = -u\phi(u)$ and $u^{2}\phi(u) = (-u\phi(u))' + \phi(u)$ on $(-\infty, x)$ via `Theorem A.20` and `Theorem A.21` gives $𝔼[U _ {x}] = -\lambda(x)$ and $𝔼[U _ {x}^{2}] = 1 - x\lambda(x)$, whence $\mathop{\mathrm{var}}\nolimits[U _ {x}] = 1 - x\lambda(x) - \lambda(x)^{2} = 1 + \lambda'(x)$. Because $U _ {x} \lt x$ on its support, $-\lambda(x) = 𝔼[U _ {x}] \lt x$, so $a(x) := x + \lambda(x) \gt 0$ and $\lambda'(x) = -\lambda(x)a(x) \lt 0$; because $p _ {x} \gt 0$ on $(-\infty, x)$ makes $U _ {x}$ nondegenerate, $1 + \lambda'(x) = \mathop{\mathrm{var}}\nolimits[U _ {x}] \gt 0$, proving $-1 \lt \lambda'(x) \lt 0$ (equivalently $0 \lt \lambda(x)(x + \lambda(x)) \lt 1$ and $(\log\Phi)''(x) = \lambda'(x) \lt 0$, which proves global concavity of the probit log-likelihood in `hansen_2022_econometrics :: Result (25.5 global concavity of probit and logit log-likelihoods)`). (5)–(6) Since $a'(x) = 1 + \lambda'(x) \gt 0$, $a(x) = x + \lambda(x)$ is strictly increasing on $ℝ$; hence for $x \lt 0$, $0 \lt x + \lambda(x) \lt a(0) = \sqrt{2/\pi} \lt 1$, proving (5) and $\lambda(x) \lt 1 - x = 1 + \vert x\vert$ for $x \lt 0$ (moreover, for $y = -x \gt 0$, Gordon's bound $\frac{y}{1 + y^{2}}\phi(y) \le 1 - \Phi(y) = \Phi(x) \le \frac{1}{y}\phi(y)$ (Chen, Goldstein, and Shao (2011, Equation (2.82)), in the proof of their Lemma 2.3) sharpens this to $0 \lt x + \lambda(x) \le (-x)^{-1}$), while for $x \ge 0$, $\lambda' \lt 0$ gives $\lambda(x) \le \lambda(0) = \sqrt{2/\pi} \lt 1 \le 1 + \vert x\vert$, proving (6). (8) Strict decrease holds since $\lambda' \lt 0$. For strict convexity (Sampford (1953)), set $b(x) := x + 2\lambda(x) = a(x) + \lambda(x) \gt 0$ and $\psi(x) := a(x)b(x) - 1$, so $\lambda''(x) = (-\lambda a)'(x) = \lambda(x)a(x)^{2} - \lambda(x)(1 - \lambda(x)a(x)) = \lambda(x)\psi(x)$. Using $a' = 1 - \lambda a$, $b' = 1 - 2\lambda a$, and $\lambda = b - a$ gives the exact differential identity $\psi'(x) = (1 - \lambda a)b + a(1 - 2\lambda a) = 2a(x)^{3} - (2a(x) + \lambda(x))\psi(x)$. Integrating $1 - \Phi(y) = \int _ {y}^{\infty}u^{-1}(-u\phi(u))\thinspace du$ by parts three times for $y = -x \gt 1$ gives $\phi(y)(y^{-1} - y^{-3}) \lt 1 - \Phi(y) \lt \phi(y)(y^{-1} - y^{-3} + 3y^{-5})$, whence $\lambda(-y) = y + y^{-1} + O(y^{-3})$, $a(-y) = y^{-1} + O(y^{-3})$, $b(-y) = y + O(y^{-1})$, and $\lim _ {x \to -\infty}\psi(x) = 0$. If $\psi(x _ {0}) \le 0$ for some $x _ {0} \in ℝ$, then since $2a^{3} \gt 0$ and $2a + \lambda \gt 0$ everywhere, $\psi' \gt 0$ holds at every point with ${\psi \le 0}$, forcing $\psi(x) \lt \psi(x _ {1}) \lt 0$ for some $x _ {1} \le x _ {0}$ and all $x \lt x _ {1}$, contradicting $\lim _ {x \to -\infty}\psi(x) = 0$; thus $\psi(x) \gt 0$ and $\lambda''(x) \gt 0$ on $ℝ$, so $\lambda$ is strictly convex (used in Olsen's Tobit concavity proof, `hansen_2022_econometrics :: Result (27.5 Olsen global concavity of reparameterized Tobit log-likelihood)`).

**Note.** Section 5.6 Truncated and Censored Normal Distributions. Source passage: Ch_05/Ch_05.md, lines 143-152; manuscript p. 116.

**Note (references).** (1) Chen, L.H.Y., Goldstein, L. and Shao, Q.-M. (2011). "Normal Approximation by Stein's Method." Probability and Its Applications. Springer-Verlag Berlin Heidelberg. · [DOI 10.1007/978-3-642-15007-4](https://doi.org/10.1007/978-3-642-15007-4) · ISBN 978-3-642-15006-7 (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Sampford, M. R. (1953): “Some inequalities on Mill’s ratio and related functions,” *The Annals of Mathematical Statistics*, 24, 130-132. · [DOI 10.1214/aoms/1177729093](https://doi.org/10.1214/aoms/1177729093)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch05/UnivariateNormalAndMills.lean#L790-L900). Also: [`theorem_5_7_strictConvexOn`](../../../lean/Hansen_PSE/Ch05/UnivariateNormalAndMills.lean#L902-L919)
