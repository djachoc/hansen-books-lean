[Probability and Statistics: records](../README.md) / [`ch18`](README.md)

### Definition 18.8

**Depends on:** Definition (18.2 sample average function)

**Statement.**
**Definition 18.8** The function $g(x, \theta)$ is **Lipschitz-continuous** over $\theta \in \Theta$ if for some $B(x)$ such that $𝔼\left[B(X)^{2}\right]\lt$ $\infty$,

$$
    \left\Vert g\left(x, \theta _ {1}\right)-g\left(x, \theta _ {2}\right)\right\Vert \leq B(x)\left\Vert\theta _ {1}-\theta _ {2}\right\Vert
$$

for all $x \in 𝒳$ and all $\theta _ {1}, \theta _ {2} \in \Theta$.

**Note (addendum).** Mathematical completion: Well-posedness requires $B : 𝒳 \to [0, \infty)$ to be Borel measurable. For the commentary's deduction of (18.7) and asymptotic equicontinuity via Theorem 18.5 (compare van der Vaart (1998, Example 19.7) and Kosorok (2008, Theorem 9.23)), note that continuity of $\theta \mapsto g(x, \theta)$ makes $\sup _ {\theta \in \Theta : \Vert\theta - \theta _ {1}\Vert \lt \delta}\Vert g(x, \theta) - g(x, \theta _ {1})\Vert$ measurable (bounded directly by the measurable majorant $\delta B(x){}$), and one must additionally assume $\Theta \subset ℝ^{k}$ is bounded and $𝔼\Vert g(X _ {1}, \theta _ {0})\Vert^{2} \lt \infty$ for some $\theta _ {0} \in \Theta$ (which yields the square-integrable envelope $G(x) = \Vert g(x, \theta _ {0})\Vert + \mathop{\mathrm{diam}}\nolimits(\Theta)B(x) \in L _ {2}(P)$; on unbounded $\Theta = ℝ$, $g(x, \theta) = \sin(\theta x)/(1 + \vert x\vert)$ satisfies Definition 18.8 with $B(x) \equiv 1$ yet fails Theorem 18.5). For smooth M-estimation asymptotic normality under Lipschitz score derivatives, see `hansen_2022_econometrics :: Theorem 22.4`.

**Note.** The paragraph immediately following the definition notes that any Lipschitz-continuous function satisfies (18.7) with $C = \Vert B(X)\Vert _ {2}$ and $\psi = 1$, and therefore has asymptotically equicontinuous normalized averages by Theorem 18.5. Section 18.7 Conditions for Asymptotic Equicontinuity. Source passage: Ch_18/Ch_18.md, lines 301-307; manuscript p. 366.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Kosorok, M.R. (2008). "Introduction to Empirical Processes and Semiparametric Inference." Springer Series in Statistics. Springer, New York. · [DOI 10.1007/978-0-387-74978-5](https://doi.org/10.1007/978-0-387-74978-5) · ISBN 978-0-387-74977-8 (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)
