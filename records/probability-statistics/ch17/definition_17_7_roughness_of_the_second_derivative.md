[Probability and Statistics: records](../README.md) / [`ch17`](README.md)

### Definition (17.7 roughness of the second derivative)

**Depends on:** none

**Statement.**
where

$$
    R\left(f^{\prime \prime}\right)=\int _ {-\infty}^{\infty}\left(f^{\prime \prime}(x)\right)^{2} d x
$$

is called the **roughness** of the second derivative $f^{\prime \prime}(x)$.

**Note (addendum).** Mathematical completion: Well-posedness requires $f$ to belong to the second-order Sobolev space $H^2(ℝ) = W^{2,2}(ℝ)$ (Tsybakov (2009, Definition 1.5)), meaning $f$ is differentiable on $ℝ$ with locally absolutely continuous first derivative $f'$ and weak (or classical) second derivative $f'' \in L^2(ℝ)$ so that $R(f'') \in [0, \infty)$. Notice two automatic analytical consequences for any probability density $f \in L^1(ℝ) \cap H^2(ℝ)$: first, strict positivity $R(f'') \gt 0$ holds because $R(f'') = 0$ implies $f'' = 0$ Lebesgue-a.e., forcing $f(x) = a + b x$ everywhere on $ℝ$ by `Theorem A.20`, which contradicts $f \ge 0$ and $\int _ {-\infty}^\infty f(x)\thinspace dx = 1$ (whereas if $f$ has jump discontinuities or kinks, as in `Exercise 17.3`, the pointwise integral of $(f'')^2$ off the singular set misses distributional Dirac/jump parts and fails to govern IMSE); second, $f \in L^1(ℝ)$ and $R(f'') \lt \infty$ automatically imply both $\Vert f\Vert _ \infty \lt \infty$ and $R(f) = \int _ {-\infty}^\infty f(x)^2\thinspace dx \lt \infty$, since via tempered-distribution differentiation and $L^2$ Plancherel (Tsybakov (2009, Section 1.3)) the Fourier transform satisfies $\vert\widehat{f}(\omega)\vert \le \Vert f\Vert _ {L^1} = 1$ on $[-1, 1]$ and $\vert\widehat{f}(\omega)\vert = \omega^{-2}\vert\widehat{f''}(\omega)\vert$ for ${\vert\omega\vert \gt 1}$, giving $\Vert\widehat{f}\Vert _ {L^1} \le 2 + \bigl(\int _ {\vert\omega\vert\gt1}\omega^{-4}\thinspace d\omega\bigr)^{1/2}(2\pi R(f''))^{1/2} \lt \infty$ and $2\pi R(f) = \Vert\widehat{f}\Vert _ {L^2}^2 \le 2 + 2\pi R(f'') \lt \infty$.

**Note.** Section 17.7 IMSE of Density Estimator. Source passage: Ch_17/Ch_17.md, lines 261-267; manuscript p. 344.

**Note (references).** (1) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)
