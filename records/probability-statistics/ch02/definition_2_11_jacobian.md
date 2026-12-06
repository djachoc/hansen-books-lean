[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Definition (2.11 Jacobian)

**Depends on:** Definition 2.9

**Statement.**
We have found that when $g(x)$ is strictly monotonic that the density for $Y$ is

$$
    f _ {Y}(y)=f _ {X}\left(g^{-1}(y)\right) J(y)
$$

where

$$
    J(y)=\left\vert\frac{d}{d y} h(y)\right\vert=\left\vert\frac{d}{d y} g^{-1}(y)\right\vert
$$

is called the **Jacobian** of the transformation. It should be familiar from calculus.

**Note (addendum).** Mathematical completion: Well-posedness of $J(y) = \vert\frac{d}{dy}g^{-1}(y)\vert$ requires $g^{-1}$ to be differentiable at $y$ (typically on an open interval $𝒴$); when $g$ is differentiable at $x = g^{-1}(y)$ with non-vanishing derivative $g'(x) \ne 0$, the inverse function theorem gives $J(y) = 1/\vert g'(g^{-1}(y))\vert$ (whereas at isolated critical points with $g'(x) = 0$, such as $g(x) = x^{3}$ at $x = 0$, $J(g(x)) = +\infty$ is undefined at that single Lebesgue-null point; see Davidson (1994, Theorem 8.12)).

**Note.** The inverse transformation is denoted by h. Section 2.11 Transformations of Continuous Random Variables. Source passage: Ch_02/Ch_02.md, lines 438-450; manuscript p. 35.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)
