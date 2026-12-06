[Probability and Statistics: records](../README.md) / [`ch18`](README.md)

### Definition (18.4 Lr and Lr(Q) parameter distances)

**Depends on:** Definition (18.2 sample average function), Definition (18.4 Lr and Lr(Q) function norms)

**Statement.**
We will use the $L _ {r}$ and $L _ {r}(Q)$ norms to measure distances between values of $\theta$. The $𝑳 _ {r}$ **distance** (or **metric**) between $\theta _ {1}$ and $\theta _ {2}$ is

$$
    d _ {r}\left(\theta _ {1}, \theta _ {2}\right)=\left\Vert g\left(X, \theta _ {1}\right)-g\left(X, \theta _ {2}\right)\right\Vert _ {r}
$$

and the $L _ {r}(Q)$ distance is

$$
    d _ {Q, r}\left(\theta _ {1}, \theta _ {2}\right)=\left\Vert g\left(X, \theta _ {1}\right)-g\left(X, \theta _ {2}\right)\right\Vert _ {Q, r} .
$$

They measure the gap between $\theta _ {1}$ and $\theta _ {2}$ by the $r^{t h}$ moment of the difference between the random variables $g\left(X, \theta _ {1}\right)$ and $g\left(X, \theta _ {2}\right)$. When $g(\theta)$ is non-random the $L _ {r}$ and $L _ {r}(Q)$ distances simplify to $\left\Vert g\left(\theta _ {1}\right)-g\left(\theta _ {2}\right)\right\Vert$.

**Note (addendum).** Mathematical completion: Finiteness of $d _ {Q, r}(\theta _ {1}, \theta _ {2})$ requires $g(\cdot, \theta) \in ℒ^{r}(Q)$ for all $\theta \in \Theta$. By Minkowski's inequality for $r \ge 1$ (`Theorem 4.16`), $d _ {r}$ and $d _ {Q, r}$ are symmetric and satisfy the triangle inequality, but on $\Theta$ they are in general only pseudometrics (semimetrics) rather than genuine metrics: $d _ {Q, r}(\theta _ {1}, \theta _ {2}) = 0$ holds if and only if $g(x, \theta _ {1}) = g(x, \theta _ {2})$ for $Q$-almost every $x$, which need not imply $\theta _ {1} = \theta _ {2}$ (for example, for $g(x, \theta) = \mathbb{1}\lbrace x \le \theta\rbrace$ under $Q = \mathrm{Uniform}[0, 1]$, $d _ {Q, r}(-2, -1) = 0$ even though $-2 \ne -1$).

**Note.** Section 18.4 Packing, Covering, and Bracketing Numbers. Source passage: Ch_18/Ch_18.md, lines 88-100; manuscript p. 358.
