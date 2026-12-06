[Probability and Statistics: records](../README.md) / [`ch12`](README.md)

### Procedure (12.6 Nelder-Mead)

**Depends on:** Definition (12.6 vector minimizer)

**Statement.**
**Nelder-Mead method**. This method is appropriate for potentially non-differentiable functions $f(x)$. It is a direct search method, also called the **downhill simplex** method.

Recall, $m$ is the dimension of $x$. Let $\left\lbrace x _ {1}, \ldots, x _ {m+1}\right\rbrace$ be a set of linearly independent **testpoints** arranged in a **simplex**, meaning that none are in the interior of their convex hull. For example, when $m=2$ the set $\left\lbrace x _ {1}, x _ {2}, x _ {3}\right\rbrace$ should be the vertices of a triangle. The set is updated by replacing the highest point with a reflected point. This is achieved by applying the following operations.

1. **Order** the elements so that $f\left(x _ {1}\right) \leq f\left(x _ {2}\right) \leq \cdots \leq f\left(x _ {m+1}\right)$.

   The goal is to discard the highest point $x _ {m+1}$ and replace it by a better point.

2. Calculate $c=m^{-1} \sum _ {i=1}^{m} x _ {i}$, the **center point** of the best $m$ points. For example, when $m=3$ the center point is the midpoint of the side opposite the highest point.
3. **Reflect** $x _ {m+1}$ across $c$, by setting $x _ {r}=2 c-x _ {m+1}$. The idea is to go the opposite direction of the current highest point.

   If $f\left(x _ {1}\right) \leq f\left(x _ {r}\right) \leq f\left(x _ {m}\right)$ then replace $x _ {m+1}$ with $x _ {r}$. Retun to step 1 and repeat.

4. If $f\left(x _ {r}\right) \leq f\left(x _ {1}\right)$ then compute the **expanded** point $x _ {e}=2 x _ {r}-c$. Replace $x _ {m+1}$ with either $x _ {e}$ or $x _ {r}$, depending if $f\left(x _ {e}\right) \leq f\left(x _ {r}\right)$ or conversely. The idea is to expand the simplex if it produces a greater improvement. Return to step 1 and repeat.
5. Compute the **contracted** point $x _ {c}=\left(x _ {m+1}+c\right) / 2$. If $f\left(x _ {c}\right) \leq f\left(x _ {m+1}\right)$ then replace $x _ {m+1}$ with $x _ {c}$. Return to step 1 and repeat. The idea is that reflection did not result in an improvement so reduce the size of the simplex.
6. **Shrink** all points but $x _ {1}$ by the rule $x _ {i}=\left(x _ {i}+x _ {1}\right) / 2$. Return to step 1 and repeat. This step only arises in extreme cases.

The operations are repeated until a stopping rule is reached, at which point the lowest value $x _ {1}$ is taken as the output.

Nelder-Mead is suitable for non-differentiable or difficult-to-optimize functions. It is computationally slow, especially in high dimensions. It is not guarenteed to converge, and can converge to a local minimum rather than the global minimum.

**Note (printed slip).** Step 2 gives m = 3 for the midpoint of the side opposite the worst point, a description of the triangle in dimension m = 2.

**Note (addendum).** The text calls the m + 1 testpoints in m dimensions linearly independent. This is impossible for m + 1 vectors in that space, while the vertices of a nondegenerate simplex are affinely independent.

**Note (addendum).** Step 5 places “Return to step 1 and repeat” after the conditional contraction, without qualifying the return. Taken literally this makes step 6 unreachable when the contraction fails, precisely the case that needs the shrink.

**Note (addendum).** Mathematical completion: Beyond affine independence of $\lbrace x _ {1}, \dots, x _ {m+1}\rbrace$ ($\det[x _ {2} - x _ {1}, \dots, x _ {m+1} - x _ {1}] \ne 0$, preserved in exact arithmetic since reflection, expansion, contraction, and shrink scale simplex volume by ${1}, 2, 1/2$, and $2^{-m}$) and qualifying step 5 so step 6 executes when contraction fails, standard Nelder–Mead (Lagarias et al. (1998)) enforces *strict* acceptance inequalities ($f(x _ {1}) \le f(x _ {r}) \lt f(x _ {m})$ in step 3; $f(x _ {r}) \lt f(x _ {1})$ and $f(x _ {e}) \lt f(x _ {r})$ in step 4; $f(x _ {c}) \lt f(x _ {m+1})$ in step 5, distinguishing outside contraction $x _ {o c} = (c + x _ {r})/2$ when $f(x _ {m}) \le f(x _ {r}) \lt f(x _ {m+1})$ from inside contraction $x _ {i c} = (c + x _ {m+1})/2$ when $f(x _ {r}) \ge f(x _ {m+1}){}$) to prevent $\text{period-}{2}$ reflection cycling on ties. Even with strict rules, while convergence holds in dimension $m = 1$ on strictly convex $f$ with bounded level sets (Lagarias et al. (1998, Theorem 4.1)), McKinnon (1998) constructed a $C^{2}$ *strictly convex* function on $ℝ^{2}$ ($f(x _ {1}, x _ {2}) = \theta\phi x _ {1}^{2} + x _ {2} + x _ {2}^{2}$ for $\theta = 6, \phi = 60$) on which Nelder–Mead repeatedly contracts along $x _ {1}$ and converges to $(0, 0)$ where $\nabla f(0, 0) = (0, 1)^{\prime} \ne 0$. Consequently, for structured nonsmooth convex econometric problems one uses guaranteed convex solvers instead — linear programming / interior-point methods for LAD and quantile regression (`hansen_2022_econometrics :: Definition (24.3 LAD estimator)` and `hansen_2022_econometrics :: Definition (24.6 quantile regression estimator)`) and coordinate descent, proximal soft-thresholding, or LARS for Lasso (`hansen_2022_econometrics :: Definition (29.8 Lasso estimator)`, `hansen_2022_econometrics :: Result (29.8 Lasso under orthogonal regressors)`, and `hansen_2022_econometrics :: Procedure (29.10 modified LARS algorithm for Lasso path)`).

**Note.** Section 12.6 Minimization in Multiple Dimensions. Source passage: Ch_12/Ch_12.md, lines 593-610, 624-624; manuscript p. 264-266.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Lagarias, Jeffrey C., James A. Reeds, Margaret H. Wright, and Paul E. Wright (1998): “Convergence properties of the Nelder-Mead simplex method in low dimensions,” *SIAM Journal on Optimization*, 9, 112-147. · [DOI 10.1137/s1052623496303470](https://doi.org/10.1137/s1052623496303470) (3) McKinnon, Ken I. M. (1998): “Convergence of the Nelder-Mead simplex method to a nonstationary point,” *SIAM Journal on Optimization*, 9, 148-158. · [DOI 10.1137/s1052623496303482](https://doi.org/10.1137/s1052623496303482)
