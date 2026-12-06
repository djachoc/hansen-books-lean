[Econometrics: records](../README.md) / [`ch29`](README.md)

### Definition (29.8 Lasso estimator)

**Depends on:** Definition (29.4 vector p-norms and 0-norm)

**Statement.**
In the previous section we learned that ridge regression minimizes the sum of squared errors plus a 2-norm penalty on the coefficient vector. Model selection (e.g. Mallows) minimizes the sum of squared errors plus the 0-norm penalty (the number of non-zero coefficients). An intermediate case uses the 1-norm penalty. This was proposed by Tibshirani (1996) and is known as the **Lasso** (for **Least Absolute Shrinkage and Selection Operator**). The least squares criterion with a 1-norm penalty is

$$
    \mathop{\mathrm{SSE}}\nolimits _ {1}(\beta, \lambda)=(𝒀-𝑿 \beta)^{\prime}(𝒀-𝑿 \beta)+\lambda \sum _ {j=1}^{p}\left\vert\beta _ {j}\right\vert=\Vert 𝒀-𝑿 \beta\Vert _ {2}^{2}+\lambda\Vert\beta\Vert _ {1} .
$$

The Lasso estimator is its minimizer

$$
    \widehat{\beta} _ {\text {Lasso }}=\underset{\beta}{\mathop{\mathrm{argmin}}\nolimits} \mathop{\mathrm{SSE}}\nolimits _ {1}(\beta, \lambda) .
$$

Except for special cases the solution must be found numerically. Fortunately, computational algorithms are surprisingly simple and fast. An important property is that when ${\lambda\gt0}$ the Lasso estimator is well-defined even if $p\gt n$.

**Note (addendum).** Mathematical completion: For any $(𝒀, 𝑿) \in ℝ^{n} \times ℝ^{n \times p}$ and ${\lambda \gt 0}$, $\beta \mapsto \mathop{\mathrm{SSE}}\nolimits _ {1}(\beta, \lambda) = \Vert 𝒀 - 𝑿\beta\Vert _ {2}^{2} + \lambda\Vert\beta\Vert _ {1}$ is continuous, convex, and coercive on $ℝ^{p}$ ($\mathop{\mathrm{SSE}}\nolimits _ {1}(\beta, \lambda) \ge \lambda\Vert\beta\Vert _ {1} \to \infty$ as $\Vert\beta\Vert _ {1} \to \infty$, restricting minimizers to the compact $\ell _ {1}$-ball $\lbrace\beta \in ℝ^{p} : \Vert\beta\Vert _ {1} \le \lambda^{-1}\Vert 𝒀\Vert _ {2}^{2}\rbrace$ since $\mathop{\mathrm{SSE}}\nolimits _ {1}(0, \lambda) = \Vert 𝒀\Vert _ {2}^{2}$), so the solution set $ℳ(\lambda) := \mathop{\mathrm{argmin}}\nolimits _ {\beta \in ℝ^{p}} \mathop{\mathrm{SSE}}\nolimits _ {1}(\beta, \lambda)$ is always nonempty, convex, and compact (even when $p \gt n$) and admits a Borel-measurable selector (Aliprantis and Border (2006, Theorem 18.19)). Moreover, by strict convexity of $u \mapsto \Vert 𝒀 - u\Vert _ {2}^{2}$ on $ℝ^{n}$, *every* $\widehat{\beta}^{(1)}, \widehat{\beta}^{(2)} \in ℳ(\lambda)$ produces the *same* fitted vector $𝑿\widehat{\beta}^{(1)} = 𝑿\widehat{\beta}^{(2)}$ and hence the *same* penalty $\Vert\widehat{\beta}^{(1)}\Vert _ {1} = \Vert\widehat{\beta}^{(2)}\Vert _ {1}$ (Tibshirani (2013, Lemma 1)); however, when $\mathop{\mathrm{rank}}\nolimits(𝑿) \lt p$ (in particular $p \gt n$), $\mathop{\mathrm{SSE}}\nolimits _ {1}(\cdot, \lambda)$ is not strictly convex and $ℳ(\lambda)$ need not be a singleton (`Exercise 29.7`) unless the columns of $𝑿$ lie in general position, under which $\widehat{\beta} _ {\mathrm{Lasso}}$ is unique with $\Vert\widehat{\beta} _ {\mathrm{Lasso}}\Vert _ {0} \le \min(n, p)$ (Tibshirani (2013, Lemma 3)).

**Note.** Section 29.8 Lasso. Source passage: Ch_29/Ch_29.md, lines 311-323; manuscript p. 930.

**Note (references).** (1) Aliprantis, Charalambos D. and Kim C. Border (2006): *Infinite Dimensional Analysis: A Hitchhiker’s Guide*, Third Edition, Springer. · [DOI 10.1007/3-540-29587-9](https://doi.org/10.1007/3-540-29587-9) · [ISBN 978-3-540-32696-0](https://openlibrary.org/books/OL9056336M) (2) Tibshirani, Robert (1996): “Regression shrinkage and selection via the lasso,” *Journal of the Royal Statistical Society, Series B*, 58, 267-288. · [DOI 10.1111/j.2517-6161.1996.tb02080.x](https://doi.org/10.1111/j.2517-6161.1996.tb02080.x) (3) Tibshirani, Ryan J. (2013): “The lasso problem and uniqueness,” *Electronic Journal of Statistics*, 7, 1456-1490. · [DOI 10.1214/13-EJS815](https://doi.org/10.1214/13-EJS815)
