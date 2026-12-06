[Econometrics: records](../README.md) / [`ch29`](README.md)

### Definition (29.11 sparse high-dimensional projection model)

**Depends on:** Definition (29.3 high-dimensional regression)

**Statement.**
The current distribution theory of Lasso estimation is challenging and mostly focused on convergence rates. The results are derived under **sparsity** or **approximate sparsity** conditions, the former restricting the number of non-zero coefficients, and the second restricting how a sparse model can approximate a general parameterization. In this section we provide a basic convergence rate for the Lasso estimator $\widehat{\beta} _ {\text {Lasso }}$ under a mild moment bound on the errors and a sparsity assumption on the coefficients.

The model is the high-dimensional projection framework:

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e \cr
    𝔼[X e] & =0 \qquad (29.11)
    \end{aligned}
$$

where $X$ is $p \times 1$ with $p \gt\gt n$. The true coefficient vector $\beta$ is assumed to be **sparse** in the sense that only a subset of the elements of $\beta$ are non-zero.

**Note (addendum).** Mathematical completion: Well-posedness of $𝔼[X e] = 0$ in (29.11) requires $𝔼\vert X _ {j}e\vert \lt \infty$ for all $j = 1, \dots, p$ (e.g., $\max _ {1 \le j \le p}𝔼[X _ {j}^{2}] \lt \infty$ and $𝔼[e^{2}] \lt \infty$). In the population, $\beta$ is uniquely identified by (29.11) whenever $𝔼[XX^{\prime}] \gt 0$ (even if $p \gt n$ makes the sample Gram matrix $𝑸 _ {n} = n^{-1}𝑿^{\prime}𝑿$ rank-deficient of rank at most $n$), or over $s$-sparse vectors $\lbrace b \in ℝ^{p} : \Vert b\Vert _ {0} \le s\rbrace$ whenever every $2s \times 2s$ principal submatrix of $𝔼[XX^{\prime}]$ is positive definite (cf. Wainwright (2019, Theorem 7.8)).

**Note.** Section 29.11 Asymptotic Theory for the Lasso. Source passage: Ch_29/Ch_29.md, lines 426-437; manuscript p. 934.

**Note (references).** (1) Wainwright, M.J. (2019). "High-Dimensional Statistics: A Non-Asymptotic Viewpoint." Cambridge Series in Statistical and Probabilistic Mathematics 48. Cambridge University Press. · [DOI 10.1017/9781108627771](https://doi.org/10.1017/9781108627771)
