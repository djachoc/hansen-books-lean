[Econometrics: records](../README.md) / [`examples_ch29`](README.md)

### Example (29.12 dense equal-coefficients failure of approximate sparsity)

**Depends on:** Definition (29.12 best sparse approximation and error), Assumption 29.2

**Statement.**
The approximate sparsity condition fails when the regressors cannot be easily ordered. Suppose, for example, that $𝑸 _ {n}=𝑰 _ {p}$ and all elements of $\beta$ have common value $\delta$. In this case $r _ {K}=\delta$ which does not decrease with $K$. In this context Assumption 29.2 does not hold and the convergence results of Belloni, Chen, Chernozhukov, and Hansen (2012) do not apply.

**Note (addendum).** Mathematical completion: Three precision adjustments make the example exact: (1) since $r _ {K} = \Vert 𝑸 _ {n}(\beta - \beta _ {K})\Vert _ {\infty} \ge 0$ is a norm while $\delta \in ℝ$ may be negative, read $r _ {K} = \vert\delta\vert$ (assuming ${\delta \ne 0}$); (2) under $𝑸 _ {n} = 𝑰 _ {p}$ (which as a sample Gram matrix $n^{-1}𝑿^{\prime}𝑿$ requires $p \le n$) and $\beta = \delta 𝟏 _ {p}$, for every $1 \le K \le p - 1$ any $b \in ℝ^{p}$ with $\Vert b\Vert _ {0} \le K$ has at least $p - K \ge 1$ zero entries $j _ {0} \notin \mathop{\mathrm{supp}}\nolimits(b)$, forcing $\Vert 𝑰 _ {p}(\beta - b)\Vert _ {\infty} \ge \vert\delta - 0\vert = \vert\delta\vert$ (attained by setting $b _ {j} = \delta$ on any $K$ indices), so $r _ {K} = \vert\delta\vert$ for all $1 \le K \le p - 1$ (whereas at $K = p$, $b = \beta \in B _ {p}$ gives $r _ {p} = 0$); and (3) in the asymptotic regime $p = p _ {n} \to \infty$ with fixed ${\delta \ne 0}$, $r _ {K} = \vert\delta\vert$ fails to decay as $K \to \infty$, violating `Assumption 29.2` (and even under $\text{unit-}\ell _ {2}$ scaling $\delta _ {n} = p _ {n}^{-1/2}$, the $L^{2}(ℙ _ {n})$ sparse approximation error $\min _ {\Vert b\Vert _ {0} \le K}\Vert\beta - b\Vert _ {2} = \sqrt{1 - K/p _ {n}}$ fails to vanish for any $K = o(p _ {n}){}$).

**Note.** Section 29.12 Approximate Sparsity. Source passage: Ch_29/Ch_29.md, lines 523-523; manuscript p. 937.

**Note (references).** (1) Belloni, Alexandre, Daniel Chen, Victor Chernozhukov, and Christian B. Hansen (2012): “Sparse models and methods for optimal instruments with an application to eminent domain,” *Econometrica*, 80, 2369-2429. · [DOI 10.3982/ecta9626](https://doi.org/10.3982/ecta9626)
