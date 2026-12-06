[Econometrics: records](../README.md) / [`ch29`](README.md)

### Definition (29.12 best sparse approximation and error)

**Depends on:** Definition (29.4 vector p-norms and 0-norm), Definition (29.11 sparse high-dimensional projection model), Definition (29.11 Lasso regression fit)

**Statement.**
Once again take the high-dimensional regression model (29.11) but do not assume that $\beta$ necessarily has a sparse structure. Instead, view a sparse model as an approximation. For each integer $K\gt0$ let $B _ {K}=$ $\left\lbrace b \in ℝ^{p}:\Vert b\Vert _ {0}=K\right\rbrace$ be the set of vectors with $K$ non-zero elements. Define the best sparse approximation

$$
    \beta _ {K}=\underset{b \in B _ {K}}{\mathop{\mathrm{argmin}}\nolimits}\left\Vert 𝑸 _ {n}(\beta-b)\right\Vert _ {\infty}
$$

with associated approximation error

$$
    r _ {K}=\left\Vert 𝑸 _ {n}\left(\beta-\beta _ {K}\right)\right\Vert _ {\infty} .
$$

**Referenced equations:**

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e \cr
    𝔼[X e] & =0 \qquad (29.11)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: For $1 \le K \le p$, the $\text{exact-}K$ set $B _ {K} = \lbrace b \in ℝ^{p} : \Vert b\Vert _ {0} = K\rbrace$ is *not* closed in $ℝ^{p}$, so $\mathop{\mathrm{argmin}}\nolimits _ {b \in B _ {K}} \Vert 𝑸 _ {n}(\beta - b)\Vert _ {\infty}$ can fail to exist when $\Vert\beta\Vert _ {0} \lt K$ (for example, if $p = 2$, $𝑸 _ {n} = 𝑰 _ {2}$, $\beta = (1, 0)^{\prime}$, and $K = 2$, then $\inf _ {b \in B _ {2}}\Vert\beta - b\Vert _ {\infty} = 0$ is approached along $b = (1, \varepsilon)^{\prime}$ as ${\varepsilon \downarrow 0}$ but never attained on $B _ {2}$ since $b _ {2} \ne 0$). Replacing $B _ {K}$ by its closure $\overline{B} _ {K} := \lbrace b \in ℝ^{p} : \Vert b\Vert _ {0} \le K\rbrace$—a finite union of $\binom{p}{K}$ coordinate subspaces $ℝ^{S}$ ($\vert S\vert = K$)—guarantees that an attained minimizer $\beta _ {K} \in \overline{B} _ {K}$ always exists (as the best of $\binom{p}{K}$ feasible polyhedral linear programs $\min _ {\mathop{\mathrm{supp}}\nolimits(b) \subseteq S}\Vert 𝑸 _ {n}(\beta - b)\Vert _ {\infty}$) and ensures $r _ {K}$ is monotonically nonincreasing in $K$. Note also that Belloni, Chen, Chernozhukov, and Hansen (2012, Condition ASM) measure approximate sparsity in the $L^{2}(ℙ _ {n})$ regression norm $\min _ {\Vert b\Vert _ {0} \le K}((\beta - b)^{\prime}𝑸 _ {n}(\beta - b))^{1/2}$ rather than the normal-equation $\ell _ {\infty}$ residual $\Vert 𝑸 _ {n}(\beta - b)\Vert _ {\infty}$.

**Note.** Section 29.12 Approximate Sparsity. Source passage: Ch_29/Ch_29.md, lines 505-515; manuscript p. 937.

**Note (references).** (1) Belloni, Alexandre, Daniel Chen, Victor Chernozhukov, and Christian B. Hansen (2012): “Sparse models and methods for optimal instruments with an application to eminent domain,” *Econometrica*, 80, 2369-2429. · [DOI 10.3982/ecta9626](https://doi.org/10.3982/ecta9626)
