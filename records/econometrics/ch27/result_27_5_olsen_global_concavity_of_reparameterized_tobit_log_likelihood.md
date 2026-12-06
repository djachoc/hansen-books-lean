[Econometrics: records](../README.md) / [`ch27`](README.md)

### Result (27.5 Olsen global concavity of reparameterized Tobit log-likelihood)

**Depends on:** Definition (27.3 inverse Mills ratio), Definition (27.5 Tobit maximum likelihood estimator), hansen_2022_probabilitystatistics :: Theorem 5.7

**Regime.** deterministic property of the sample Tobit log-likelihood under Olsen's reparameterization gamma = beta / sigma and nu = 1 / sigma > 0

**Delivers.** global concavity of the reparameterized Tobit log-likelihood ell_n(gamma, nu)

**Statement.**
Computation is improved, as shown by Olsen (1978), if we transform the parameters to $\gamma=\beta / \sigma$ and $v=1 / \sigma$. Then the reparameterized log-likelihood equals

$$
    \ell _ {n}(\gamma, \nu)=\sum _ {Y _ {i}=0} \log \Phi\left(-X _ {i}^{\prime} \gamma\right)+\sum _ {Y _ {i}\gt0} \log (\nu / \sqrt{2 \pi})+\left(-\frac{1}{2}\right) \sum _ {Y _ {i}\gt0}\left(Y _ {i} \nu-X _ {i}^{\prime} \gamma\right)^{2} . \qquad (27.5)
$$

This is the sum of three terms, each of which is globally concave in $(\gamma, \nu)$ (as we now discuss), so $\ell _ {n}(\gamma, \nu)$ is globally concave in $(\gamma, v)$ ensuring global convergence of Newton-based optimizers.

**Proof.**
Indeed, the third term in (27.5) is the negative of a quadratic in $(\gamma, v)$, so is concave. The second term in (27.5) is logarithmic in $\nu$, which is concave. The first term in (27.5) is a function only of $\gamma$ and has second derivative

$$
    \frac{\partial^{2}}{\partial \gamma \partial \gamma^{\prime}} \sum _ {Y _ {i}=0} \log \Phi\left(-X _ {i}^{\prime} \gamma\right)=\sum _ {Y _ {i}=0} X _ {i} X _ {i}^{\prime} \lambda^{\prime}\left(-X _ {i}^{\prime} \gamma\right)
$$

which is negative definite because the Mills ratio satisfies $\lambda^{\prime}(u)\lt0$ (see Theorem 5.7.7 in *Probability and Statistics for Economists*). Hence the first term in (27.5) is concave.

**Note (printed slip).** The passage alternates between Latin italic $v$ (in $\text{'}v = 1/\sigma$', 'concave in $(\gamma, v)$ ensuring', and 'quadratic in $(\gamma, v)$') and Greek $\nu$ (in (27.5), $\text{'}(\gamma, \nu)$', $\text{'}\ell _ n(\gamma, \nu)$', and 'logarithmic in $\nu$') for the same transformed parameter $1/\sigma$.

**Note (addendum).** Mathematical completion: Olsen's (1978) reparameterization $(\gamma, \nu) = (\beta/\sigma, 1/\sigma)$ maps $(\beta, \sigma^{2}) \in ℝ^{k} \times (0, \infty)$ bijectively onto the open convex domain $\Theta _ {\mathrm{Olsen}} := ℝ^{k} \times (0, \infty)$ with smooth inverse $(\beta, \sigma^{2}) = (\gamma/\nu, 1/\nu^{2})$ (`hansen_2022_probabilitystatistics :: Theorem 10.3`). Differentiating $\log\Phi(-X _ {i}'\gamma)$ twice via $\frac{\partial}{\partial\gamma}\log\Phi(-X _ {i}'\gamma) = -\lambda(-X _ {i}'\gamma)X _ {i}$ yields $\frac{\partial^{2}}{\partial\gamma\partial\gamma'}\sum _ {Y _ {i}=0}\log\Phi(-X _ {i}'\gamma) = \sum _ {Y _ {i}=0}\lambda'(-X _ {i}'\gamma)X _ {i}X _ {i}'$, which because $\lambda'(u) = -\lambda(u)(u + \lambda(u)) \in (-1, 0)$ (`hansen_2022_probabilitystatistics :: Theorem 5.7`) is negative semidefinite on $ℝ^{k}$ for every sample (strictly negative definite on $ℝ^{k}$ iff $\lbrace X _ {i} : Y _ {i} = 0\rbrace$ spans $ℝ^{k}$, while its full $(k+1) \times (k+1)$ Hessian in $(\gamma, \nu)$ vanishes on the $\nu$-coordinate). Combining all three terms with $n _ {1} := \sum _ {i=1}^{n}\mathbb{1}\lbrace Y _ {i} \gt 0\rbrace$ gives, for every $d = (d _ {\gamma}', d _ {\nu})' \in ℝ^{k} \times ℝ$, $d'\nabla^{2}\ell _ {n}(\gamma, \nu)d = \sum _ {Y _ {i}=0}\lambda'(-X _ {i}'\gamma)(X _ {i}'d _ {\gamma})^{2} - \frac{n _ {1}}{\nu^{2}}d _ {\nu}^{2} - \sum _ {Y _ {i}\gt0}(Y _ {i}d _ {\nu} - X _ {i}'d _ {\gamma})^{2} \le 0$, establishing global concavity on $ℝ^{k} \times (0, \infty)$; moreover, strict concavity ($d'\nabla^{2}\ell _ {n}(\gamma, \nu)d \lt 0$ for all $d \ne 0$) holds if and only if $n _ {1} \ge 1$ (forcing $d _ {\nu} = 0$ at any zero of the quadratic form) and the full sample design $𝑿 = [X _ {1}, \dots, X _ {n}]'$ has full column rank $k$ (forcing $X _ {i}'d _ {\gamma} = 0$ for all $i = 1, \dots, n$, hence $d _ {\gamma} = 0$; Olsen (1978)). Global convergence of Newton–Raphson further requires existence of an interior maximizer (no separation or exact uncensored fit) and step-size damping to keep ${\nu \gt 0}$, while statistically, concavity on convex $ℝ^{k} \times (0, \infty)$ yields consistency from pointwise LLNs without compact parameter bounds (Newey and McFadden (1994, Theorem 2.7)). By contrast, in the original $(\beta, v)$ parameterization ($v = \sigma^{2} \gt 0$), even when $n _ {1} = n$, $\frac{\partial^{2}}{\partial v^{2}}\ell _ {n}(\beta, v) = \frac{n}{2v^{2}} - \frac{1}{v^{3}}\sum _ {i=1}^{n}(Y _ {i} - X _ {i}'\beta)^{2} \gt 0$ whenever $v \gt \frac{2}{n}\sum _ {i=1}^{n}(Y _ {i} - X _ {i}'\beta)^{2}$, so $\ell _ {n}(\beta, \sigma^{2})$ is never globally concave.

**Note.** The concavity verification immediately follows the statement in Section 27.5. Section 27.5 Tobit Estimator. Source passage: Ch_27/Ch_27.md, lines 184-190; proof lines 191-197; manuscript p. 858.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (3) Olsen, Randall J. (1978): “Note on the uniqueness of the maximum likelihood estimator for the Tobit model,” *Econometrica*, 46, 1211-1215. · [DOI 10.2307/1911445](https://doi.org/10.2307/1911445)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch27/TobitLikelihood.lean#L42-L79)
