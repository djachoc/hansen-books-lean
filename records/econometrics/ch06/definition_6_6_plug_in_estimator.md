[Econometrics: records](../README.md) / [`ch06`](README.md)

### Definition (6.6 plug-in estimator)

**Depends on:** Definition (6.6 smooth function model)

**Statement.**
The parameter $\theta=g(\mu)$ is not a population moment so it does not have a direct moment estimator. Instead, it is common to use a **plug-in estimator** formed by replacing the unknown $\mu$ with its point estimator $\widehat{\mu}$ and then “plugging” this into the expression for $\theta$. The first step is the sample mean $\widehat{\mu}=n^{-1} \sum _ {i=1}^{n} h\left(Y _ {i}\right)$. The second step is the transformation $\widehat{\theta}=g(\widehat{\mu})$. The hat “^” indicates that $\widehat{\theta}$ is a sample estimator of $\theta$.

**Note (addendum).** Mathematical completion: Finite-sample well-posedness and measurability of $\widehat{\mu} = n^{-1}\sum _ {i=1}^{n} h(Y _ {i})$ and $\widehat{\theta} = g(\widehat{\mu})$ require $h : ℝ^{m} \to ℝ^{k}$ to be Borel measurable (with $𝔼\Vert h(Y)\Vert \lt \infty$ so $\mu = 𝔼[h(Y)]$ exists) and require specifying $g$ outside its natural domain when $g : U \to ℝ^{q}$ is defined only on an open subset $U \subsetneq ℝ^{k}$ containing $\mu$: for example, in least squares $\widehat{\beta} = (\frac{1}{n}\sum _ {i=1}^{n} X _ {i}X _ {i}^{\prime})^{-1}(\frac{1}{n}\sum _ {i=1}^{n} X _ {i}Y _ {i})$, the sample design average can be singular with positive probability at finite $n$, so in Lean 4 / `Mathlib` one extends $g$ Borel-measurably to $ℝ^{k}$ (matching `Matrix.inv` returning ${0}$ on singular matrices), leaving asymptotic limits in `Theorem 6.9` and `Theorem 6.10` unchanged because $ℙ[\widehat{\mu} \in U] \to 1$ whenever $\widehat{\mu} \xrightarrow{p} \mu \in U$.

**Note.** The same paragraph gives sample variances and least squares as applications of the model. Section 6.6 Smooth Function Model. Source passage: Ch_06/Ch_06.md, lines 111-111; manuscript p. 159.
