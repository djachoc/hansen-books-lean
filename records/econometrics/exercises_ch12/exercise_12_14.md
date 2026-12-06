[Econometrics: records](../README.md) / [`exercises_ch12`](README.md)

### Exercise 12.14

**Depends on:** Definition (12.5 included and excluded exogenous variables and identification order), Definition (12.12 two-stage least squares estimator), Definition (12.12 projection-matrix and fitted-value representations of 2SLS)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.14** Take the linear instrumental variables equation $Y _ {1}=Z _ {1}^{\prime} \beta _ {1}+Y _ {2}^{\prime} \beta _ {2}+e$ with $𝔼[Z e]=0$ where $Z _ {1}$ is $k _ {1} \times 1, Y _ {2}$ is $k _ {2} \times 1$, and $Z$ is ${\ell \times 1}$, with $\ell \geq k=k _ {1}+k _ {2}$. The sample size is $n$. Assume that $𝑸 _ {Z Z}=$ $𝔼\left[Z Z^{\prime}\right]\gt0$ and $Q _ {Z X}=𝔼\left[Z X^{\prime}\right]$ has full rank $k$.

Suppose that only $\left(Y _ {1}, Z _ {1}, Z _ {2}\right)$ are available and $Y _ {2}$ is missing from the dataset.

Consider the 2SLS estimator $\widehat{\beta} _ {1}$ of $\beta _ {1}$ obtained from the misspecified IV regression of $Y _ {1}$ on $Z _ {1}$ only, using $Z _ {2}$ as an instrument for $Z _ {1}$.

(a) Find a stochastic decomposition $\widehat{\beta} _ {1}=\beta _ {1}+b _ {1 n}+r _ {1 n}$ where $r _ {1 n}$ depends on the error $e$ and $b _ {1 n}$ does not depend on the error $e$.
(b) Show that $r _ {1 n} \rightarrow _ {p} 0$ as $n \rightarrow \infty$.
(c) Find the probability limit of $b _ {1 n}$ and $\widehat{\beta} _ {1}$ as $n \rightarrow \infty$.
(d) Does $\widehat{\beta} _ {1}$ suffer from "omitted variables bias"? Explain. Under what conditions is there no omitted variables bias?
(e) Find the asymptotic distribution as $n \rightarrow \infty$ of $\sqrt{n}\left(\widehat{\beta} _ {1}-\beta _ {1}-b _ {1 n}\right)$.

**Note (addendum).** Mathematical completion (problem hypotheses): **Omitted dimension and rank conditions for the misspecified regression**: Regressing $Y _ {1}$ on $Z _ {1} \in ℝ^{k _ {1}}$ by 2SLS using *only* $Z _ {2} \in ℝ^{\ell _ {2}}$ as the instrument vector additionally requires **$\ell _ {2} \ge k _ {1}$** and **$\mathop{\mathrm{rank}}\nolimits(𝔼[Z _ {2}Z _ {1}^{\prime}]) = k _ {1}$**—neither of which is implied by the stated assumptions $\ell _ {1} + \ell _ {2} \ge k _ {1} + k _ {2}$, $𝑸 _ {ZZ} \gt 0$, and $\mathop{\mathrm{rank}}\nolimits(𝑸 _ {ZX}) = k$ (for instance, if $Z _ {1}$ and $Z _ {2}$ are uncorrelated, $𝔼[Z _ {2}Z _ {1}^{\prime}] = 0$ even when `Assumption 12.1` holds!). Assume further an i.i.d. sample $(Y _ {1i}, Y _ {2i}, Z _ {1i}, Z _ {2i}) _ {i=1}^{n}$ with $𝔼[Y _ {1}^{2}], 𝔼\Vert Y _ {2}\Vert^{2}, 𝔼\Vert Z\Vert^{2} \lt \infty$ in parts (b)–(d), strengthened in part (e) to $𝔼[Y _ {1}^{4}], 𝔼\Vert Y _ {2}\Vert^{4}, 𝔼\Vert Z\Vert^{4} \lt \infty$ and $𝔼[Z _ {2}Z _ {2}^{\prime}e^{2}] \gt 0$.

**Note.** Section 12.43 Exercises. Source passage: Ch_12/Ch_12.md, lines 3563-3573; manuscript p. 409.
