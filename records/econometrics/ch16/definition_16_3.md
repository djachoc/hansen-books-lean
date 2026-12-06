[Econometrics: records](../README.md) / [`ch16`](README.md)

### Definition 16.3

**Depends on:** Definition 16.2

**Statement.**
**Definition 16.3** The vector process $Y _ {t}$ is **full rank** $I(0)$ if its long-run covariance matrix $\Omega$ is positive definite.

**Note (addendum).** Mathematical completion: Implicitly requires $Y _ {t} \in ℝ^{m}$ to be weakly stationary with finite, absolutely summable (or Cesàro-convergent) autocovariance matrices $\Gamma _ {Y}(\ell) = \mathop{\mathrm{cov}}\nolimits(Y _ {t}, Y _ {t-\ell})$ so that $\Omega = \sum _ {\ell=-\infty}^{\infty}\Gamma _ {Y}(\ell) \in ℝ^{m \times m}$ exists and is symmetric ($\Gamma _ {Y}(-\ell) = \Gamma _ {Y}(\ell)^{\prime} \implies \Omega^{\prime} = \Omega$). Then ${\Omega \gt 0}$ is equivalent to requiring that *every* nonzero linear combination $c^{\prime}Y _ {t}$ ($c \in ℝ^{m} \setminus \lbrace0\rbrace$) is scalar $I(0)$ under `Definition 16.2`, because the scalar long-run variance of $c^{\prime}Y _ {t}$ is $c^{\prime}\Omega c \gt 0$. By contrast, componentwise $I(0)$ only enforces $\Omega _ {jj} \gt 0$ for $j = 1, \dots, m$: for example, if $e _ {t} \stackrel{\text{i.i.d.}}{\sim} (0, 1)$ and $Y _ {t} = (e _ {t},\thinspace e _ {t} + \Delta e _ {t})^{\prime}$, both coordinates have $\Omega _ {11} = \Omega _ {22} = 1 \gt 0$ (each is $I(0){}$), yet $(-1, 1)Y _ {t} = \Delta e _ {t}$ is $I(-1)$ so $\Omega = 𝟏 _ {2}𝟏 _ {2}^{\prime}$ has rank ${1}$ and $Y _ {t}$ fails `Definition 16.3`.

**Note.** Strengthens componentwise $I(0)$ for a vector process $Y _ t$ by requiring its long-run covariance matrix $\Omega$ to be strictly positive definite, ruling out cointegrating or over-differenced linear combinations. Section 16.5 Orders of Integration. Source passage: Ch_16/Ch_16.md, lines 239-239; manuscript p. 555.
