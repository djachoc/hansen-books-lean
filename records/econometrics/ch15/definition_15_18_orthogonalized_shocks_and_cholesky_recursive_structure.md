[Econometrics: records](../README.md) / [`ch15`](README.md)

### Definition (15.18 orthogonalized shocks and Cholesky recursive structure)

**Depends on:** Definition (15.3 multivariate linear projection and innovations), Definition 15.1

**Statement.**
The natural solution is to orthogonalize the innovations so that they are uncorrelated and then view the orthogonalized errors as the fundamental "shocks". Recall that $e _ {t}$ is mean zero with covariance matrix $\Sigma$. We can factor $\Sigma$ into the product of an $m \times m$ matrix $𝑩$ with its transpose $\Sigma=𝑩 𝑩^{\prime}$. The matrix $𝑩$ is called a "square root" of $\Sigma$. (See Section A.13.) Define $\varepsilon _ {t}=𝑩^{-1} e _ {t}$. The random vector $\varepsilon _ {t}$ has mean zero and covariance matrix $𝑩^{-1} \Sigma 𝑩^{-1 \prime}=𝑩^{-1} 𝑩 𝑩^{\prime} 𝑩^{-1 \prime}=𝑰 _ {m}$. The elements $\varepsilon _ {t}=\left(\varepsilon _ {1 t}, \ldots, \varepsilon _ {m t}\right)$ are mutually uncorrelated. We can write the innovations as a function of the orthogonalized errors as

$$
    e _ {t}=𝑩 \varepsilon _ {t} . \qquad (15.15)
$$

To distinguish $\varepsilon _ {t}$ from $e _ {t}$ we will typically call $\varepsilon _ {t}$ the "orthogonalized shocks" or more simply as the "shocks" and continue to call $e _ {t}$ the "innovations".

When $m\gt1$ there is not a unique square root matrix $𝑩$ so there is not a unique orthogonalization. The most common choice (and was originally advocated by Sims (1980)) is the Cholesky decomposition (see Section A.16). This sets $𝑩$ to be **lower triangular**, meaning that it takes the form

$$
    𝑩=\left[\begin{array}{ccc}
    b _ {11} & 0 & 0 \cr
    b _ {21} & b _ {22} & 0 \cr
    b _ {31} & b _ {32} & b _ {33}
    \end{array}\right]
$$

with non-negative diagonal elements. We can write the Cholesky decomposition of a matrix $𝑨$ as $𝑪=$ $\mathop{\mathrm{chol}}\nolimits(𝑨)$ which means that $𝑨=𝑪 𝑪^{\prime}$ with $𝑪$ lower triangular. We thus set

$$
    𝑩=\mathop{\mathrm{chol}}\nolimits(\Sigma) . \qquad (15.16)
$$

Equivalently, the innovations are related to the orthogonalized shocks by the equations

$$
    \begin{aligned}
    & e _ {1 t}=b _ {11} \varepsilon _ {1 t} \cr
    & e _ {2 t}=b _ {21} \varepsilon _ {1 t}+b _ {22} \varepsilon _ {2 t} \cr
    & e _ {3 t}=b _ {31} \varepsilon _ {1 t}+b _ {31} \varepsilon _ {2 t}+b _ {33} \varepsilon _ {3 t} .
    \end{aligned}
$$

This structure is **recursive**. The innovation $e _ {1 t}$ is a function only of the single shock $\varepsilon _ {1 t}$. The innovation $e _ {2 t}$ is a function of the shocks $\varepsilon _ {1 t}$ and $\varepsilon _ {2 t}$, and the innovation $e _ {3 t}$ is a function of all three shocks. Another way of looking at the structure is that the first shock $\varepsilon _ {1 t}$ affects all three innovationa, the second shock $\varepsilon _ {2 t}$ affects $e _ {2 t}$ and $e _ {3 t}$, and the third shock $\varepsilon _ {3 t}$ only affects $e _ {3 t}$.

A recursive structure is an exclusion restriction. The recursive structure excludes $\varepsilon _ {2 t}$ and $\varepsilon _ {3 t}$ contemporeneously affecting $e _ {1 t}$, and excludes $\varepsilon _ {3 t}$ contemporeneously affecting $e _ {2 t}$.

When using the Cholesky decomposition the recursive structure is determined by the ordering of the variables in the system. The order matters and is the key identifying assumption. We will return to this issue later.

Finally, we mention that the system (15.15) is equivalent to the system

$$
    𝑨 e _ {t}=\varepsilon _ {t} \qquad (15.17)
$$

where $𝑨=𝑩^{-1}$ is lower triangular when $𝑩$ is lower triangular. The representation (15.15) is more convenient, however, for most of our purposes.

**Referenced equations:**

$$
    \Sigma=𝔼\left[e _ {t} e _ {t}^{\prime}\right] . \qquad (15.6)
$$

**Note (printed slip).** In the three-variable recursive system, the third equation prints $e _ {3t} = b _ {31} \varepsilon _ {1t} + b _ {31} \varepsilon _ {2t} + b _ {33} \varepsilon _ {3t}$; read $b _ {32} \varepsilon _ {2t}$ for the second term.

**Note (addendum).** Mathematical completion: Defining $\varepsilon _ t = 𝑩^{-1}e _ t$ with $\mathop{\mathrm{var}}\nolimits[\varepsilon _ t] = 𝑰 _ m$ and unique lower-triangular Cholesky factor $𝑩 = \mathop{\mathrm{chol}}\nolimits(\Sigma)$ requires **strict positive definiteness** ${\Sigma \gt 0}$ (`Definition (A.16 Cholesky decomposition)`), under which $𝑩$ is uniquely determined with **strictly positive** diagonal entries $b _ {ii} \gt 0$ ($i = 1, \dots, m$) and $\det 𝑩 = \prod _ {i=1}^m b _ {ii} = (\det\Sigma)^{1/2} \gt 0$ (if ${\Sigma \ge 0}$ is singular, $𝑩^{-1}$ does not exist and Cholesky factors need not be unique). For ${\Sigma \gt 0}$, the complete equivalence class of real $m \times m$ square roots satisfying $\widetilde{𝑩}\widetilde{𝑩}^{\prime} = \Sigma$ is $\widetilde{𝑩} = \mathop{\mathrm{chol}}\nolimits(\Sigma)𝑸$ as $𝑸$ ranges over the orthogonal group $O(m) = \lbrace 𝑸 \in ℝ^{m \times m} : 𝑸𝑸^{\prime} = 𝑰 _ m\rbrace$ of dimension $m(m - 1)/2$ (Arias, Rubio-Ramírez, and Waggoner (2018, Section 2.2)). Permuting the variable order to $𝑷Y _ t$ for a permutation matrix $𝑷 \ne 𝑰 _ m$ replaces $𝑩$ by $𝑷^{\prime}\mathop{\mathrm{chol}}\nolimits(𝑷\Sigma 𝑷^{\prime})$, which differs from $𝑩$ whenever $\Sigma$ is non-diagonal; an ordering-invariant non-structural alternative is the Generalized IRF $\psi _ j^g(h) = \sigma _ {jj}^{-1/2}\Theta _ h \Sigma 𝒆 _ j$ of Pesaran and Shin (1998, Proposition 3.1), which coincides with the first Cholesky column ($j = 1$) and coincides with column $j \gt 1$ iff $\sigma _ {ij} = 0$ for all $i \lt j$.

**Note.** Section 15.18 Orthogonalized Shocks. Source passage: Ch_15/Ch_15.md, lines 624-670; manuscript p. 527-528.

**Note (references).** (1) Arias, J. E., Rubio-Ramírez, J. F. and Waggoner, D. F. (2018). "Inference based on structural vector autoregressions identified with sign and zero restrictions: Theory and applications." Econometrica 86(2), 685–720. · [DOI 10.3982/ECTA14468](https://doi.org/10.3982/ECTA14468) (2) Pesaran, H. H. and Shin, Y. (1998). "Generalized impulse response analysis in linear multivariate models." Economics Letters 58(1), 17–29. · [DOI 10.1016/S0165-1765(97)00214-0](https://doi.org/10.1016/S0165-1765(97)00214-0) (3) Sims, Christopher A. (1980): “Macroeconomics and reality,” *Econometrica*, 48, 1-48. · [DOI 10.2307/1912017](https://doi.org/10.2307/1912017)
