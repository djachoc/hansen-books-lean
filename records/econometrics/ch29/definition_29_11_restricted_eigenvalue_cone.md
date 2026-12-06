[Econometrics: records](../README.md) / [`ch29`](README.md)

### Definition (29.11 restricted eigenvalue cone)

**Depends on:** Definition (29.4 vector p-norms and 0-norm), Definition (29.11 sparse high-dimensional projection model)

**Statement.**
Partition $\beta=\left(\beta _ {0}, \beta _ {1}\right)$ where the elements of $\beta _ {0}$ are all 0 and the elements of $\beta _ {1}$ are non-zero. (This partition is a theoretical device and unknown to the econometrician.) Let $b=\left(b _ {0}, b _ {1}\right) \in ℝ^{p}$ be partitioned conformably. Define the cone $B=\left\lbrace b \in ℝ^{p}:\left\Vert b _ {0}\right\Vert _ {1} \leq 3\left\Vert b _ {1}\right\Vert _ {1}\right\rbrace$. This is the set of vectors $b$ such that the sub-vector $b _ {0}$ is not "too large" relative to the sub-vector $b _ {1}$.

**Note (addendum).** Mathematical completion: Writing $S := \mathop{\mathrm{supp}}\nolimits(\beta) = \lbrace j : \beta _ {j} \ne 0\rbrace$ ($\vert S\vert = \Vert\beta\Vert _ {0}$) and $S^{c} := \lbrace1, \dots, p\rbrace \setminus S$, the set $B = \lbrace b \in ℝ^{p} : \Vert b _ {S^{c}}\Vert _ {1} \le 3\Vert b _ {S}\Vert _ {1}\rbrace$ ($ℂ _ {3}(S)$ in Wainwright (2019, Definition 7.12)) is a closed, symmetric, positively and negatively homogeneous cone ($t B = B$ for all $t \ne 0$, with $0 \in B$), but is *not* convex whenever $S \ne \emptyset$ and $S^{c} \ne \emptyset$: for $p = 3$, $S = \lbrace2\rbrace$, $S^{c} = \lbrace1, 3\rbrace$, $u = (3, 1, 0)^{\prime} \in B$ and $v = (3, -1, 0)^{\prime} \in B$ satisfy $\Vert u _ {S^{c}}\Vert _ {1} = 3 = 3\Vert u _ {S}\Vert _ {1}$ and $\Vert v _ {S^{c}}\Vert _ {1} = 3 = 3\Vert v _ {S}\Vert _ {1}$, yet $u + v = (6, 0, 0)^{\prime}$ has $\Vert(u + v) _ {S^{c}}\Vert _ {1} = 6 \gt 0 = 3\Vert(u + v) _ {S}\Vert _ {1}$, so $u + v \notin B$. Note also that if $\beta = 0$ ($S = \emptyset$), then $\Vert b _ {1}\Vert _ {1} = 0$ forces $B = \lbrace0\rbrace$.

**Note.** Section 29.11 Asymptotic Theory for the Lasso. Source passage: Ch_29/Ch_29.md, lines 450-450; manuscript p. 935.

**Note (references).** (1) Wainwright, M.J. (2019). "High-Dimensional Statistics: A Non-Asymptotic Viewpoint." Cambridge Series in Statistical and Probabilistic Mathematics 48. Cambridge University Press. · [DOI 10.1017/9781108627771](https://doi.org/10.1017/9781108627771)
