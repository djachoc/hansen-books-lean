[Econometrics: records](../README.md) / [`ch17`](README.md)

### Procedure (17.27 two-step residual regression for unbalanced two-way fixed effects)

**Depends on:** Definition (17.8 within transformation and demeaning operators), Definition (17.27 two-way error component model and two-way within estimator)

**Statement.**
The second computational approach is to eliminate the time effects by residual regression. This is done by the following steps. First, subtract individual-specific means for (17.67). This yields

$$
    \dot{Y} _ {i t}=\dot{X} _ {i t}^{\prime} \beta+\dot{\tau} _ {t}^{\prime} v+\dot{\varepsilon} _ {i t} .
$$

Second, regress $\dot{Y} _ {i t}$ on $\dot{\tau} _ {t}$ to obtain a residual $\ddot{Y} _ {i t}$ and regress each element of $\dot{X} _ {i t}$ on $\dot{\tau} _ {t}$ to obtain a residual $\ddot{X} _ {i t}$. Third, regress $\ddot{Y} _ {i t}$ on $\ddot{X} _ {i t}$ to obtain the within estimator of $\beta$. These steps eliminate the fixed effects $v _ {t}$ so the estimator is invariant to their value. What is important about this two-step procedure is that the second step is not a within transformation across the time index but rather standard regression.

**Referenced equations:**

$$
    Y _ {i t}=X _ {i t}^{\prime} \beta+\tau _ {t}^{\prime} v+u _ {i}+\varepsilon _ {i t} . \qquad (17.67)
$$

**Note (addendum).** Mathematical completion (exact FWL equivalence, bipartite connectivity rank condition, and degrees of freedom): Let $𝑫 \in ℝ^{n \times N}$ and $𝑻 _ {\mathrm{dum}} \in ℝ^{n \times T}$ denote the individual and time indicator matrices on an arbitrary unbalanced panel ($n = \sum _ {i=1}^{N} T _ {i}$). Because $𝑫𝟏 _ {N} = 𝟏 _ {n} = 𝑻 _ {\mathrm{dum}}𝟏 _ {T}$, $\mathop{\mathrm{col}}\nolimits(𝑫) \cap \mathop{\mathrm{col}}\nolimits(𝑻 _ {\mathrm{dum}})$ always has dimension at least ${1}$ (and equals $C$, the number of connected components of the bipartite individual–time observation graph $𝒢 = (\lbrace1, \dots, N\rbrace \sqcup \lbrace1, \dots, T\rbrace, \lbrace(i, t): t \in S _ {i}\rbrace)$; Abowd, Kramarz and Margolis (1999)), so $\dot{𝑻} := 𝑴 _ {𝑫}𝑻 _ {\mathrm{dum}}$ has $\dot{𝑻}𝟏 _ {T} = 𝟎$ and $\mathop{\mathrm{rank}}\nolimits(\dot{𝑻}) = T - C$ (assuming $T _ {i} \ge 1$ and $N _ {t} \ge 1$ for all $i, t$; $C = 1$ when $𝒢$ is connected, in which case dropping one baseline column from $\tau _ {t}$ makes the remaining $T - 1$ columns of $\dot{𝑻} _ {-1}$ full column rank, or else the Moore–Penrose pseudoinverse $(\dot{𝑻}^{\prime}\dot{𝑻})^{+}$ defines the unique orthogonal projector $𝑷 _ {\dot{𝑻}} = \dot{𝑻}(\dot{𝑻}^{\prime}\dot{𝑻})^{+}\dot{𝑻}^{\prime}$). Since $\mathop{\mathrm{col}}\nolimits(\dot{𝑻}) \subseteq \mathop{\mathrm{col}}\nolimits(𝑴 _ {𝑫})$, we have $𝑴 _ {𝑫}𝑷 _ {\dot{𝑻}} = 𝑷 _ {\dot{𝑻}}𝑴 _ {𝑫} = 𝑷 _ {\dot{𝑻}}$, so $𝑴 _ {𝑫,𝑻} := (𝑰 _ {n} - 𝑷 _ {\dot{𝑻}})𝑴 _ {𝑫} = 𝑴 _ {𝑫} - 𝑷 _ {\dot{𝑻}}$ is symmetric idempotent and equals the exact orthogonal projector onto $\mathop{\mathrm{col}}\nolimits([𝑫, 𝑻 _ {\mathrm{dum}}])^{\perp}$ of rank $n - N - T + C$. Provided $\ddot{𝑿}^{\prime}\ddot{𝑿} = 𝑿^{\prime}𝑴 _ {𝑫,𝑻}𝑿 \gt 𝟎$ (hence $n - N - T + C \ge k$), `Theorem 3.5` guarantees that step 3 OLS $(\ddot{𝑿}^{\prime}\ddot{𝑿})^{-1}\ddot{𝑿}^{\prime}\ddot{𝒀}$ equals the joint two-way LSDV slope on (17.67) identically (note that classical standard errors from step 3 alone must adjust residual degrees of freedom from $n - k$ to $n - N - T + C - k$, and under fixed $T$ as $N \to \infty$ with connected $𝒢$, the $T - 1$ time-dummy slopes are $\sqrt{N}$-consistent so individual-clustered CRVE (17.39) on (17.67) remains consistent without $T$-clustering when $v _ {t}$ captures all common shocks).

**Note.** Section 17.27 Two-Way Error Components. Source passage: Ch_17/Ch_17.md, lines 1400-1406; manuscript p. 631.

**Note (references).** (1) Abowd, John M., Francis Kramarz, and David N. Margolis (1999): “High wage workers and high wage firms,” *Econometrica*, 67, 251-333. · [DOI 10.1111/1468-0262.00020](https://doi.org/10.1111/1468-0262.00020)
