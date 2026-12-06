[Econometrics: records](../README.md) / [`ch15`](README.md)

### Procedure (15.26 sequential IV check for SVAR identification)

**Depends on:** Definition (15.25 structural VAR with short-run restrictions and structural IRF)

**Statement.**
The coefficient matrices $𝑨$ and $𝑩$ in (15.21) are identified if they can be uniquely solved from (15.23). This is a set of $m(m+1) / 2$ unique equations so the total number of free coefficients in $𝑨$ and $𝑩$ cannot be larger than $m(m+1) / 2$, e.g., 6 when $m=3$. This is the order condition for identification. It is necessary, but not sufficient. It is easy to write down restrictions which satisfy the order condition but do not produce an identified system.

It is difficult to see if the system is identified simply by looking at the restrictions (except in the recursive case, which is relatively straightforward to identify). An intuitive way of verifying identification is to use our knowledge of instrumental variables. We can identify the equations sequentially, one at a time, or in blocks, using the metaphor of instrumental variables.

The general technique is as follows. Start by writing out the system imposing all restrictions and absorbing the diagonal elements of $𝑩$ into the shocks (so that they are still uncorrelated but have non-unit variances). For the Blanchard-Perotti (2002) example, this is

$$
    \begin{aligned}
    & e _ {1 t}=\varepsilon _ {1 t} \cr
    & e _ {2 t}=2.08 e _ {3 t}+b _ {21} \varepsilon _ {1 t}+\varepsilon _ {2 t} \cr
    & e _ {3 t}=-a _ {31} e _ {1 t}-a _ {32} e _ {2 t}+\varepsilon _ {3 t} .
    \end{aligned}
$$

Take the equations one at a time and ask if they can be estimated by instrumental variables using the excluded variables as instruments. Once an equation has been verified as identified then its shock is identified and can be used as an instrument since it is uncorrelated with the shocks in the other equations.

In this example take the equations as ordered. The first equation is identified as there are no coefficients to estimate. Thus $\varepsilon _ {1 t}$ is identified. For the second equation there is one free parameter which can be estimated by least squares of $e _ {2 t}-2.08 e _ {3 t}$ on $\varepsilon _ {1 t}$, which is valid because $\varepsilon _ {1 t}$ and $\varepsilon _ {2 t}$ are uncorrelated. This identifies the second equation and the shock $\varepsilon _ {2 t}$. The third equation has two free parameters and two endogenous regressors so we need two instruments. We can use the shocks $\varepsilon _ {1 t}$ and $\varepsilon _ {2 t}$ as they are uncorrelated with $\varepsilon _ {3 t}$ and are correlated with the variables $e _ {1 t}$ and $e _ {2 t}$. Thus this equation is identified. We deduce that the system is identified.

**Referenced equations:**

$$
    𝑨 e _ {t}=𝑩 \varepsilon _ {t} \qquad (15.21)
$$

$$
    𝑨 \Sigma 𝑨^{\prime}=𝑩 𝑩^{\prime} . \qquad (15.23)
$$

**Note (addendum).** Mathematical completion: Write the restricted system after absorbing $b _ {ii} \ne 0$ into $\widetilde{\varepsilon} _ {it} := b _ {ii}\varepsilon _ {it}$ ($\Sigma _ {\widetilde{\varepsilon}} = \mathop{\mathrm{diag}}\nolimits(\sigma _ 1^2, \dots, \sigma _ m^2) \gt 0$, fixing $b _ {ii} \gt 0$ to recover unit-variance $\varepsilon _ {it} = \widetilde{\varepsilon} _ {it}/\sqrt{\sigma _ i^2}$ without sign ambiguity). Suppose the equations can be ordered $j = 1, \dots, m$ so that equation $j$ takes the form $y _ {(j)t} = \boldsymbol{\theta} _ j^{\prime}W _ {(j)t} + \widetilde{\varepsilon} _ {jt}$, where $y _ {(j)t}$ is a known linear combination of $e _ t$, $W _ {(j)t} \in ℝ^{k _ j}$ stacks the $k _ j$ unrestricted right-hand-side variables (components of $e _ t$ and/or previously identified shocks), and $Z _ {(j)t} := (\widetilde{\varepsilon} _ {1t}, \dots, \widetilde{\varepsilon} _ {j-1,t})^{\prime} \in ℝ^{j-1}$ stacks the already-identified shocks ($k _ 1 = 0$, $k _ j \le j - 1$). Because $𝔼[Z _ {(j)t}\widetilde{\varepsilon} _ {jt}] = 𝟎$ by mutual uncorrelatedness of $\varepsilon _ t$, $\boldsymbol{\theta} _ j$ (and hence $\widetilde{\varepsilon} _ {jt} = y _ {(j)t} - \boldsymbol{\theta} _ j^{\prime}W _ {(j)t}$ and $\sigma _ j^2 = 𝔼[\widetilde{\varepsilon} _ {jt}^2] \gt 0$) is **globally uniquely identified** at step $j$ if and only if the $(j - 1) \times k _ j$ population cross-moment matrix satisfies the full-column-rank relevance condition $\mathop{\mathrm{rank}}\nolimits(𝔼[Z _ {(j)t}W _ {(j)t}^{\prime}]) = k _ j$ (together with overall nonsingularity $\det 𝑨 \ne 0$). Note the scope boundary: this sequential IV algorithm applies whenever there exists a permutation of equations with $k _ j \le j - 1$ for every $j = 1, \dots, m$ (matching the triangularly ordered zero-restriction condition of Rubio-Ramírez, Waggoner, and Zha (2010, Theorem 2)), whereas fully coupled systems in which every equation has at least one free endogenous parameter ($k _ j \ge 1$ for all $j$) have no parameter-free starting equation and must be checked via the system-wide Jacobian rank condition of Lütkepohl (2005, Proposition 9.3) and global uniqueness analysis (Rubio-Ramírez, Waggoner, and Zha (2010, Theorem 1)).

**Note.** Section 15.26 Identification of Structural VARs. Source passage: Ch_15/Ch_15.md, lines 948-964; manuscript p. 537.

**Note (references).** (1) Blanchard, Olivier and Roberto Perotti (2002): “An empirical characterization of the dynamic effects of changes in government spending and taxes on output,” *Quarterly Journal of Economics*, 117, 1329-1368. · [DOI 10.1162/003355302320935043](https://doi.org/10.1162/003355302320935043) (2) Blanchard, Olivier Jean and Roberto Perotti (2002): “An empirical characterization of the dynamic effects of changes in government spending and taxes on output,” *Quarterly Journal of Economics*, 117, 1329-1368. · [DOI 10.1162/003355302320935043](https://doi.org/10.1162/003355302320935043) (3) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1) (4) Rubio-Ramírez, Juan F., Daniel F. Waggoner, and Tao Zha (2010): “Structural vector autoregressions: Theory of identification and algorithms for inference,” *Review of Economic Studies*, 77, 665-696. · [DOI 10.1111/j.1467-937x.2009.00578.x](https://doi.org/10.1111/j.1467-937x.2009.00578.x)
