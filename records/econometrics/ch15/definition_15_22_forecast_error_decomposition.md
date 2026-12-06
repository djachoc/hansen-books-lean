[Econometrics: records](../README.md) / [`ch15`](README.md)

### Definition (15.22 forecast error decomposition)

**Depends on:** Definition (15.4 multivariate Wold lag polynomial), Definition (15.18 orthogonalized shocks and Cholesky recursive structure), Definition (15.19 orthogonalized and cumulative orthogonalized impulse response functions)

**Statement.**
An alternative tool to investigate an estimated VAR is the **forecast error decomposition** which decomposes multi-step forecast error variances by the component shocks. The forecast error decomposition indicates which shocks contribute towards the fluctuations of each variable in the system.

It is defined as follows. Take the moving average representation of the $i^{t h}$ variable $Y _ {i, t+h}$ written as a function of the orthogonalized shocks

$$
    Y _ {i, t+h}=\mu _ {i}+\sum _ {\ell=0}^{\infty} \theta _ {i}(\ell)^{\prime} 𝑩 \varepsilon _ {t+h-\ell} .
$$

The best linear forecast of $Y _ {t+h}$ at time $t$ is

$$
    Y _ {i, t+h \mid t}=\mu _ {i}+\sum _ {\ell=h}^{\infty} \theta _ {i}(\ell)^{\prime} 𝑩 \varepsilon _ {t+h-\ell} .
$$

The $h$-step forecast error is the difference

$$
    Y _ {i, t+h}-Y _ {i, t+h \mid t}=\sum _ {\ell=0}^{h-1} \theta _ {i}(\ell)^{\prime} 𝑩 \varepsilon _ {t+h-\ell} .
$$

The variance of this forecast error is

$$
    \mathop{\mathrm{var}}\nolimits\left[Y _ {i, t+h}-Y _ {i, t+h \mid t}\right]=\sum _ {\ell=0}^{h-1} \mathop{\mathrm{var}}\nolimits\left[\theta _ {i}(\ell)^{\prime} 𝑩 \varepsilon _ {t+h-\ell}\right]=\sum _ {\ell=0}^{h-1} \theta _ {i}(\ell)^{\prime} 𝑩 𝑩^{\prime} \theta _ {i}(\ell) . \qquad (15.18)
$$

To isolate the contribution of the $j^{t h}$ shock, notice that

$$
    e _ {t}=𝑩 \varepsilon _ {t}=b _ {1} \varepsilon _ {1 t}+\cdots+b _ {m} \varepsilon _ {m t} .
$$

Thus the contribution of the $j^{t h}$ shock is $b _ {j} \varepsilon _ {j t}$. Now imagine replacing $𝑩 \varepsilon _ {t}$ in the variance calculation by the $j^{t h}$ contribution $b _ {j} \varepsilon _ {j t}$. This is

$$
    \mathop{\mathrm{var}}\nolimits\left[Y _ {i t+h}-Y _ {i, t+h \mid t}\right]=\sum _ {\ell=0}^{h-1} \mathop{\mathrm{var}}\nolimits\left[\theta _ {i}(\ell)^{\prime} b _ {j} \varepsilon _ {j t+h-\ell}\right]=\sum _ {\ell=0}^{h-1}\left(\theta _ {i}(\ell)^{\prime} b _ {j}\right)^{2} . \qquad (15.19)
$$

Examining (15.18) and using $𝑩=\left[b _ {1}, \ldots, b _ {m}\right]$ we can write (15.18) as

$$
    \mathop{\mathrm{var}}\nolimits\left[Y _ {i, t+h}-Y _ {i, t+h \mid t}\right]=\sum _ {j=1}^{m} \sum _ {\ell=0}^{h-1}\left(\theta _ {i}(\ell)^{\prime} b _ {j}\right)^{2} . \qquad (15.20)
$$

The forecast error decomposition is defined as the ratio of the $j^{t h}$ contribution to the total which is the ratio of (15.19) to (15.20):

$$
    \mathrm{FE} _ {i j}(h)=\frac{\sum _ {\ell=0}^{h-1}\left(\theta _ {i}(\ell)^{\prime} b _ {j}\right)^{2}}{\sum _ {j=1}^{m} \sum _ {\ell=0}^{h-1}\left(\theta _ {i}(\ell)^{\prime} b _ {j}\right)^{2}} .
$$

The $\mathrm{FE} _ {i j}(h)$ lies in $[0,1]$ and varies across $h$. Small values indicate that $\varepsilon _ {j t}$ contributes only a small amount to the variance of $Y _ {i t}$. Large values indicate that $\varepsilon _ {j t}$ contributes a major amount of the variance of $\varepsilon _ {i t}$.

A forecast error decomposition requires orthogonalized innovations. There is no non-orthogonalized version.

The forecast error decomposition can be calculated and displayed in Stata using the `irf` command. The command `irf graph fevd` produces graphs of the forecast error decomposition along with 95\% asymptotic confidence intervals.

**Referenced equations:**

$$
    Y _ {t}=\mu+\sum _ {\ell=0}^{\infty} \Theta _ {\ell} e _ {t-\ell} \qquad (15.3)
$$

$$
    e _ {t}=𝑩 \varepsilon _ {t} . \qquad (15.15)
$$

**Note (printed slip).** Following the definition of $\mathrm{FE} _ {ij}(h)$, the text prints "Large values indicate that $\varepsilon _ {jt}$ contributes a major amount of the variance of $\varepsilon _ {it}$"; read "variance of $Y _ {i t}$" (more precisely, the $h$-step forecast error variance of $Y _ {i,t+h}$).

**Note (addendum).** Mathematical completion: Well-posedness of $\mathrm{FE} _ {ij}(h) \in [0, 1]$ for every horizon $h \ge 1$ and variable $i \in \lbrace1, \dots, m\rbrace$ requires strict positivity of the $h$-step forecast error variance $\mathop{\mathrm{var}}\nolimits[Y _ {i,t+h} - Y _ {i,t+h\vert t}] = \sum _ {\ell=0}^{h-1} \theta _ i(\ell)^{\prime}\Sigma\theta _ i(\ell) \gt 0$, which is guaranteed for all $h \ge 1$ and $i \in \lbrace1, \dots, m\rbrace$ whenever ${\Sigma \gt 0}$ because the $\ell = 0$ term equals $𝒆 _ i^{\prime}\Sigma 𝒆 _ i = \Sigma _ {ii} \gt 0$ (even if ${\Sigma \ge 0}$ has $\Sigma _ {ii} \gt 0$ for all $i$, $\mathrm{FE} _ {ij}(h)$ is well-defined). Because $𝑩𝑩^{\prime} = \sum _ {j=1}^m b _ j b _ j^{\prime} = \Sigma$, summing the numerators over $j = 1, \dots, m$ gives $\sum _ {j=1}^m \sum _ {\ell=0}^{h-1} (\theta _ i(\ell)^{\prime}b _ j)^2 = \sum _ {\ell=0}^{h-1} \theta _ i(\ell)^{\prime}(\sum _ {j=1}^m b _ j b _ j^{\prime})\theta _ i(\ell) = \sum _ {\ell=0}^{h-1} \theta _ i(\ell)^{\prime}\Sigma\theta _ i(\ell)$, confirming the exact partition of unity $\sum _ {j=1}^m \mathrm{FE} _ {ij}(h) = 1$ with $0 \le \mathrm{FE} _ {ij}(h) \le 1$. Notice that $\mathrm{FE} _ {ij}(h)$ is invariant to column sign flips $b _ j \mapsto -b _ j$ (since $(\theta _ i(\ell)^{\prime}b _ j)^2$ is quadratic), whereas replacing $𝑩$ by $𝑩𝑸$ for a non-signed-permutation orthogonal matrix $𝑸 \in O(m)$ changes $\mathrm{FE} _ {ij}(h)$; by contrast, the ordering-invariant Generalized FEVD of Pesaran and Shin (1998) uses $(\theta _ i(\ell)^{\prime}\Sigma 𝒆 _ j)^2/\sigma _ {jj}$ in the numerator, whose shares generally sum to ${\ne 1}$ across $j$ when $\Sigma$ is non-diagonal. Under stationary $\mathop{\mathrm{VAR}}\nolimits(p)$ stability (`Theorem 15.7`), $\lim _ {h \to \infty} \mathrm{FE} _ {ij}(h) = \big(\sum _ {\ell=0}^{\infty} (\theta _ i(\ell)^{\prime}b _ j)^2\big) / \mathop{\mathrm{var}}\nolimits[Y _ {it}]$ decomposes the unconditional variance of $Y _ {i t}$.

**Note.** Here $\theta _ i(\ell)^{\prime}$ denotes the $i^{t h}$ row of $\Theta _ {\ell}$ (written $\theta _ {i\ell}^{\prime}$ in Section 15.19). Section 15.22 Forecast Error Decomposition. Source passage: Ch_15/Ch_15.md, lines 741-741, 746-798; manuscript p. 529-531.

**Note (references).** (1) Pesaran, H. H. and Shin, Y. (1998). "Generalized impulse response analysis in linear multivariate models." Economics Letters 58(1), 17–29. · [DOI 10.1016/S0165-1765(97)00214-0](https://doi.org/10.1016/S0165-1765(97)00214-0)
