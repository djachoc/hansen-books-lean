[Econometrics: records](../README.md) / [`ch29`](README.md)

### Result (29.22 improved cross-fit remainder bound)

**Depends on:** Theorem 29.3, Theorem 29.5, Procedure (29.22 Double/Debiased Machine Learning estimator)

**Regime.** Independent K-fold sample splitting under the assumptions of Theorem 29.5.

**Delivers.** Improved O_p(sqrt(&#124;&#124;gamma&#124;&#124;\_0 (log p)/n)) stochastic bound on the cross-fit score interaction term.

**Statement.**
The authors argue that the DML estimator has improved sampling performance due to an improved rate of convergence of certain error terms. If we examine the proof of Theorem 29.5, one of the error bounds is (29.44), which shows that

$$
    \left\vert\left(\widehat{\gamma} _ {-k}-\gamma\right)^{\prime} \frac{1}{\sqrt{n}} 𝑿 _ {k}^{\prime} 𝒆 _ {k}\right\vert \leq O _ {p}\left(\Vert\gamma\Vert _ {0} \frac{\log p}{\sqrt{n}}\right)=o _ {p}(1) . \qquad (29.27)
$$

Hence (29.27) is $O _ {p}\left(\sqrt{\Vert\gamma\Vert _ {0} \frac{\log p}{n}}\right)$, which is of smaller order.

**Referenced equations:**

$$
    \begin{aligned}
    \left\vert(\hat{\gamma}-\gamma)^{\prime} \frac{1}{\sqrt{n}} 𝑿^{\prime} 𝒆\right\vert & \leq\Vert\hat{\gamma}-\gamma\Vert _ {1}\left\Vert\frac{1}{\sqrt{n}} 𝑿^{\prime} 𝒆\right\Vert _ {\infty} \cr
    & \leq O _ {p}\left(\Vert\gamma\Vert _ {0} \sqrt{\frac{\log p}{n}}\right) O _ {p}(\sqrt{\log p})=O _ {p}\left(\Vert\gamma\Vert _ {0} \frac{\log p}{\sqrt{n}}\right)=o _ {p}(1) \qquad (29.44)
    \end{aligned}
$$

**Proof.**
Under sample splitting, however, we have an improved rate of convergence. The components $\widehat{\gamma} _ {-k}$ and $𝑿 _ {k}^{\prime} 𝒆 _ {k}$ are independent. Thus the left side of (29.27), conditional on $\widehat{\gamma} _ {-k}$ and $𝑿 _ {k}$, is mean zero and has conditional variance bounded by $\bar{\sigma} _ {e}^{2}\left(\widehat{\gamma} _ {-k}-\gamma\right)^{\prime} \frac{1}{n} 𝑿 _ {k}^{\prime} 𝑿 _ {k}\left(\widehat{\gamma} _ {-k}-\gamma\right)$. This is $O _ {p}\left(\Vert\gamma\Vert _ {0} \frac{\log p}{n}\right)$ by Theorem 29.3.

**Note (addendum).** Mathematical completion: Two subtle points clarify both the printed proof in line 941 and the rate-relaxation discussion in line 943: (1) *Out-of-sample Gram step in line 941*: Applying `Theorem 29.3` on the training complement $A _ {-k}$ directly bounds the *in-sample* fit $(\widehat{\gamma} _ {-k} - \gamma)^{\prime}\bigl((n - n _ {k})^{-1}𝑿 _ {-k}^{\prime}𝑿 _ {-k}\bigr)(\widehat{\gamma} _ {-k} - \gamma) = O _ {p}(\Vert\gamma\Vert _ {0}(\log p)/n)$ and $\Vert\widehat{\gamma} _ {-k} - \gamma\Vert _ {2}^{2} = O _ {p}(\Vert\gamma\Vert _ {0}(\log p)/n)$, whereas line 941 bounds the *out-of-sample* $\text{fold-}k$ quadratic form $(\widehat{\gamma} _ {-k} - \gamma)^{\prime}(n^{-1}𝑿 _ {k}^{\prime}𝑿 _ {k})(\widehat{\gamma} _ {-k} - \gamma)$. Bridging from $A _ {-k}$ to $A _ {k}$ requires either a sparse/cone upper eigenvalue bound $\max _ {b \in B(S _ {\gamma}) \setminus \lbrace0\rbrace} b^{\prime}(n _ {k}^{-1}𝑿 _ {k}^{\prime}𝑿 _ {k})b/\Vert b\Vert _ {2}^{2} = O _ {p}(1)$ or—even more cleanly under i.i.d. sampling with bounded population eigenvalues $\lambda _ {\max}(𝔼[X _ {i}X _ {i}^{\prime}]) \le C _ {X} \lt \infty$—conditioning on $A _ {-k}$ alone (not $𝑿 _ {k}$): since $(X _ {i}, e _ {i}) _ {i \in A _ {k}}$ is independent of $A _ {-k}$ with $𝔼[X _ {i}e _ {i}] = 0$ and $𝔼[e _ {i}^{2} \mid X _ {i}] \le \bar{\sigma} _ {e}^{2}$, $𝔼\bigl[\bigl\vert(\widehat{\gamma} _ {-k} - \gamma)^{\prime}n^{-1/2}𝑿 _ {k}^{\prime}𝒆 _ {k}\bigr\vert^{2} \thinspace\big\vert\thinspace A _ {-k}\bigr] = \frac{n _ {k}}{n}(\widehat{\gamma} _ {-k} - \gamma)^{\prime}𝔼[e _ {i}^{2}X _ {i}X _ {i}^{\prime}] (\widehat{\gamma} _ {-k} - \gamma) \le \bar{\sigma} _ {e}^{2}C _ {X}\Vert\widehat{\gamma} _ {-k} - \gamma\Vert _ {2}^{2} = O _ {p}(\Vert\gamma\Vert _ {0}(\log p)/n)$, whence conditional Markov's inequality (`Chernozhukov et al. (2018, Lemma 6.1)`) yields $O _ {p}(\sqrt{\Vert\gamma\Vert _ {0}(\log p)/n})$. (2) *Does cross-fitting relax sparsity conditions?* In Robinson's score (4.4) used here, the numerator does *not* contain $\sqrt{n}(\widehat{\eta} _ {-k} - \eta)^{\prime}𝑸 _ {n,k}(\widehat{\eta} _ {-k} - \eta)$ (29.43) alone—only the product $\sqrt{n}(\widehat{\gamma} _ {-k} - \gamma)^{\prime}𝑸 _ {n,k}(\widehat{\eta} _ {-k} - \eta)$ and $-\theta\sqrt{n}(\widehat{\gamma} _ {-k} - \gamma)^{\prime}𝑸 _ {n,k}(\widehat{\gamma} _ {-k} - \gamma)$—so cross-fitting relaxes the outcome-equation sparsity requirement from $\Vert\beta\Vert _ {0}(\log p)/\sqrt{n} \to 0$ to $\Vert\beta\Vert _ {0}(\log p)/n \to 0$ plus $\Vert\gamma\Vert _ {0}^{1/2}\Vert\beta\Vert _ {0}^{1/2}(\log p)/\sqrt{n} \to 0$ (and using the alternative DML score $\psi(W; \theta, \beta, \gamma) = (Y - D\theta - X^{\prime}\beta)(D - X^{\prime}\gamma)$ of Chernozhukov et al. (2018, Theorem 4.1) eq. (4.3) eliminates the $(\widehat{\gamma} _ {-k} - \gamma)^{2}$ term as well, requiring only the product condition $\Vert\beta\Vert _ {0}\Vert\gamma\Vert _ {0}(\log p)^{2}/n \to 0$ alongside $\Vert\beta\Vert _ {0}(\log p)/n \to 0$ and $\Vert\gamma\Vert _ {0}(\log p)/n \to 0$!).

**Note.** The conditional-variance calculation using independence across folds sits immediately before the rate conclusion. Section 29.22 Double/Debiased Machine Learning. Source passage: Ch_29/Ch_29.md, lines 935-939, 942-942; proof lines 941-941; manuscript p. 950.

**Note (references).** (1) Chernozhukov, Victor, Denis Chetverikov, Mert Demirer, Esther Duflo, Christian B. Hansen, Whitney Newey, and James Robins (2018): “Double/debiased machine learning for treatment and structural parameters,” *The Econometrics Journal*, 21, C1-C68. · [DOI 10.1111/ectj.12097](https://doi.org/10.1111/ectj.12097)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch29/CrossFitBound.lean#L52-L165)
