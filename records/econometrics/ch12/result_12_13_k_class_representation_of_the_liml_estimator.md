[Econometrics: records](../README.md) / [`ch12`](README.md)

### Result (12.13 k-class representation of the LIML estimator)

**Depends on:** Definition (12.12 projection-matrix and fitted-value representations of 2SLS), Definition (12.13 limited information maximum likelihood estimator), Theorem 11.7

**Regime.** deterministic sample algebra; positive-definite denominator matrices and non-zero normalizing coordinate

**Delivers.** equivalence of the least-variance-ratio LIML solution (12.34)-(12.35) and the closed-form k-class expression (12.37) with minimum eigenvalue kappa_hat in (12.36)

**Statement.**
There is an alternative (and traditional) expression for the LIML estimator. Define the minimum obtained in (12.34)

$$
    \widehat{\kappa}=\min _ {\gamma} \frac{\gamma^{\prime} \overrightarrow{𝒀}^{\prime} 𝑴 _ {1} \overrightarrow{𝒀} \gamma}{\gamma^{\prime} \overrightarrow{𝒀}^{\prime} 𝑴 _ {𝒁} \overrightarrow{𝒀} \gamma} \qquad (12.36)
$$

which is the smallest generalized eigenvalue of $\overrightarrow{𝒀}^{\prime} 𝑴 _ {1} \overrightarrow{𝒀}$ with respect to $\overrightarrow{𝒀}^{\prime} 𝑴 _ {𝒁} \overrightarrow{𝒀}$. The LIML estimator can be written as

$$
    \widehat{\beta} _ {\text {liml }}=\left(𝑿^{\prime}\left(𝑰 _ {n}-\widehat{\kappa} 𝑴 _ {𝒁}\right) 𝑿\right)^{-1}\left(𝑿^{\prime}\left(𝑰 _ {n}-\widehat{\kappa} 𝑴 _ {𝒁}\right) 𝒀 _ {1}\right) . \qquad (12.37)
$$

**Referenced equations:**

$$
    \widehat{\gamma}=\underset{\gamma}{\mathop{\mathrm{argmin}}\nolimits} \frac{\gamma^{\prime} \overrightarrow{𝒀}^{\prime} 𝑴 _ {1} \overrightarrow{𝒀} \gamma}{\gamma^{\prime} \overrightarrow{𝒀}^{\prime} 𝑴 _ {𝒁} \overrightarrow{𝒀} \gamma} \qquad (12.34)
$$

$$
    \widehat{\beta} _ {1}=\left(𝒁 _ {1}^{\prime} 𝒁 _ {1}\right)^{-1} 𝒁 _ {1}^{\prime}\left(𝒀 _ {1}-𝒀 _ {2} \widehat{\beta} _ {2}\right) . \qquad (12.35)
$$

**Proof.**
We now derive the expression (12.37). Use the normalization $\gamma^{\prime}=\left[1 \quad -\beta _ {2}^{\prime}\right]$ to write (12.34) as

$$
    \widehat{\beta} _ {2}=\underset{\beta _ {2}}{\mathop{\mathrm{argmin}}\nolimits} \frac{\left(𝒀 _ {1}-𝒀 _ {2} \beta _ {2}\right)^{\prime} 𝑴 _ {1}\left(𝒀 _ {1}-𝒀 _ {2} \beta _ {2}\right)}{\left(𝒀 _ {1}-𝒀 \beta _ {2}\right)^{\prime} 𝑴 _ {𝒁}\left(𝒀 _ {1}-𝒀 _ {2} \beta _ {2}\right)} .
$$

The first-order-condition for minimization is $2 /\left(𝒀 _ {1}-𝒀 _ {2} \widehat{\beta} _ {2}\right)^{\prime} 𝑴 _ {𝒁}\left(𝒀 _ {1}-𝒀 _ {2} \widehat{\beta} _ {2}\right)$ times

$$
    \begin{aligned}
    0 & =𝒀 _ {2}^{\prime} 𝑴 _ {1}\left(𝒀 _ {1}-𝒀 _ {2} \widehat{\beta} _ {2}\right)-\frac{\left(𝒀 _ {1}-𝒀 _ {2} \widehat{\beta} _ {2}\right)^{\prime} 𝑴 _ {1}\left(𝒀 _ {1}-𝒀 _ {2} \widehat{\beta} _ {2}\right)}{\left(𝒀 _ {1}-𝒀 _ {2} \widehat{\beta} _ {2}\right)^{\prime} 𝑴 _ {𝒁}\left(𝒀 _ {1}-𝒀 _ {2} \widehat{\beta} _ {2}\right)} 𝑿 _ {2}^{\prime} 𝑴 _ {𝒁}\left(𝒀 _ {1}-𝒀 _ {2} \widehat{\beta} _ {2}\right) \cr
    & =𝒀 _ {2}^{\prime} 𝑴 _ {1}\left(𝒀 _ {1}-𝒀 _ {2} \widehat{\beta} _ {2}\right)-\widehat{\kappa} 𝑿 _ {2}^{\prime} 𝑴 _ {𝒁}\left(𝒀 _ {1}-𝒀 _ {2} \widehat{\beta} _ {2}\right)
    \end{aligned}
$$

using definition (12.36). Rewriting,

$$
    𝒀 _ {2}^{\prime}\left(𝑴 _ {1}-\widehat{\kappa} 𝑴 _ {𝒁}\right) 𝑿 _ {2} \widehat{\beta} _ {2}=𝑿 _ {2}^{\prime}\left(𝑴 _ {1}-\widehat{\kappa} 𝑴 _ {𝒁}\right) 𝒀 _ {1} . \qquad (12.38)
$$

Equation (12.37) is the same as the two equation system

$$
    \begin{gathered}
    𝒁 _ {1}^{\prime} 𝒁 _ {1} \widehat{\beta} _ {1}+𝒁 _ {1}^{\prime} 𝒀 _ {2} \widehat{\beta} _ {2}=𝒁 _ {1}^{\prime} 𝒀 _ {1} \cr
    𝒀 _ {2}^{\prime} 𝒁 _ {1} \widehat{\beta} _ {1}+\left(𝒀 _ {2}^{\prime}\left(𝑰 _ {n}-\widehat{\kappa} 𝑴 _ {𝒁}\right) 𝒀 _ {2}\right) \widehat{\beta} _ {2}=𝒀 _ {2}^{\prime}\left(𝑰 _ {n}-\widehat{\kappa} 𝑴 _ {𝒁}\right) 𝒀 _ {1} .
    \end{gathered}
$$

The first equation is (12.35). Using (12.35), the second is

$$
    𝒀 _ {2}^{\prime} 𝒁 _ {1}\left(𝒁 _ {1}^{\prime} 𝒁 _ {1}\right)^{-1} 𝒁 _ {1}^{\prime}\left(𝒀 _ {1}-𝒀 _ {2} \widehat{\beta} _ {2}\right)+\left(𝒀 _ {2}^{\prime}\left(𝑰 _ {n}-\widehat{\kappa} 𝑴 _ {𝒁}\right) 𝒀 _ {2}\right) \widehat{\beta} _ {2}=𝒀 _ {2}^{\prime}\left(𝑰 _ {n}-\widehat{\kappa} 𝑴 _ {𝒁}\right) 𝒀 _ {1}
$$

which is (12.38) when rearranged. We have thus shown that (12.37) is equivalent to (12.35) and (12.38) and is thus a valid expression for the LIML estimator.

**Note (printed slip).** In the derivation, the denominator of the normalized objective for $\widehat{\beta} _ 2$ prints $(𝒀 _ 1 - 𝒀\beta _ 2)'$ in its first factor, omitting the subscript ${2}$ on $𝒀 _ 2$.

**Note (addendum).** Mathematical completion: In the printed proof, note that $𝑿 _ {2}$ and $𝒀 _ {2}$ denote the same $n \times k _ {2}$ matrix of endogenous right-hand-side regressors (`Definition (12.4 exogenous regressor and partitioned structural equation)`). Complete rigorization of the equivalence between (12.34)–(12.35) and (12.37): Assume $𝒁^{\prime}𝒁 \gt 0$, $𝑾 _ {𝒁} := \overrightarrow{𝒀}^{\prime}𝑴 _ {𝒁}\overrightarrow{𝒀} \gt 0$, and the strict eigenvalue separation condition $\widehat{\kappa} \lt \widehat{\kappa} _ {22} := \min _ {v \in ℝ^{k _ {2}} \setminus \lbrace0\rbrace} \frac{v^{\prime}𝒀 _ {2}^{\prime}𝑴 _ {1}𝒀 _ {2}v}{v^{\prime}𝒀 _ {2}^{\prime}𝑴 _ {𝒁}𝒀 _ {2}v}$ (since restricting the Rayleigh quotient (12.36) to $\lbrace\gamma _ {1} = 0\rbrace$ cannot lower its minimum, $\widehat{\kappa} \le \widehat{\kappa} _ {22}$ always holds, and strict inequality $\widehat{\kappa} \lt \widehat{\kappa} _ {22}$ is *necessary and sufficient* for the $\widehat{\kappa}$-eigenspace of $(\overrightarrow{𝒀}^{\prime}𝑴 _ {1}\overrightarrow{𝒀}, 𝑾 _ {𝒁})$ to be 1-dimensional with $\widehat{\gamma} _ {1} \neq 0$ and for the $(2, 2)$ matrix $𝑺(\widehat{\kappa}) := 𝒀 _ {2}^{\prime}(𝑴 _ {1} - \widehat{\kappa}𝑴 _ {𝒁})𝒀 _ {2}$ to be strictly positive definite!). Indeed: (1) If $\widehat{\gamma} = (0, v^{\prime})^{\prime} \neq 0$ achieved $\widehat{\kappa}$, then $\widehat{\kappa} \ge \widehat{\kappa} _ {22}$, contradicting $\widehat{\kappa} \lt \widehat{\kappa} _ {22}$; thus every minimizer of (12.34) has $\widehat{\gamma} _ {1} \neq 0$, and rescaling $\gamma = (1, -\beta _ {2}^{\prime})^{\prime}$ uniquely attains the global minimum $\widehat{\kappa}$ at $\widehat{\beta} _ {2} = -\widehat{\gamma} _ {2}/\widehat{\gamma} _ {1}$. (2) Differentiating $R(\beta _ {2}) := N(\beta _ {2})/D(\beta _ {2})$ where $N(\beta _ {2}) := (𝒀 _ {1} - 𝒀 _ {2}\beta _ {2})^{\prime}𝑴 _ {1}(𝒀 _ {1} - 𝒀 _ {2}\beta _ {2})$ and $D(\beta _ {2}) := (𝒀 _ {1} - 𝒀 _ {2}\beta _ {2})^{\prime}𝑴 _ {𝒁}(𝒀 _ {1} - 𝒀 _ {2}\beta _ {2}) \ge \lambda _ {\min}(𝑾 _ {𝒁})(1 + \Vert\beta _ {2}\Vert^{2}) \gt 0$ yields $\nabla _ {\beta _ {2}}R(\beta _ {2}) = -2D(\beta _ {2})^{-1}\big[𝒀 _ {2}^{\prime}𝑴 _ {1}(𝒀 _ {1} - 𝒀 _ {2}\beta _ {2}) - R(\beta _ {2})𝒀 _ {2}^{\prime}𝑴 _ {𝒁}(𝒀 _ {1} - 𝒀 _ {2}\beta _ {2})\big]$; at $\widehat{\beta} _ {2}$, $R(\widehat{\beta} _ {2}) = \widehat{\kappa}$ gives $𝑺(\widehat{\kappa})\widehat{\beta} _ {2} = 𝒀 _ {2}^{\prime}(𝑴 _ {1} - \widehat{\kappa}𝑴 _ {𝒁})𝒀 _ {1}$ in (12.38), which has a *unique* solution because $\widehat{\kappa} \lt \widehat{\kappa} _ {22} \implies v^{\prime}𝑺(\widehat{\kappa})v \ge (\widehat{\kappa} _ {22} - \widehat{\kappa})v^{\prime}𝒀 _ {2}^{\prime}𝑴 _ {𝒁}𝒀 _ {2}v \gt 0$ for all $v \neq 0$ (note: (12.38) at a general generalized eigenvalue $\kappa$ also admits stationary saddle points of $R(\beta _ {2})$, so evaluating specifically at the *minimum* eigenvalue $\widehat{\kappa} \lt \widehat{\kappa} _ {22}$ selects the global MLE!). (3) Finally, using $𝑴 _ {𝒁}𝒁 _ {1} = 0$, the $k \times k$ block matrix $𝑿^{\prime}(𝑰 _ {n} - \widehat{\kappa}𝑴 _ {𝒁})𝑿 = \bigl[\substack{𝒁 _ {1}^{\prime}𝒁 _ {1}\cr 𝒀 _ {2}^{\prime}𝒁 _ {1}}\mkern4mu \substack{𝒁 _ {1}^{\prime}𝒀 _ {2}\cr 𝒀 _ {2}^{\prime}(𝑰 _ {n} - \widehat{\kappa}𝑴 _ {𝒁})𝒀 _ {2}}\bigr]$ has $(1, 1)$ block $𝒁 _ {1}^{\prime}𝒁 _ {1} \gt 0$ and Schur complement $𝒀 _ {2}^{\prime}(𝑰 _ {n} - \widehat{\kappa}𝑴 _ {𝒁})𝒀 _ {2} - 𝒀 _ {2}^{\prime}𝑷 _ {1}𝒀 _ {2} = 𝑺(\widehat{\kappa}) \gt 0$ (block LDU congruence as in the proof of `Result (A.6 partitioned matrix inverse)`, then `Theorem A.4`, part 1), proving that $𝑿^{\prime}(𝑰 _ {n} - \widehat{\kappa}𝑴 _ {𝒁})𝑿$ is strictly positive definite and invertible with unique solution $(\widehat{\beta} _ {1}^{\prime}, \widehat{\beta} _ {2}^{\prime})^{\prime}$ in (12.37). Counterexample when $\widehat{\kappa} = \widehat{\kappa} _ {22}$: if $𝒀 _ {1} \perp 𝑴 _ {1}𝒁 _ {2}$ while $𝒀 _ {2}$ is predicted by $𝑴 _ {1}𝒁 _ {2}$ with zero correlation to $𝒀 _ {1}$, the minimizing eigenvector can lie in $\lbrace\gamma _ {1} = 0\rbrace$, making $𝑺(\widehat{\kappa})$ singular and $\widehat{\beta} _ {\mathrm{liml}}$ undefined.

**Note.** The first-order-condition derivation of (12.38) and equivalence with (12.37) appears at the end of Section 12.13. Section 12.13 Limited Information Maximum Likelihood. Source passage: Ch_12/Ch_12.md, lines 833-843; proof lines 867-903; manuscript p. 348.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/TwoSLSAndAsymptotics.lean#L1370-L1939)
