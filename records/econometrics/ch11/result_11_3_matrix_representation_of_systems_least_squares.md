[Econometrics: records](../README.md) / [`ch11`](README.md)

### Result (11.3 matrix representation of systems least squares)

**Depends on:** Definition (11.2 multivariate regression system), Definition (11.3 systems least squares estimator)

**Regime.** Deterministic sample algebra with nonsingular equation-by-equation regressor cross-product matrices; no moment condition.

**Delivers.** Equivalence between stacked equation-by-equation OLS and the block-matrix systems OLS formula (11.4).

**Statement.**
We can alternatively write this estimator using the systems notation

$$
    \widehat{\beta}=\left(\overline{𝑿}^{\prime} \overline{𝑿}\right)^{-1}\left(\overline{𝑿}^{\prime} 𝒀\right)=\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} \bar{X} _ {i}\right)^{-1}\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} Y _ {i}\right) . \qquad (11.4)
$$

**Proof.**
To see this, observe that

$$
    \begin{aligned}
    \overline{𝑿}^{\prime} \overline{𝑿} & =\left(\begin{array}{ccc}
    \bar{X} _ {1}^{\prime} & \cdots & \bar{X} _ {n}^{\prime}
    \end{array}\right)\left(\begin{array}{c}
    \bar{X} _ {1} \cr
    \vdots \cr
    \bar{X} _ {n}
    \end{array}\right) \cr
    & =\sum _ {i=1}^{n} \bar{X} _ {i}^{\prime} \bar{X} _ {i} \cr
    & =\sum _ {i=1}^{n}\left(\begin{array}{cccc}
    X _ {1 i} & 0 & \cdots & 0 \cr
    \vdots & X _ {2 i} & & \vdots \cr
    0 & 0 & \cdots & X _ {m i}
    \end{array}\right)\left(\begin{array}{cccc}
    X _ {1 i}^{\prime} & 0 & \cdots & 0 \cr
    \vdots & X _ {2 i}^{\prime} & & \vdots \cr
    0 & 0 & \cdots & X _ {m i}^{\prime}
    \end{array}\right) \cr
    & =\left(\begin{array}{cccc}
    \sum _ {i=1}^{n} X _ {1 i} X _ {1 i}^{\prime} & 0 & \cdots & 0 \cr
    \vdots & \sum _ {i=1}^{n} X _ {2 i} X _ {2 i}^{\prime} & & \vdots \cr
    0 & 0 & \cdots & \sum _ {i=1}^{n} X _ {m i} X _ {m i}^{\prime}
    \end{array}\right)
    \end{aligned}
$$

and

$$
    \begin{aligned}
    \overline{𝑿}^{\prime} 𝒀 & =\left(\begin{array}{ccc}
    \bar{X} _ {1}^{\prime} & \cdots & \bar{X} _ {n}^{\prime}
    \end{array}\right)\left(\begin{array}{c}
    Y _ {1} \cr
    \vdots \cr
    Y _ {n}
    \end{array}\right) \cr
    & =\sum _ {i=1}^{n} \bar{X} _ {i}^{\prime} Y _ {i} \cr
    & =\sum _ {i=1}^{n}\left(\begin{array}{cccc}
    X _ {1 i} & 0 & \cdots & 0 \cr
    \vdots & X _ {2 i} & & \vdots \cr
    0 & 0 & \cdots & X _ {m i}
    \end{array}\right)\left(\begin{array}{c}
    Y _ {1 i} \cr
    \vdots \cr
    Y _ {m i}
    \end{array}\right) \cr
    & =\left(\begin{array}{c}
    \sum _ {i=1}^{n} X _ {1 i} Y _ {1 i} \cr
    \vdots \cr
    \sum _ {i=1}^{n} X _ {m i} Y _ {m i}
    \end{array}\right) .
    \end{aligned}
$$

Hence

$$
    \begin{aligned}
    \left(\overline{𝑿}^{\prime} \overline{𝑿}\right)^{-1}\left(\overline{𝑿}^{\prime} 𝒀\right) & =\left(\sum _ {i=1}^{n} \bar{X} _ {i} \bar{X} _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} \bar{X} _ {i} Y _ {i}\right) \cr
    & =\left(\begin{array}{c}
    \left(\sum _ {i=1}^{n} X _ {1 i} X _ {1 i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} X _ {1 i} Y _ {1 i}\right) \cr
    \vdots \cr
    \left(\sum _ {i=1}^{n} X _ {m i} X _ {m i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} X _ {m i} Y _ {m i}\right)
    \end{array}\right) \cr
    & =\widehat{\beta}
    \end{aligned}
$$

as claimed.

**Note (printed slip).** In the first line after 'Hence' in the derivation, the summands are printed as $\bar{X} _ {i}\bar{X} _ {i}^{\prime}$ and $\bar{X} _ {i}Y _ {i}$; read $\bar{X} _ {i}^{\prime}\bar{X} _ {i}$ and $\bar{X} _ {i}^{\prime}Y _ {i}$ as in (11.4).

**Note (addendum).** Mathematical completion: Assume deterministically that $𝑺 _ {jj} := \sum _ {i=1}^{n}X _ {ji}X _ {ji}^{\prime} \in ℝ^{k _ {j} \times k _ {j}}$ is nonsingular for every $j = 1, \dots, m$ (if $\det(𝑺 _ {j _ {0}j _ {0}}) = 0$ for some $j _ {0}$, e.g. $X _ {j _ {0}i} = 0$ for all $i$, then $\overline{𝑿}^{\prime}\overline{𝑿} = \mathop{\mathrm{diag}}\nolimits(𝑺 _ {11}, \dots, 𝑺 _ {mm})$ has $\det(\overline{𝑿}^{\prime}\overline{𝑿}) = \prod _ {j=1}^{m}\det(𝑺 _ {jj}) = 0$ by `Theorem A.1` part 6 and $(\overline{𝑿}^{\prime}\overline{𝑿})^{-1}$ fails to exist). To justify the blockwise inversion step in the final display (after correcting the printed transposes to $\bar{X} _ {i}^{\prime}\bar{X} _ {i}$ and $\bar{X} _ {i}^{\prime}Y _ {i}$), direct block multiplication gives $\mathop{\mathrm{diag}}\nolimits(𝑺 _ {11}, \dots, 𝑺 _ {mm})\mathop{\mathrm{diag}}\nolimits(𝑺 _ {11}^{-1}, \dots, 𝑺 _ {mm}^{-1}) = \mathop{\mathrm{diag}}\nolimits(𝑰 _ {k _ {1}}, \dots, 𝑰 _ {k _ {m}}) = 𝑰 _ {\bar{k}}$, so by uniqueness of matrix inverses (`Result (A.6 basic properties of matrix inverses)`) $(\overline{𝑿}^{\prime}\overline{𝑿})^{-1} = \mathop{\mathrm{diag}}\nolimits(𝑺 _ {11}^{-1}, \dots, 𝑺 _ {mm}^{-1})$; multiplying against the stacked vector $\overline{𝑿}^{\prime}𝒀 = ((\sum _ {i=1}^{n}X _ {1i}Y _ {1i})^{\prime}, \dots, (\sum _ {i=1}^{n}X _ {mi}Y _ {mi})^{\prime})^{\prime}$ yields $\widehat{\beta}$ identically, matching the separable sum-of-squares decomposition $\sum _ {i=1}^{n}\Vert Y _ {i} - \bar{X} _ {i}b\Vert^{2} = \sum _ {j=1}^{m}\sum _ {i=1}^{n}(Y _ {ji} - X _ {ji}^{\prime}b _ {j})^{2}$.

**Note.** The block-matrix verification follows immediately after (11.4), expanding both cross-product factors and inverting blockwise. Section 11.3 Least Squares Estimator. Source passage: Ch_11/Ch_11.md, lines 128-132; proof lines 134-206; manuscript p. 309.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/SystemsAndSUR.lean#L264-L319)
