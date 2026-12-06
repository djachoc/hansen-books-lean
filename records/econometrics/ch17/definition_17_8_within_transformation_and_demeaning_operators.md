[Econometrics: records](../README.md) / [`ch17`](README.md)

### Definition (17.8 within transformation and demeaning operators)

**Depends on:** Definition (17.2 balanced and unbalanced panel data), Definition (17.3 stacked individual and full-sample panel notation)

**Statement.**
One such transformation is the **within transformation**. In this section we describe this transformation in detail.

Define the mean of a variable for a given individual as

$$
    \bar{Y} _ {i}=\frac{1}{T _ {i}} \sum _ {t \in S _ {i}} Y _ {i t} .
$$

We call this the **individual-specific mean** since it is the mean of a given individual. Contrarywise, some authors call this the **time-average** or **time-mean** since it is the average over the time periods.

Subtracting the individual-specific mean from the variable we obtain the deviations

$$
    \dot{Y} _ {i t}=Y _ {i t}-\bar{Y} _ {i} .
$$

This is known as the **within transformation**. We also refer to $\dot{Y} _ {i t}$ as the **demeaned values** or **deviations from individual means**. Some authors refer to $\dot{Y} _ {i t}$ as **deviations from time means**. What is important is that the demeaning has occured at the individual level.

Some algebra may also be useful. We can write the individual-specific mean as $\bar{Y} _ {i}=\left(𝟏 _ {i}^{\prime} 𝟏 _ {i}\right)^{-1} 𝟏 _ {i}^{\prime} 𝒀 _ {i}$. Stacking the observations for individual $i$ we can write the within transformation using the notation

$$
    \begin{aligned}
    \dot{𝒀} _ {i} & =𝒀 _ {i}-𝟏 _ {i} \bar{Y} _ {i} \cr
    & =𝒀 _ {i}-𝟏 _ {i}\left(𝟏 _ {i}^{\prime} 𝟏 _ {i}\right)^{-1} 𝟏 _ {i}^{\prime} 𝒀 _ {i} \cr
    & =𝑴 _ {i} 𝒀 _ {i}
    \end{aligned}
$$

where $𝑴 _ {i}=𝑰 _ {i}-𝟏 _ {i}\left(𝟏 _ {i}^{\prime} 𝟏 _ {i}\right)^{-1} 𝟏 _ {i}^{\prime}$ is the individual-specific demeaning operator. Notice that $𝑴 _ {i}$ is an idempotent matrix.

Similarly for the regressors we define the individual-specific means and demeaned values:

$$
    \begin{aligned}
    \bar{X} _ {i} & =\frac{1}{T _ {i}} \sum _ {t \in S _ {i}} X _ {i t} \cr
    \dot{X} _ {i t} & =X _ {i t}-\bar{X} _ {i} \cr
    \dot{𝑿} _ {i} & =𝑴 _ {i} 𝑿 _ {i} .
    \end{aligned}
$$

We can also define the full-sample within operator. Define $𝑫=\mathop{\mathrm{diag}}\nolimits\left\lbrace 𝟏 _ {T _ {1}}, \ldots, 𝟏 _ {T _ {N}}\right\rbrace$ and $𝑴 _ {𝑫}=𝑰 _ {n}-$ $𝑫\left(𝑫^{\prime} 𝑫\right)^{-1} 𝑫^{\prime}$. Note that $𝑴 _ {𝑫}=\mathop{\mathrm{diag}}\nolimits\left\lbrace 𝑴 _ {1}, \ldots, 𝑴 _ {N}\right\rbrace$. Thus

$$
    𝑴 _ {𝑫} 𝒀=\dot{𝒀}=\left(\begin{array}{c}
    \dot{𝒀} _ {1} \cr
    \vdots \cr
    \dot{𝒀} _ {N}
    \end{array}\right), \quad 𝑴 _ {𝑫} 𝑿=\dot{𝑿}=\left(\begin{array}{c}
    \dot{𝑿} _ {1} \cr
    \vdots \cr
    \dot{𝑿} _ {N}
    \end{array}\right) . \qquad (17.19)
$$

**Note (addendum).** Mathematical completion: Require $T _ {i} = \vert S _ {i}\vert \ge 1$ for every $i = 1, \dots, N$ so $𝟏 _ {i}^{\prime}𝟏 _ {i} = T _ {i} \gt 0$ and $𝑫^{\prime}𝑫 = \mathop{\mathrm{diag}}\nolimits(T _ {1}, \dots, T _ {N}) \gt 𝟎$ are invertible. For each $i$, $𝑷 _ {i} := 𝟏 _ {i}(𝟏 _ {i}^{\prime}𝟏 _ {i})^{-1}𝟏 _ {i}^{\prime} = T _ {i}^{-1}𝟏 _ {i}𝟏 _ {i}^{\prime}$ and $𝑴 _ {i} = 𝑰 _ {i} - 𝑷 _ {i}$ satisfy symmetry ($𝑴 _ {i}^{\prime} = 𝑴 _ {i}$), idempotence ($𝑴 _ {i}^{2} = 𝑰 _ {i} - 2𝑷 _ {i} + 𝑷 _ {i}^{2} = 𝑴 _ {i}$ since $𝑷 _ {i}^{2} = T _ {i}^{-2}𝟏 _ {i}(T _ {i})𝟏 _ {i}^{\prime} = 𝑷 _ {i}$), orthogonality ($𝑴 _ {i}𝑷 _ {i} = 𝟎$, $𝑴 _ {i}𝟏 _ {i} = 𝟎$), and $\mathop{\mathrm{rank}}\nolimits(𝑴 _ {i}) = \mathop{\mathrm{tr}}\nolimits(𝑴 _ {i}) = T _ {i} - 1$ (`Result (3.12 annihilator properties and trace)`; note that for any singleton unit with $T _ {i} = 1$, $𝑴 _ {i} = (0)$ annihilates $𝒀 _ {i}$ and $𝑿 _ {i}$ identically). Because $𝑫 = \mathop{\mathrm{diag}}\nolimits(𝟏 _ {T _ {1}}, \dots, 𝟏 _ {T _ {N}})$ is block-diagonal, $𝑫(𝑫^{\prime}𝑫)^{-1}𝑫^{\prime} = \mathop{\mathrm{diag}}\nolimits(𝑷 _ {1}, \dots, 𝑷 _ {N})$ and $𝑴 _ {𝑫} = \mathop{\mathrm{diag}}\nolimits(𝑴 _ {1}, \dots, 𝑴 _ {N})$ is symmetric idempotent on $ℝ^{n}$ with $\mathop{\mathrm{ker}}\nolimits(𝑴 _ {𝑫}) = \mathop{\mathrm{col}}\nolimits(𝑫)$ of dimension $N$ and $\mathop{\mathrm{rank}}\nolimits(𝑴 _ {𝑫}) = \mathop{\mathrm{tr}}\nolimits(𝑴 _ {𝑫}) = \sum _ {i=1}^{N}(T _ {i} - 1) = n - N$.

**Note.** Section 17.8 Within Transformation. Source passage: Ch_17/Ch_17.md, lines 381-419, 423-435; manuscript p. 609-610.
