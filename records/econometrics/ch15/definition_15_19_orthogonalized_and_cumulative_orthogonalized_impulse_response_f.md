[Econometrics: records](../README.md) / [`ch15`](README.md)

### Definition (15.19 orthogonalized and cumulative orthogonalized impulse response functions)

**Depends on:** Definition (15.4 multivariate Wold lag polynomial), Definition (15.5 impulse response function), Definition (15.18 orthogonalized shocks and Cholesky recursive structure)

**Statement.**
We have defined the impulse response function as the change in the time $t$ projection of the variables $Y _ {t+h}$ due to the innovation $e _ {t}$. As we discussed in the previous section, since the innovations are contemporeneously correlated it makes better sense to focus on changes due to the orthogonalized shocks $\varepsilon _ {t}$. Consequently we define the **orthgonalized impulse response function (OIRF)** as

$$
    \mathop{\mathrm{OIRF}}\nolimits(h)=\frac{\partial}{\partial \varepsilon _ {t}^{\prime}} 𝒫 _ {t}\left[Y _ {t+h}\right] .
$$

We can write the multivariate Wold representation as

$$
    Y _ {t}=\mu+\sum _ {\ell=0}^{\infty} \Theta _ {\ell} e _ {t-\ell}=\mu+\sum _ {\ell=0}^{\infty} \Theta _ {\ell} 𝑩 \varepsilon _ {t-\ell}
$$

where $𝑩$ is from (15.16). We deduce that

$$
    \mathop{\mathrm{OIRF}}\nolimits(h)=\Theta _ {h} 𝑩=\mathop{\mathrm{IRF}}\nolimits(h) 𝑩 .
$$

This is the non-orthogonalized impulse response matrix multiplied by the matrix square root $𝑩$.

Write the rows of the matrix $\Theta _ {h}$ as

$$
    \Theta _ {h}=\left[\begin{array}{c}
    \theta _ {1 h}^{\prime} \cr
    \theta _ {m h}^{\prime}
    \end{array}\right]
$$

and the columns of the matrix $𝑩$ as $𝑩=\left[b _ {1}, \ldots, b _ {m}\right]$. We can see that

$$
    \mathrm{OIRF} _ {i j}(h)=\left[\Theta _ {h} 𝑩\right] _ {i j}=\theta _ {i h}^{\prime} b _ {j} .
$$

There are $m^{2}$ such responses for each horizon $h$.

The **cumulative orthogonalized impulse response function (COIRF)** is

$$
    \mathop{\mathrm{COIRF}}\nolimits(h)=\sum _ {\ell=1}^{h} \mathop{\mathrm{OIRF}}\nolimits(\ell)=\sum _ {\ell=1}^{h} \Theta _ {\ell} 𝑩 .
$$

**Referenced equations:**

$$
    Y _ {t}=\mu+\sum _ {\ell=0}^{\infty} \Theta _ {\ell} e _ {t-\ell} \qquad (15.3)
$$

$$
    e _ {t}=𝑩 \varepsilon _ {t} . \qquad (15.15)
$$

$$
    𝑩=\mathop{\mathrm{chol}}\nolimits(\Sigma) . \qquad (15.16)
$$

**Note (addendum).** Mathematical completion: Under `Theorem 15.2` with ${\Sigma \gt 0}$ and any invertible factor $𝑩$ satisfying $𝑩𝑩^{\prime} = \Sigma$, $\varepsilon _ t = 𝑩^{-1}e _ t$ is $m$-dimensional white noise with $\mathop{\mathrm{var}}\nolimits[\varepsilon _ t] = 𝑰 _ m$ and $ℳ _ t = ℳ _ {t-1} \oplus \mathop{\mathrm{span}}\nolimits\lbrace\varepsilon _ {1t}, \dots, \varepsilon _ {mt}\rbrace$, so $𝒫 _ t[Y _ {t+h}] - 𝒫 _ {t-1}[Y _ {t+h}] = \Theta _ h 𝑩\varepsilon _ t$ $ℙ$-a.s. and $\mathop{\mathrm{OIRF}}\nolimits(h) = 𝔼[Y _ {t+h}\varepsilon _ t^{\prime}] = \Theta _ h 𝑩$ (`Result (15.5 impulse response equals Wold coefficient)`), with impact matrix $\mathop{\mathrm{OIRF}}\nolimits(0) = \Theta _ 0 𝑩 = 𝑩$. As in `Definition (15.5 cumulative and long-run impulse response)`, when variable $i$ enters the VAR in first differences $\Delta Z _ {it}$, recovering the exact level response of $Z _ {i,t+h} = Z _ {i,t-1} + \sum _ {\ell=0}^h \Delta Z _ {i,t+\ell}$ to a unit structural shock $\varepsilon _ {jt}$ requires summing from $\ell = 0$ rather than $\ell = 1$, i.e., $\sum _ {\ell=0}^h \mathop{\mathrm{OIRF}}\nolimits _ {ij}(\ell) = b _ {ij} + \sum _ {\ell=1}^h \theta _ {i\ell}^{\prime}b _ j$ (which differs from the printed $\ell = 1$ sum whenever $b _ {ij} \ne 0$, i.e., whenever $j \le i$ under Cholesky ordering).

**Note.** Section 15.19 Orthogonalized Impulse Response Function. Source passage: Ch_15/Ch_15.md, lines 674-715; manuscript p. 528.
