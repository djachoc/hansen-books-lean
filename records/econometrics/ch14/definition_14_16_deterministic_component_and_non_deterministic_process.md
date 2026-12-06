[Econometrics: records](../README.md) / [`ch14`](README.md)

### Definition (14.16 deterministic component and non-deterministic process)

**Depends on:** Definition 14.1, Definition (14.14 linear projection onto infinite past history)

**Statement.**
The Wold decomposition shows that $Y _ {t}$ can be written as a linear function of the white noise projection errors plus $\mu _ {t}$. The infinite sum in (14.20) is also known as a **linear process**. The Wold decomposition is a foundational result for linear time series analysis. Since any covariance stationary process can be written in this format this justifies linear models as approximations.

The series $\mu _ {t}$ is the projection of $Y _ {t}$ on the history from the infinite past. It is the part of $Y _ {t}$ which is perfectly predictable from its past values and is called the **deterministic component**. In most cases $\mu _ {t}=\mu$, the unconditional mean of $Y _ {t}$.

In practical applied time series analysis, deterministic components are typically excluded by assumption. We call a stationary time series **non-deterministic** ${ }^{4}$ if $\mu _ {t}=\mu$, a constant. In this case the Wold decomposition has a simpler form.

**Referenced equations:**

$$
    Y _ {t}=\mu _ {t}+\sum _ {j=0}^{\infty} b _ {j} e _ {t-j} \qquad (14.20)
$$

$$
    \mu _ {t}=\lim _ {m \rightarrow \infty} 𝒫 _ {t-m}\left[Y _ {t}\right] . \qquad (14.22)
$$

**Note (addendum).** Mathematical completion: In the Hilbert space $L^2(\Omega, ℱ, ℙ)$, the nested decreasing sequence of closed past subspaces $ℳ _ {t-1} \supseteq ℳ _ {t-2} \supseteq \cdots$ has closed remote-past intersection $ℳ _ {-\infty} := \bigcap _ {m=1}^\infty ℳ _ {t-m}$ (which is independent of $t$ because $\bigcap _ {m=1}^\infty ℳ _ {t-m} = \bigcap _ {s \in ℤ} ℳ _ s$). Because $𝒫 _ {t-m}$ are orthogonal projections onto decreasing closed subspaces $ℳ _ {t-m}$, for $n \gt m$ we have $𝒫 _ {t-m}[Y _ t] - 𝒫 _ {t-n}[Y _ t] \perp ℳ _ {t-n}$ and hence $\Vert 𝒫 _ {t-m}[Y _ t] - 𝒫 _ {t-n}[Y _ t]\Vert _ {L^2}^2 = \Vert 𝒫 _ {t-m}[Y _ t]\Vert _ {L^2}^2 - \Vert 𝒫 _ {t-n}[Y _ t]\Vert _ {L^2}^2 \to 0$ as $m, n \to \infty$ (since $m \mapsto \Vert 𝒫 _ {t-m}[Y _ t]\Vert _ {L^2}^2 \ge 0$ is non-increasing and bounded below by ${0}$), proving that $\mu _ t = \lim _ {m \to \infty} 𝒫 _ {t-m}[Y _ t]$ exists in $L^2(\Omega, ℱ, ℙ)$ and equals the orthogonal projection $𝒫 _ {ℳ _ {-\infty}}[Y _ t]$ (Brockwell and Davis (1991, Theorem 5.7.1)). Since $1 \in ℳ _ {t-m}$ for every $m$, $\mathop{\mathrm{span}}\nolimits\lbrace1\rbrace \subseteq ℳ _ {-\infty}$ and $𝔼[\mu _ t] = 𝔼[Y _ t] = \mu$; thus $(Y _ t)$ is *purely non-deterministic* ($\mu _ t = \mu$ $ℙ$-a.s.) iff $ℳ _ {-\infty} = \mathop{\mathrm{span}}\nolimits\lbrace1\rbrace$ (by Szegő-Kolmogorov's theorem, Brockwell and Davis (1991, Theorem 5.8.1), when $Y _ t$ has spectral density $f(\lambda)$ with no singular spectral measure, $\sigma^2 = 2\pi \exp(\frac{1}{2\pi}\int _ {-\pi}^\pi \log f(\lambda)\thinspace d\lambda)$, and $Y _ t$ is purely non-deterministic iff its spectral measure is absolutely continuous with $\int _ {-\pi}^\pi \log f(\lambda)\thinspace d\lambda \gt -\infty$).

**Note.** Section 14.16 The Wold Decomposition. Source passage: Ch_14/Ch_14.md, lines 625-627, 639-639; manuscript p. 462.

**Note (references).** (1) Brockwell, Peter J. and Richard A. Davis (1991): *Time Series: Theory and Methods*, Second Edition, Springer-Verlag. · [DOI 10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4)
