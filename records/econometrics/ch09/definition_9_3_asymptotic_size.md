[Econometrics: records](../README.md) / [`ch09`](README.md)

### Definition (9.3 asymptotic size)

**Depends on:** Definition (9.3 Type I error and size), Definition (9.3 asymptotic null distribution)

**Statement.**
We define the **asymptotic size** of the test as the asymptotic probability of a Type I error:

$$
    \lim _ {n \rightarrow \infty} ℙ\left[T\gt c \mid ℍ _ {0} \text { true }\right]=ℙ[\xi\gt c]=1-G(c) .
$$

**Note (addendum).** Mathematical completion: The limit equality $\lim _ {n \to \infty} ℙ _ {P}[T _ {n} \gt c] = 1 - \lim _ {n \to \infty} ℙ _ {P}[T _ {n} \le c] = 1 - G(c) = ℙ[\xi \gt c]$ holds by `Definition 6.2` (the Portmanteau characterization of convergence in distribution; van der Vaart (1998, Lemma 2.2)) if and only if $c$ is a continuity point of $G$ ($ℙ[\xi = c] = 0$, guaranteed for all $c \in ℝ$ under `Definition (9.3 asymptotic null distribution)`). Without continuity at $c$, the equality fails: if $T _ {n} = n^{-1} \xrightarrow{d} \xi \equiv 0$ and $c = 0$, then $ℙ[T _ {n} \gt 0] = 1 \not\to 0 = ℙ[\xi \gt 0]$.

**Note.** Section 9.3 Type I Error. Source passage: Ch_09/Ch_09.md, lines 103-107; manuscript p. 224.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)
