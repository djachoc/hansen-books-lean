[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Definition (A.6 Moore-Penrose generalized inverse)

**Depends on:** Definition (A.1 square symmetric diagonal and triangular matrices), Definition (A.4 matrix multiplication)

**Statement.**
Even if a matrix $𝑨$ does not possess an inverse we define the **Moore-Penrose generalized inverse** $𝑨^{-}$ as the matrix which satisfies

$$
    \begin{gathered}
    𝑨 𝑨^{-} 𝑨=𝑨 \cr
    𝑨^{-} 𝑨 𝑨^{-}=𝑨^{-} \cr
    𝑨 𝑨^{-} \text { is symmetric } \cr
    𝑨^{-} 𝑨 \text { is symmetric. }
    \end{gathered}
$$

For any matrix $𝑨$, the Moore-Penrose generalized inverse $𝑨^{-}$ exists and is unique.

**Note (addendum).** Mathematical completion (omitted proof of existence and uniqueness of $𝑨^{-}$): Let $𝑨 \in ℝ^{k \times r}$, so $𝑨^{-} \in ℝ^{r \times k}$ (over $ℂ$, replace transpose by conjugate transpose). Distinguish a general ${1}$-inverse satisfying only $𝑨𝑮𝑨 = 𝑨$—which is non-unique whenever $\mathop{\mathrm{rank}}\nolimits(𝑨) \lt \max(k, r)$ (e.g., $𝑨 = \bigl[\substack{1\cr 0}\mkern4mu \substack{0\cr 0}\bigr]$ has $𝑮 = \bigl[\substack{1\cr c}\mkern4mu \substack{b\cr d}\bigr]$ satisfying $𝑨𝑮𝑨 = 𝑨$ for all $b, c, d \in ℝ$)—from the unique Moore–Penrose inverse $𝑨^{-}$ (Penrose (1955, Theorem 1); Magnus and Neudecker (2019, Theorem 2.4)). *Uniqueness*: Suppose $𝑩, 𝑪 \in ℝ^{r \times k}$ both satisfy (1) $𝑨𝑿𝑨 = 𝑨$, (2) $𝑿𝑨𝑿 = 𝑿$, (3) $(𝑨𝑿)^{\prime} = 𝑨𝑿$, and (4) $(𝑿𝑨)^{\prime} = 𝑿𝑨$. Using (1) and (3), $𝑨𝑩 = (𝑨𝑩)^{\prime} = 𝑩^{\prime}𝑨^{\prime} = 𝑩^{\prime}(𝑨𝑪𝑨)^{\prime} = 𝑩^{\prime}𝑨^{\prime}𝑪^{\prime}𝑨^{\prime} = (𝑨𝑩)^{\prime}(𝑨𝑪)^{\prime} = 𝑨𝑩𝑨𝑪 = 𝑨𝑪$; using (1) and (4), $𝑩𝑨 = (𝑩𝑨)^{\prime} = 𝑨^{\prime}𝑩^{\prime} = (𝑨𝑪𝑨)^{\prime}𝑩^{\prime} = 𝑨^{\prime}𝑪^{\prime}𝑨^{\prime}𝑩^{\prime} = (𝑪𝑨)^{\prime}(𝑩𝑨)^{\prime} = 𝑪𝑨𝑩𝑨 = 𝑪𝑨$; hence (2) gives $𝑩 = 𝑩𝑨𝑩 = 𝑩𝑨𝑪 = 𝑪𝑨𝑪 = 𝑪$. *Existence*: If $𝑨 = 𝟎$, $𝑨^{-} = 𝟎$ satisfies (1)–(4). If $m := \mathop{\mathrm{rank}}\nolimits(𝑨) \ge 1$, let $𝑭 \in ℝ^{k \times m}$ have columns forming a basis of $\mathop{\mathrm{col}}\nolimits(𝑨)$, so $𝑨 = 𝑭𝑮$ for a unique $𝑮 \in ℝ^{m \times r}$, where $\mathop{\mathrm{rank}}\nolimits(𝑭) = \mathop{\mathrm{rank}}\nolimits(𝑮) = m$ implies $𝑭^{\prime}𝑭 \in ℝ^{m \times m}$ and $𝑮𝑮^{\prime} \in ℝ^{m \times m}$ are nonsingular (`Definition (A.6 matrix rank nonsingularity and inverse)`). Setting $𝑨^{-} := 𝑮^{\prime}(𝑮𝑮^{\prime})^{-1}(𝑭^{\prime}𝑭)^{-1}𝑭^{\prime}$ gives symmetric products $𝑨𝑨^{-} = 𝑭(𝑭^{\prime}𝑭)^{-1}𝑭^{\prime}$ and $𝑨^{-}𝑨 = 𝑮^{\prime}(𝑮𝑮^{\prime})^{-1}𝑮$ satisfying $𝑨𝑨^{-}𝑨 = 𝑭𝑮 = 𝑨$ and $𝑨^{-}𝑨𝑨^{-} = 𝑨^{-}$ (reducing to $𝑨^{-} = (𝑨^{\prime}𝑨)^{-1}𝑨^{\prime}$ when $\mathop{\mathrm{rank}}\nolimits(𝑨) = r$ and $𝑨^{-} = 𝑨^{\prime}(𝑨𝑨^{\prime})^{-1}$ when $\mathop{\mathrm{rank}}\nolimits(𝑨) = k$; Magnus and Neudecker (2019, Theorem 2.5)).

**Note.** The final sentence of the passage states without proof that for any matrix $𝑨$, the Moore-Penrose generalized inverse $𝑨^{-}$ exists and is unique. Section A.6 Rank and Inverse. Source passage: Appendix_A/Appendix_A.md, lines 336-347; manuscript p. 962.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219) (2) Penrose, Roger (1955): “A generalized inverse for matrices,” *Mathematical Proceedings of the Cambridge Philosophical Society*, 51, 406-413. · [DOI 10.1017/s0305004100030401](https://doi.org/10.1017/s0305004100030401)
