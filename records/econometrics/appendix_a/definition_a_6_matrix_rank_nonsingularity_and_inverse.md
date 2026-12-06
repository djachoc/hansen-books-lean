[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Definition (A.6 matrix rank nonsingularity and inverse)

**Depends on:** Definition (A.1 square symmetric diagonal and triangular matrices), Definition (A.1 identity matrix), Definition (A.4 matrix multiplication)

**Statement.**
The rank of the $k \times r$ matrix $(r \leq k)$

$$
    𝑨=\left[\begin{array}{llll}
    𝒂 _ {1} & 𝒂 _ {2} & \cdots & 𝒂 _ {r}
    \end{array}\right]
$$

is the number of linearly independent columns $𝒂 _ {j}$ and is written as $\mathop{\mathrm{rank}}\nolimits(𝑨)$. We say that $𝑨$ has full rank if $\mathop{\mathrm{rank}}\nolimits(𝑨)=r$.

A square $k \times k$ matrix $𝑨$ is said to be **nonsingular** if it is has full rank, e.g. $\mathop{\mathrm{rank}}\nolimits(𝑨)=k$. This means that there is no $k \times 1 𝒄 \neq 0$ such that $𝑨 𝒄=0$.

If a square $k \times k$ matrix $𝑨$ is nonsingular then there exists a unique matrix $k \times k$ matrix $𝑨^{-1}$ called the **inverse** of $𝑨$ which satisfies

$$
    𝑨 𝑨^{-1}=𝑨^{-1} 𝑨=𝑰 _ {k} .
$$

**Note (addendum).** Mathematical completion: Three foundational completions (`Matrix.rank` in `Mathlib`; Horn and Johnson (2012, Section 0.4) and Magnus and Neudecker (2019, Theorem 1.1)): (1) *Arbitrary rectangular dimensions*: Dropping the restriction $r \le k$, for any $𝑨 \in ℝ^{k \times r}$, column rank equals row rank ($\dim\mathop{\mathrm{col}}\nolimits(𝑨) = \dim\mathop{\mathrm{row}}\nolimits(𝑨) = \mathop{\mathrm{rank}}\nolimits(𝑨^{\prime}) \le \min(k, r){}$): if $m := \dim\mathop{\mathrm{col}}\nolimits(𝑨)$ has basis columns in $𝑭 \in ℝ^{k \times m}$, then $𝑨 = 𝑭𝑮$ for some $𝑮 \in ℝ^{m \times r}$, so $\mathop{\mathrm{row}}\nolimits(𝑨)$ is spanned by the $m$ rows of $𝑮$ ($\dim\mathop{\mathrm{row}}\nolimits(𝑨) \le m$), and applying the same argument to $𝑨^{\prime}$ gives equality; 'full rank' in general means $\mathop{\mathrm{rank}}\nolimits(𝑨) = \min(k, r)$ (full column rank $r$ when $r \le k$, full row rank $k$ when $k \le r$). (2) *Sylvester, Frobenius, and Gram rank relations*: Restricting $L _ {𝑨} : ℝ^{r} \to ℝ^{k}$ to $\mathop{\mathrm{col}}\nolimits(𝑩)$ ($𝑩 \in ℝ^{r \times s}$) gives $\mathop{\mathrm{rank}}\nolimits(𝑩) - \mathop{\mathrm{rank}}\nolimits(𝑨𝑩) = \dim(\ker(𝑨) \cap \mathop{\mathrm{col}}\nolimits(𝑩)) \le \dim\ker(𝑨) = r - \mathop{\mathrm{rank}}\nolimits(𝑨)$, yielding $\mathop{\mathrm{rank}}\nolimits(𝑨) + \mathop{\mathrm{rank}}\nolimits(𝑩) - r \le \mathop{\mathrm{rank}}\nolimits(𝑨𝑩) \le \min(\mathop{\mathrm{rank}}\nolimits(𝑨), \mathop{\mathrm{rank}}\nolimits(𝑩))$ (Sylvester's rank inequality; Horn and Johnson (2012, Section 0.4.5)) and, via $\ker(𝑨) \cap \mathop{\mathrm{col}}\nolimits(𝑩𝑪) \subseteq \ker(𝑨) \cap \mathop{\mathrm{col}}\nolimits(𝑩)$, Frobenius's inequality $\mathop{\mathrm{rank}}\nolimits(𝑨𝑩) + \mathop{\mathrm{rank}}\nolimits(𝑩𝑪) \le \mathop{\mathrm{rank}}\nolimits(𝑩) + \mathop{\mathrm{rank}}\nolimits(𝑨𝑩𝑪)$; moreover, over $ℝ$, $𝑨^{\prime}𝑨𝒙 = 𝟎 \implies \Vert{𝑨𝒙}\Vert^{2} = 𝒙^{\prime}𝑨^{\prime}𝑨𝒙 = 0 \implies {𝑨𝒙} = 𝟎$, so $\ker(𝑨^{\prime}𝑨) = \ker(𝑨)$ and $\mathop{\mathrm{rank}}\nolimits(𝑨^{\prime}𝑨) = \mathop{\mathrm{rank}}\nolimits(𝑨) = \mathop{\mathrm{rank}}\nolimits(𝑨𝑨^{\prime})$. (3) *Existence and uniqueness of* $𝑨^{-1}$: For $𝑨 \in ℝ^{k \times k}$, rank-nullity $k = \mathop{\mathrm{rank}}\nolimits(𝑨) + \dim\ker(𝑨)$ implies $\mathop{\mathrm{rank}}\nolimits(𝑨) = k \iff \ker(𝑨) = \lbrace 𝟎\rbrace \iff \mathop{\mathrm{col}}\nolimits(𝑨) = ℝ^{k}$. Thus for each standard basis vector $𝒆 _ {j} \in ℝ^{k}$ there exists a unique $𝒃 _ {j} \in ℝ^{k}$ with $𝑨𝒃 _ {j} = 𝒆 _ {j}$; setting $𝑩 := [𝒃 _ {1} \cdots 𝒃 _ {k}]$ gives $𝑨𝑩 = 𝑰 _ {k}$, whence $𝑨(𝑩𝑨 - 𝑰 _ {k}) = (𝑨𝑩)𝑨 - 𝑨 = 𝟎$ and $\ker(𝑨) = \lbrace 𝟎\rbrace$ force $𝑩𝑨 = 𝑰 _ {k}$. If $𝑪$ also satisfies $𝑨𝑪 = 𝑪𝑨 = 𝑰 _ {k}$, then $𝑪 = (𝑩𝑨)𝑪 = 𝑩(𝑨𝑪) = 𝑩$.

**Note.** Section A.6 Rank and Inverse. Source passage: Appendix_A/Appendix_A.md, lines 259-275; manuscript p. 961.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)
