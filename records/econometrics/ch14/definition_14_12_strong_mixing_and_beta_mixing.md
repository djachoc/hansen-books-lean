[Econometrics: records](../README.md) / [`ch14`](README.md)

### Definition (14.12 strong mixing and beta-mixing)

**Depends on:** Definition (14.9 information set and conditional expectation)

**Statement.**
Recalling the property (14.5) of ergodic sequences we can measure the dependence between two events $A$ and $B$ by the discrepancy

$$
    \alpha(A, B)=\vert ℙ[A \cap B]-ℙ[A] ℙ[B]\vert . \qquad (14.13)
$$

This equals 0 when $A$ and $B$ are independent and is positive otherwise. In general, $\alpha(A, B)$ can be used to measure the degree of dependence between the events $A$ and $B$.

Now consider the two information sets ( $\sigma$-fields)

$$
    \begin{aligned}
    ℱ _ {-\infty}^{t} & =\sigma\left(\ldots, Y _ {t-1}, Y _ {t}\right) \cr
    ℱ _ {t}^{\infty} & =\sigma\left(Y _ {t}, Y _ {t+1}, \ldots\right) .
    \end{aligned}
$$

The first is the history of the series up until period $t$ and the second is the history of the series starting in period $t$ and going forward. We then separate the information sets by $\ell$ periods, that is, take $ℱ _ {-\infty}^{t-\ell}$ and $ℱ _ {t}^{\infty}$. We can measure the degree of dependence between the information sets by taking all events in each and then taking the largest discrepancy (14.13). This is

$$
    \alpha(\ell)=\sup _ {A \in ℱ _ {-\infty}^{t-\ell}, B \in ℱ _ {t}^{\infty}} \alpha(A, B) .
$$

The constants $\alpha(\ell)$ are known as the **strong mixing coefficients**. We say that $Y _ {t}$ is **strong mixing** if $\alpha(\ell) \rightarrow 0$ as $\ell \rightarrow \infty$. This means that as the time separation increases between the information sets, the degree of dependence decreases, eventually reaching independence.

There are alternative measures of dependence beyond (14.13) and many have been proposed. Strong mixing is one of the weakest (and thus embraces a wide set of time series processes) but is insufficiently strong for some applications. Another popular dependence measure is known as **absolute regularity** or $\beta$**-mixing**. The $\beta$-mixing coefficients are

$$
    \beta(\ell)=\sup _ {A \in ℱ _ {t}^{\infty}} 𝔼\left\vert ℙ\left[A \mid ℱ _ {-\infty}^{t-\ell}\right]-ℙ[A]\right\vert .
$$

Absolute regularity is stronger than strong mixing in the sense that $\beta(\ell) \rightarrow 0$ implies $\alpha(\ell) \rightarrow 0$, and rate conditions for the $\beta$-mixing coefficients imply the same rates for the strong mixing coefficients.

**Referenced equations:**

$$
    \lim _ {n \rightarrow \infty} \frac{1}{n} \sum _ {\ell=1}^{n} ℙ\left[A _ {\ell} \cap B\right]=ℙ[A] ℙ[B] . \qquad (14.5)
$$

**Note (addendum).** Mathematical completion: On $(\Omega, ℱ, ℙ)$, let $ℱ _ {-\infty}^{t-\ell} := \sigma(Y _ s : s \le t - \ell)$ and $ℱ _ t^\infty := \sigma(Y _ s : s \ge t)$ for ${\ell \ge 1}$. Two important measure-theoretic clarifications apply: (1) Under strict stationarity (`Definition 14.2`), $\alpha(t, \ell) := \sup _ {A \in ℱ _ t^\infty,\thinspace B \in ℱ _ {-\infty}^{t-\ell}} \vert ℙ(A \cap B) - ℙ(A)ℙ(B)\vert$ is independent of $t$, whereas for non-stationary processes one defines $\alpha(\ell) := \sup _ {t \in ℤ} \alpha(t, \ell)$ (Davidson (1994, Equation 14.1)); also, since $\vert ℙ(A \cap B) - ℙ(A)ℙ(B)\vert \le ℙ(A)(1 - ℙ(A)) \le \frac{1}{4}$ (evaluating on $B$ or $B^c$ shows $ℙ(A \cap B) - ℙ(A)ℙ(B) \le \min(ℙ(A), ℙ(B)) - ℙ(A)ℙ(B) \le ℙ(A)(1 - ℙ(A)) \le 1/4$), we always have $0 \le \alpha(\ell) \le 1/4$, and $\alpha(\ell + 1) \le \alpha(\ell)$ is monotonically non-increasing because $ℱ _ {-\infty}^{t-\ell-1} \subseteq ℱ _ {-\infty}^{t-\ell}$. (2) *Crucial quantifier order in* $\beta$*-mixing*: In the unnumbered display on p. 458, placing $\sup _ {A \in ℱ _ t^\infty}$ *outside* the expectation gives $\sup _ {A \in ℱ _ t^\infty} 𝔼\vert ℙ(A \mid ℱ _ {-\infty}^{t-\ell}) - ℙ(A)\vert = 2\sup _ {A \in ℱ _ t^\infty} \vert ℙ(A \cap B _ A^+) - ℙ(A)ℙ(B _ A^+)\vert \le 2\alpha(\ell)$ (where $B _ A^+ := \lbrace ℙ(A \mid ℱ _ {-\infty}^{t-\ell}) \ge ℙ(A)\rbrace \in ℱ _ {-\infty}^{t-\ell}$), which is *equivalent* to $\alpha(\ell)$ up to a factor of ${2}$! The true **absolute regularity ($\beta$-mixing) coefficient** of Volkonskii and Rozanov (1959) and Pham and Tran (1985, Section 1) places the supremum *inside* the expectation via regular conditional probabilities (or finite measurable partitions): $\beta(\ell) := \sup _ {t \in ℤ} \frac{1}{2}\sup \sum _ {i=1}^I \sum _ {j=1}^J \vert ℙ(A _ i \cap B _ j) - ℙ(A _ i)ℙ(B _ j)\vert = \sup _ {t \in ℤ} 𝔼\big[\mathop{\mathrm{ess\thinspace sup}}\nolimits _ {A \in ℱ _ t^\infty} \vert ℙ(A \mid ℱ _ {-\infty}^{t-\ell}) - ℙ(A)\vert\big]$, taken over finite $ℱ _ t^\infty$-partitions $\lbrace A _ i\rbrace$ and $ℱ _ {-\infty}^{t-\ell}$-partitions $\lbrace B _ j\rbrace$, which satisfies $2\alpha(\ell) \le \beta(\ell) \le 1$ (so $\beta(\ell) \to 0 \implies \alpha(\ell) \to 0$, matching Hansen's hierarchy that $\beta$-mixing is strictly stronger than strong mixing; meanwhile uniform $\phi$-mixing is even stronger and fails for Gaussian $\mathop{\mathrm{AR}}\nolimits(1)$, Davidson (1994, Example 14.8)).

**Note.** Section 14.12 Mixing. Source passage: Ch_14/Ch_14.md, lines 434-457, 465-471; manuscript p. 457-458.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Pham, Tuan D. and Lanh T. Tran (1985): “Some mixing properties of time series models,” *Stochastic Processes and their Applications*, 19, 297-303. · [DOI 10.1016/0304-4149(85)90031-6](https://doi.org/10.1016/0304-4149%2885%2990031-6) (3) Volkonskii, V. A. and Yu. A. Rozanov (1959): “Some limit theorems for random functions. I,” *Theory of Probability and Its Applications*, 4, 178-197. · [DOI 10.1137/1104015](https://doi.org/10.1137/1104015)
