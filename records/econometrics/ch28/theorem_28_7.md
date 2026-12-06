[Econometrics: records](../README.md) / [`ch28`](README.md)

### Theorem 28.7

**Depends on:** Definition (28.12 true models and model selection rule), Definition 28.2, Definition (28.12 information criterion class), Theorem 28.6

**Regime.** Nested true models $ℳ _ 1 \subset ℳ _ 2$ in $\overline{ℳ}^\ast$ with $K _ 1 \lt K _ 2$, standard MLE regularity conditions so $\mathrm{LR}\xrightarrow{d}\chi _ {K _ 2-K _ 1}^2$ under $ℳ _ 1$, and bounded penalty $c(n,K)=O(1)$ as $n\to\infty$.

**Delivers.** Asymptotic over-selection $\liminf _ {n\to\infty}ℙ[\widehat{ℳ}=ℳ _ 2\mid ℳ _ 1]\gt0$ when comparing $ℳ _ 1$ and $ℳ _ 2$.

**Statement.**
**Theorem 28.7** Under standard regularity conditions for maximum likelihood estimation, selection based on IC asymptotically over-selects if $c(n, K)=O(1)$ as $n \rightarrow \infty$.

**Proof.**
Take the setting as described in the proof of Theorem 28.6 but now assume $ℳ _ {1} \subset$ $ℳ _ {2}$ and $ℳ _ {1}, ℳ _ {2} \in \overline{ℳ}^{\ast}$. The likelihood ratio statistic satisfies $\mathrm{LR} \xrightarrow[d]{ } \chi _ {r}^{2}$ where $r=K _ {2}-K _ {1}$. Let

$$
    B=\limsup _ {n \rightarrow \infty}\left(c\left(n, K _ {1}\right)-c\left(n, K _ {2}\right)\right)\lt\infty .
$$

Letting $F _ {r}(u)$ denote the $\chi _ {r}^{2}$ distribution function

$$
    \begin{aligned}
    ℙ\left[\widehat{ℳ}=ℳ _ {2}\right] & =ℙ\left[\mathop{\mathrm{LR}}\nolimits\gt\left(c\left(n, K _ {2}\right)-c\left(n, K _ {1}\right)\right)\right] \cr
    & \geq ℙ[\mathop{\mathrm{LR}}\nolimits\gt B] \cr
    & \rightarrow ℙ\left[\chi _ {r}^{2}\gt B\right]=1-F _ {r}(B)\gt0
    \end{aligned}
$$

because $\chi _ {r}^{2}$ has support over the positive real line and $B\lt\infty$. This shows that the selection criterion asymptotically over-selects with positive probability.

**Note (printed slip).** The proof defines $B=\limsup _ {n\to\infty}(c(n,K _ 1)-c(n,K _ 2))$ and then writes $ℙ[\mathrm{LR}\gt(c(n,K _ 2)-c(n,K _ 1))]\geq ℙ[\mathrm{LR}\gt B]$; the indices $K _ 1$ and $K _ 2$ in $B$ are reversed relative to $c(n,K _ 2)-c(n,K _ 1)$ (read $B=\sup _ n(c(n,K _ 2)-c(n,K _ 1))$, which is finite since $c(n,K)=O(1){}$).

**Note (addendum).** Mathematical completion (repairing the index-reversal and multi-model gaps): Assume $\overline{ℳ}$ is finite, $c(n, K) = O(1)$ as $n \to \infty$ for each $K$, and $\overline{ℳ}$ contains at least one strictly nested pair of models. First, for a two-model candidate set $\overline{ℳ} = \lbrace ℳ _ {1}, ℳ _ {2}\rbrace$ with $ℳ _ {1} \subsetneq ℳ _ {2}$ ($r = K _ {2} - K _ {1} \ge 1$) and true parameter $\theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta _ {1})$ under standard Wilks MLE regularity (`hansen_2022_probabilitystatistics :: Theorem 13.6`; van der Vaart (1998, Theorem 16.7)), $\mathrm{LR} _ {2,1} := 2(\ell _ {2,n}(\widehat{\theta} _ {2}) - \ell _ {1,n}(\widehat{\theta} _ {1})) \xrightarrow{d} \chi _ {r}^{2}$. Setting $B := \limsup _ {n\to\infty}(c(n, K _ {2}) - c(n, K _ {1})) \lt \infty$ (correcting the reversed indices in the printed proof), for any ${\eta \gt 0}$ we have $c(n, K _ {2}) - c(n, K _ {1}) \le B + \eta$ eventually, so Portmanteau / continuity of $F _ {r}$ gives $\liminf _ {n\to\infty} P _ {\theta _ {0}}[\widehat{ℳ} = ℳ _ {2}] \ge \lim _ {n\to\infty} P _ {\theta _ {0}}[\mathrm{LR} _ {2,1} \gt B + \eta] = 1 - F _ {r}(B + \eta)$, and letting ${\eta \downarrow 0}$ yields $\liminf _ {n\to\infty} P _ {\theta _ {0}}[\widehat{ℳ} = ℳ _ {2}] \ge 1 - F _ {r}(B) \gt 0$ (equal to $ℙ[\chi _ {r}^{2} \gt 2r] \gt 0$ for AIC). Second, when $\vert\overline{ℳ}\vert \gt 2$ (where $\lbrace\widehat{ℳ} = ℳ _ {2}\rbrace$ is strictly smaller than $\lbrace\mathrm{IC} _ {2} \lt \mathrm{IC} _ {1}\rbrace$), suppose $\overline{ℳ}^{\ast}$ under $\theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta _ {1})$ has a maximal encompassing model $ℳ _ {m}$ strictly nesting every other $ℳ _ {j} \in \overline{ℳ}^{\ast} \setminus \lbrace ℳ _ {m}\rbrace$ ($K _ {m} \gt K _ {j}$). Since $c(n, K) = O(1) \implies c(n, K) = o(n)$, `Theorem 28.6` gives $P _ {\theta _ {0}}[\widehat{ℳ} \notin \overline{ℳ}^{\ast}] \to 0$. In the orthonormalized Fisher-information basis at $\theta _ {0}$, jointly across $j \in \overline{ℳ}^{\ast} \setminus \lbrace ℳ _ {m}\rbrace$, $\mathrm{LR} _ {m,j} \xrightarrow{d} \Vert(𝑰 _ {K _ {m}} - \boldsymbol{\Pi} _ {j})Z\Vert^{2}$ where $Z \sim \mathrm{N}(0, 𝑰 _ {K _ {m}})$ and each $\mathop{\mathrm{col}}\nolimits(\boldsymbol{\Pi} _ {j})$ is a proper subspace ($\dim = K _ {j} \lt K _ {m}$). Choosing a unit vector $u \notin \bigcup _ {j \ne m}\mathop{\mathrm{col}}\nolimits(\boldsymbol{\Pi} _ {j})$ and $C^{\ast} \gt \sup _ {n \ge 1}\max _ {j \ne m}(c(n, K _ {m}) - c(n, K _ {j})) \lt \infty$, the open cone neighborhood of $\sqrt{2C^{\ast}/\min _ {j}\Vert(𝑰 _ {K _ {m}} - \boldsymbol{\Pi} _ {j})u\Vert^{2}}\thinspace u$ has strictly positive Gaussian measure on which $\Vert(𝑰 _ {K _ {m}} - \boldsymbol{\Pi} _ {j})Z\Vert^{2} \gt C^{\ast}$ simultaneously for all $j \ne m$, proving $\liminf _ {n\to\infty} P _ {\theta _ {0}}[\widehat{ℳ} = ℳ _ {m}] \gt 0$ even if $c(n, K)$ oscillates boundedly with $n$ (cf. Shibata (1976)).

**Note.** Section 28.12 Consistent Selection. Source passage: Ch_28/Ch_28.md, lines 582-582; proof lines 1730-1746; manuscript p. 884.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Shibata, Ritei (1976): “Selection of the order of an autoregressive model by Akaike’s information criterion,” *Biometrika*, 63, 117-126. · [DOI 10.1093/biomet/63.1.117](https://doi.org/10.1093/biomet/63.1.117) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Partial Lean 4 proof](../../../lean/Hansen_METRICS/Ch28/ModelSelection.lean#L436-L461). Proved: the result, given the limits of the normalized maximized likelihoods and a limit or bound for the likelihood ratio between nested true models. Not proved: that standard regularity conditions give these inputs. Also: [`theorem_28_7_eventually`](../../../lean/Hansen_METRICS/Ch28/ModelSelection.lean#L404-L434), [`theorem_28_7`](../../../lean/Hansen_METRICS/Ch28/ModelSelection.lean#L370-L402)
