[Econometrics: records](../README.md) / [`ch26`](README.md)

### Definition (26.7 Monte Carlo integration for mixed logit)

**Depends on:** Definition (26.7 mixed logit model and log-likelihood)

**Statement.**
The integral in (26.14) is not available in closed form. A standard numerical implementation ${ }^{9}$ is Monte Carlo integration (estimation by simulation). This technique works as follows.Let $\left\lbrace\eta _ {1}, \ldots, \eta _ {G}\right\rbrace$ be a set of i.i.d. pseudo-random draws from $F(\eta \mid \alpha)$. The simulation estimator of (26.14) is

$$
    \widetilde{P} _ {j}(w, x)=\frac{1}{G} \sum _ {g=1}^{G} P _ {j}\left(w, x \mid \eta _ {g}\right) .
$$

As $G$ increases this converges in probability to (26.14). Monte Carlo integration is computationally more efficient than numerical integration when the dimension of $\eta$ is three or larger, but is considerably more computationally intensive than non-random conditional logit.

**Referenced equations:**

$$
    P _ {j}(w, x)=\int P _ {j}(w, x \mid \eta) d F(\eta \mid \alpha) . \qquad (26.14)
$$

**Note (addendum).** Mathematical completion (simulation bias and $\sqrt{n}/G \to 0$ rate for Maximum Simulated Likelihood): To ensure $\theta \mapsto \widetilde{\ell} _ {n}(\theta) := \sum _ {i=1}^{n}\sum _ {j=1}^{J}\mathbb{1}\lbrace Y _ {i} = j\rbrace\log\widetilde{P} _ {j}(W _ {i}, X _ {i} \mid \theta)$ is smooth and independent across observations, one draws underlying primitives $u _ {i g}$ ($i = 1, \dots, n$, $g = 1, \dots, G$, held fixed across optimization iterations) independently across both $i$ and $g$ and sets $\eta _ {ig} = h(u _ {ig}; \alpha)$ (e.g., $\eta _ {ig} = \gamma + Lu _ {ig}$ for $u _ {ig} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(0, I){}$). For fixed $(w, x, \theta)$, $𝔼 _ {u}[\widetilde{P} _ {j}(w, x)] = P _ {j}(w, x)$ is unbiased and $\widetilde{P} _ {j}(w, x) \overset{a.s.\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} P _ {j}(w, x)$ as $G \to \infty$ (`hansen_2022_probabilitystatistics :: Theorem 7.12`). However, because $\log$ is strictly concave, Jensen's inequality implies downward bias $𝔼 _ {u}[\log\widetilde{P} _ {j}] \lt \log P _ {j}$: a second-order Taylor expansion around $P _ {j} \gt 0$ gives $𝔼 _ {u}[\log\widetilde{P} _ {j}] - \log P _ {j} = -\frac{\mathop{\mathrm{var}}\nolimits _ {u}(P _ {j}(w, x \mid \eta _ {i1}))}{2GP _ {j}^{2}} + O(G^{-2})$, inducing an $O(G^{-1})$ bias in the simulated score. Summing across $n$ independent individuals decomposes $\frac{1}{\sqrt{n}}\nabla _ {\theta}\widetilde{\ell} _ {n}(\theta _ {0}) = \frac{1}{\sqrt{n}}\nabla _ {\theta}\ell _ {n}(\theta _ {0}) + O _ {p}(G^{-1/2}) + O _ {p}(\sqrt{n}/G)$ (Lee (1995); Hajivassiliou and Ruud (1994); Gouriéroux and Monfort (1996); Train (2009, Section 10.3), writing $R \equiv G$ draws per observation): if $G$ is fixed as $n \to \infty$, the MSL estimator $\widehat{\theta} _ {\mathrm{MSL}}$ is inconsistent; if $G \to \infty$ with $\sqrt{n}/G \to c \in (0, \infty)$, $\widehat{\theta} _ {\mathrm{MSL}}$ is consistent but $\sqrt{n}(\widehat{\theta} _ {\mathrm{MSL}} - \theta _ {0})$ exhibits non-zero asymptotic bias proportional to $c$; and if $G \to \infty$ with $\sqrt{n}/G \to 0$ (equivalently $\sqrt{n}/R \to 0$), $\sqrt{n}(\widehat{\theta} _ {\mathrm{MSL}} - \widehat{\theta} _ {\mathrm{MLE}}) = o _ {p}(1)$, so MSL is asymptotically equivalent to exact MLE (while in dimension $d = \dim(\eta)$, Monte Carlo's $O(G^{-1/2})$ root-MSE beats $G$-node tensor quadrature's $O(G^{-r/d})$ error for $d \ge 3$ when smoothness $r$ is moderate).

**Note.** Footnote 9 notes that when the random coefficient eta is scalar, numerical integration by quadrature is computationally more efficient. Section 26.7 Mixed Logit. Source passage: Ch_26/Ch_26.md, lines 383-389; manuscript p. 841.

**Note (references).** (1) Gouriéroux, Christian and Alain Monfort (1996): *Simulation-Based Econometric Methods*, Oxford University Press. · [DOI 10.1093/0198774753.001.0001](https://doi.org/10.1093/0198774753.001.0001) · [ISBN 0-19-877475-3](https://openlibrary.org/isbn/0198774753) (2) Hajivassiliou, Vassilis A. and Paul A. Ruud (1994): “Classical estimation methods for LDV models using simulation,” in Robert F. Engle and Daniel L. McFadden (editors) *Handbook of Econometrics*, Volume 4, 2383-2441, North Holland. · [DOI 10.1016/s1573-4412(05)80009-1](https://doi.org/10.1016/s1573-4412%2805%2980009-1) (3) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (4) Lee, Lung-Fei (1995): “Asymptotic bias in simulated maximum likelihood estimation of discrete choice models,” *Econometric Theory*, 11, 437-483. · [DOI 10.1017/s0266466600009361](https://doi.org/10.1017/s0266466600009361) (5) Train, Kenneth E. (2009): *Discrete Choice Methods with Simulation*, Second Edition, Cambridge University Press. · [DOI 10.1017/CBO9780511753930](https://doi.org/10.1017/CBO9780511753930)
