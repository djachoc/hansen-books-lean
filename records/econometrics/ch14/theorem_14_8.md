[Econometrics: records](../README.md) / [`ch14`](README.md)

### Theorem 14.8

**Depends on:** Definition 14.2, Definition (14.7 ergodicity), Definition (14.7 time-shift invariant and trivial events)

**Regime.** strictly stationary series Y_t in R^m; no moment condition

**Delivers.** equivalence between ergodicity and Cesaro asymptotic independence of shifted events (14.5)

**Statement.**
**Theorem 14.8** A stationary series $Y _ {t} \in ℝ^{m}$ is ergodic iff for all events $A$ and $B$

$$
    \lim _ {n \rightarrow \infty} \frac{1}{n} \sum _ {\ell=1}^{n} ℙ\left[A _ {\ell} \cap B\right]=ℙ[A] ℙ[B] . \qquad (14.5)
$$

**Proof.** Not proved in source. The book says: "See Walters (1982), Corollary 1.14.2, or Davidson (1994), Theorem 14.7."

**Note (addendum).** Mathematical completion (omitted proof of Theorem 14.8): First, note two precision points: (i) the events $A, B$ must belong to the canonical process $\sigma$-algebra $𝒢 _ Y = ℬ(ℝ^m)^{\otimes ℤ}$ (with $A _ k := T^{-k}(A)$, so $ℙ _ Y(A _ k \cap B) = ℙ _ Y(T^{-k}(A) \cap B)$ for a strictly stationary ergodic process $(Y _ t) _ {t \in ℤ}$); (ii) the source's citation "Theorem 14.7 of Davidson (1994)" refers to Davidson (1994, Theorem 13.13) (see also Walters (1982, Theorem 1.14) / von Neumann's Mean Ergodic Theorem, Reed and Simon (1980, Theorem II.11)). To keep the derivation chain `Theorem 14.8` $\Rightarrow$ `Theorem 14.7` $\Rightarrow$ `Theorem 14.9` completely non-circular (Davidson proves his Theorem 13.13 from Birkhoff's theorem, whereas Hansen proves `Theorem 14.9` from `Theorem 14.8`), we give the direct self-contained Hilbert-space proof of von Neumann's Mean Ergodic Theorem on $H := L^2(\Omega _ Y, 𝒢 _ Y, ℙ _ Y)$. Define the Koopman operator $(U f)(y) := f(T y)$ for $f \in H$; because $T$ is a measure-preserving bijection ($ℙ _ Y \circ T^{-1} = ℙ _ Y$), $U : H \to H$ is a unitary linear operator ($\Vert Uf\Vert _ 2 = \Vert f\Vert _ 2$, $U^\ast = U^{-1}$). Let $F := \lbrace f \in H : Uf = f\rbrace$ be the closed subspace of $U$-invariant functions, and let $R := \overline{\mathop{\mathrm{ran}}\nolimits}(I - U)$ be the $L^2$-closure of $\lbrace g - Ug : g \in H\rbrace$. If $h \in R^\perp$, then for every $g \in H$, $0 = \langle h, g - Ug \rangle = \langle h - U^\ast h, g \rangle$, so $U^\ast h = h$ and hence $Uh = UU^\ast h = h$, proving $R^\perp \subseteq F$; conversely, if $f \in F$, then $\langle f, g - Ug \rangle = \langle f - U^\ast f, g \rangle = 0$ for all $g \in H$, so $F = R^\perp$ and $H = F \oplus R$ as an orthogonal direct sum. Next, by ergodicity (`Definition (14.7 time-shift invariant and trivial events)`), any $f \in F$ has a representative with $\lbrace y : f(y) \gt c\rbrace$ $T$-invariant up to $ℙ _ Y$-null sets, hence of probability ${0}$ or ${1}$ for every $c \in ℚ$, forcing $f = 𝔼[f]$ $ℙ _ Y$-a.s.; thus $F = \mathop{\mathrm{span}}\nolimits\lbrace1\rbrace$ and the orthogonal projection onto $F$ is $P _ F f = 𝔼[f]$. Now for any $f = g - Ug \in \mathop{\mathrm{ran}}\nolimits(I - U)$, the Cesàro averages telescope: $\frac{1}{n}\sum _ {k=1}^n U^k(g - Ug) = \frac{1}{n}(Ug - U^{n+1}g)$, so $\Vert\frac{1}{n}\sum _ {k=1}^n U^k f\Vert _ 2 \le \frac{2\Vert g\Vert _ 2}{n} \to 0$ as $n \to \infty$. Since $\Vert\frac{1}{n}\sum _ {k=1}^n U^k\Vert _ {\mathrm{op}} \le 1$, density of $\mathop{\mathrm{ran}}\nolimits(I - U)$ in $R$ gives $\Vert\frac{1}{n}\sum _ {k=1}^n U^k r\Vert _ 2 \to 0$ for all $r \in R$. Decomposing $\mathbb{1} _ A = ℙ _ Y(A) + r _ A$ with $r _ A \in R$ gives $\big\Vert\frac{1}{n}\sum _ {k=1}^n \mathbb{1} _ {T^{-k}(A)} - ℙ _ Y(A)\big\Vert _ 2 = \big\Vert\frac{1}{n}\sum _ {k=1}^n U^k r _ A\big\Vert _ 2 \to 0$; taking the $L^2$ inner product with $\mathbb{1} _ B$ and applying Cauchy-Schwarz yields $\big\vert\frac{1}{n}\sum _ {k=1}^n ℙ _ Y(A _ k \cap B) - ℙ _ Y(A)ℙ _ Y(B)\big\vert \le \big\Vert\frac{1}{n}\sum _ {k=1}^n \mathbb{1} _ {T^{-k}(A)} - ℙ _ Y(A)\big\Vert _ 2 \Vert\mathbb{1} _ B\Vert _ 2 \to 0$. Conversely, if (14.5) holds for all $A, B$, take $A = B$ shift-invariant: then $A _ {\ell} \cap A = A$, so $ℙ _ Y(A) = ℙ _ Y(A)^{2} \in \lbrace0, 1\rbrace$ and $(Y _ t)$ is ergodic.

**Note.** Section 14.7 Ergodicity. Source passage: Ch_14/Ch_14.md, lines 226-230; manuscript p. 452.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Reed, Michael and Barry Simon (1980): *Methods of Modern Mathematical Physics I: Functional Analysis*, Revised and Enlarged Edition, Academic Press. · [ISBN 0-12-585050-6](https://openlibrary.org/isbn/0125850506) (3) Walters, Peter (1982): *An Introduction to Ergodic Theory*, Springer. · [DOI 10.1007/978-1-4612-5775-2](https://doi.org/10.1007/978-1-4612-5775-2) · [ISBN 0-387-90599-5](https://openlibrary.org/isbn/0387905995)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/Ergodicity.lean#L104-L115)
