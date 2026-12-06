[Econometrics: records](../README.md) / [`ch10`](README.md)

### Definition (10.9 bootstrap distribution)

**Depends on:** Definition (10.1 bootstrap)

**Statement.**
To fix notation, let $F$ denote the distribution of an individual observation $W$. (In regression, $W$ is the pair $(Y, X)$.) Let $G _ {n}(u, F)$ denote the distribution of an estimator $\widehat{\theta}$. That is,

$$
    G _ {n}(u, F)=ℙ[\widehat{\theta} \leq u \mid F] .
$$

The bootstrap simultaneously circumvents these two barriers by two clever ideas. First, the bootstrap proposes estimation of $F$ by the empirical distribution function (EDF) $F _ {n}$, which is the simplest nonparametric estimator of the joint distribution of the observations. The EDF is $F _ {n}(w)=n^{-1} \sum _ {i=1}^{n} \mathbb{1}\left\lbrace W _ {i} \leq w\right\rbrace$. (See Section 11.2 of *Probability and Statistics for Economists* for details and properties.) Replacing $F$ with $F _ {n}$ we obtain the idealized bootstrap estimator of the distribution of $\widehat{\theta}$

$$
    G _ {n}^{\ast}(u)=G _ {n}\left(u, F _ {n}\right) . \qquad (10.9)
$$

**Note (addendum).** Mathematical completion: On $(ℝ^m, ℬ(ℝ^m))$, the empirical distribution $P _ n = \frac{1}{n}\sum _ {i=1}^n \delta _ {Y _ i}$ (whose cumulative distribution function in (10.10) is $F _ n(y) = P _ n(\prod _ {j=1}^m (-\infty, y _ j])$ using componentwise vector inequality $Y _ i \le y$) is a random probability measure, i.e. a Markov kernel $\Omega \times ℬ(ℝ^m) \to [0, 1]$. For any Borel-measurable functional $T _ n : (ℝ^m)^n \to ℝ^q$, the ideal bootstrap distribution $G _ n(x, F _ n) = P _ n^{\otimes n}(\lbrace(y _ 1^\ast, \dots, y _ n^\ast) \in (ℝ^m)^n : T _ n(y _ 1^\ast, \dots, y _ n^\ast) \le x\rbrace) = n^{-n}\sum _ {i _ 1=1}^n \dots \sum _ {i _ n=1}^n \mathbb{1}\lbrace T _ n(Y _ {i _ 1}, \dots, Y _ {i _ n}) \le x\rbrace$ is $\sigma(Y _ 1, \dots, Y _ n)$-measurable for each $x \in ℝ^q$ and defines a bona fide multivariate CDF for every $\omega \in \Omega$; note also that in the prose following (10.10), the text's reference to Glivenko–Cantelli (Hansen (2022, Theorem 18.8) as printed for *Probability and Statistics for Economists*) corresponds to `hansen_2022_probabilitystatistics :: Theorem 18.1` (Glivenko–Cantelli: $\sup _ {y \in ℝ} \vert F _ n(y) - F(y)\vert \overset{\mathrm{a.s.}\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} 0$, extended to $ℝ^m$ via the Vapnik–Chervonenkis orthant class in `hansen_2022_probabilitystatistics :: Theorem 18.7`), while `hansen_2022_probabilitystatistics :: Theorem 18.8` is Donsker's functional CLT.

**Note.** Section 10.9 The Bootstrap Distribution. Source passage: Ch_10/Ch_10.md, lines 413-417, 423-427; manuscript p. 268.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
