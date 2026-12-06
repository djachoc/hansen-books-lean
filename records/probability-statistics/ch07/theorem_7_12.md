[Probability and Statistics: records](../README.md) / [`ch07`](README.md)

### Theorem 7.12

**Depends on:** Definition 7.5, Theorem 7.13, Theorem A.6, Theorem A.2

**Regime.** i.i.d. observations with a finite first absolute moment. The printed proof additionally assumes a finite second moment.

**Delivers.** Almost sure convergence of the sample mean to the population expectation.

**Statement.**
**Theorem 7.12 Strong Law of Large Numbers (SLLN)**. If $X _ {i}$ are independent and identically distributed and $𝔼\vert X\vert\lt\infty$, then as $n \rightarrow \infty$,

$$
    \bar{X} _ {n}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i} \underset{a . s .}{\longrightarrow} 𝔼[X] .
$$

**Proof.**
Without loss of generality assume $𝔼[X]=0$. We will use the algebraic fact

$$
    \sum _ {i=m+1}^{\infty} i^{-2} \leq \frac{1}{m} \qquad (7.12)
$$

which can be deduced by noting that $\sum _ {i=m+1}^{\infty} i^{-2}$ is the sum of the unit width rectangles under the curve $x^{-2}$ from $m$ to infinity whose summed area is less than the integral.

Define $S _ {n}=\sum _ {i=1}^{n} i^{-1} X _ {i}$. By the Kronecker Lemma (Theorem A.6) if $S _ {n}$ converges then $\lim _ {n \rightarrow \infty} \bar{X} _ {n}=0$. The Cauchy criterion (Theorem A.2) states that $S _ {n}$ converges if for all ${\epsilon\gt0}$

$$
    \inf _ {m} \sup _ {j\gt m}\left\vert S _ {j}-S _ {m}\right\vert \leq \epsilon .
$$

Let $A _ {\epsilon}$ be this event. Its complement is

$$
    A _ {\epsilon}^{c}=\bigcap _ {m=1}^{\infty}\left\lbrace\sup _ {j\gt m}\left\vert\sum _ {i=m+1}^{j} \frac{1}{i} X _ {i}\right\vert\gt\epsilon\right\rbrace .
$$

This has probability

$$
    ℙ\left[A _ {\epsilon}^{c}\right] \leq \lim _ {m \rightarrow \infty} ℙ\left[\sup _ {j\gt m}\left\vert\sum _ {i=m+1}^{j} \frac{1}{i} X _ {i}\right\vert\gt\epsilon\right] \leq \lim _ {m \rightarrow \infty} \frac{1}{\epsilon^{2}} \sum _ {i=m+1}^{\infty} \frac{1}{i^{2}} 𝔼\left[X^{2}\right] \leq \lim _ {m \rightarrow \infty} \frac{𝔼\left[X^{2}\right]}{\epsilon^{2}} \frac{1}{m}=0 .
$$

The second inequality is Kolmogorov's (Theorem 7.13) and the following is (7.12). Hence for all ${\epsilon\gt0}$, $ℙ\left[A _ {\epsilon}^{c}\right]=0$ and $ℙ\left[A _ {\epsilon}\right]=1$. Hence with probability one $S _ {n}$ converges.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 7.12 under $𝔼\vert X\vert \lt \infty$ and converse): In the printed $𝔼[X^{2}] \lt \infty$ proof, two measure-theoretic steps complete lines 563–566: (i) passing from $\max _ {m+1 \le j \le N} \vert\sum _ {i=m+1}^{j} i^{-1}X _ {i}\vert$ in `Theorem 7.13` to $\sup _ {j \gt m} \vert\sum _ {i=m+1}^{j} i^{-1}X _ {i}\vert$ uses continuity of probability from below as $N \to \infty$, and (ii) passing from $ℙ[A _ {\epsilon}] = 1$ (${\epsilon \gt 0}$) to $ℙ[S _ {n} \text{ converges}] = 1$ intersects over $\epsilon _ {k} = 1 / k$ ($k \in ℕ _ {\gt0}$) via `Theorem A.2` (Davidson (1994, Corollary 20.2)), establishing Kolmogorov's criterion that $\sum _ {i=1}^{\infty} Y _ {i}$ converges a.s. for any mutually independent mean-zero $(Y _ {i}) _ {i \ge 1}$ with $\sum _ {i=1}^{\infty} 𝔼[Y _ {i}^{2}] \lt \infty$. *Complete proof under* $𝔼\vert X _ {1}\vert \lt \infty$ (Bass (2024, Theorem 21.16); stationary ergodic extension `hansen_2022_econometrics :: Theorem 14.4` and `hansen_2022_econometrics :: Theorem 14.9`): let $\mu = 𝔼[X _ {1}]$ and truncate $\widetilde{X} _ {i} = X _ {i}\mathbb{1}\lbrace\vert X _ {i}\vert \le i\rbrace$ ($i \ge 1$). First (Bass (2024, Lemma 21.14); Davidson (1994, Theorem 20.3)), Tonelli's theorem gives $\sum _ {i=1}^{\infty} ℙ[X _ {i} \ne \widetilde{X} _ {i}] = \sum _ {i=1}^{\infty} ℙ[\vert X _ {1}\vert \gt i] = \sum _ {k=1}^{\infty} k\thinspace ℙ[k \lt \vert X _ {1}\vert \le k + 1] \le 𝔼\vert X _ {1}\vert \lt \infty$, so the first Borel–Cantelli lemma (Bass (2024, Lemma 21.9)) implies $X _ {i} = \widetilde{X} _ {i}$ eventually a.s. and $n^{-1}\sum _ {i=1}^{n}(X _ {i} - \widetilde{X} _ {i}) \overset{a.s.\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} 0$. Second (Bass (2024, Lemma 21.15)), setting $B _ {1} = \lbrace\vert X _ {1}\vert \le 1\rbrace$ and $B _ {k} = \lbrace k - 1 \lt \vert X _ {1}\vert \le k\rbrace$ ($k \ge 2$), $X _ {1}^{2} \le k\vert X _ {1}\vert$ on $B _ {k}$ and (7.12) gives $\sum _ {i=k}^{\infty} i^{-2} \le 2 / k$ for all $k \ge 1$ ($1 + \sum _ {i=2}^{\infty} i^{-2} \le 2$ at $k = 1$; $\sum _ {i=k}^{\infty} i^{-2} \le (k - 1)^{-1} \le 2 / k$ for $k \ge 2$), so Tonelli's theorem yields $\sum _ {i=1}^{\infty} i^{-2}\mathop{\mathrm{var}}\nolimits[\widetilde{X} _ {i}] \le \sum _ {i=1}^{\infty} i^{-2}\sum _ {k=1}^{i} 𝔼[X _ {1}^{2}\mathbb{1} _ {B _ {k}}] = \sum _ {k=1}^{\infty} 𝔼[X _ {1}^{2}\mathbb{1} _ {B _ {k}}]\sum _ {i=k}^{\infty} i^{-2} \le \sum _ {k=1}^{\infty} k\thinspace 𝔼[\vert X _ {1}\vert\mathbb{1} _ {B _ {k}}] (2 / k) = 2𝔼\vert X _ {1}\vert \lt \infty$. By Kolmogorov's convergence criterion (`Theorem 7.13`; `hansen_2022_econometrics :: Result (Kolmogorov's Inequality B.51)`), $\sum _ {i=1}^{n} i^{-1}(\widetilde{X} _ {i} - 𝔼[\widetilde{X} _ {i}])$ converges a.s., and Kronecker's Lemma (`Theorem A.6`) gives $n^{-1}\sum _ {i=1}^{n}(\widetilde{X} _ {i} - 𝔼[\widetilde{X} _ {i}]) \overset{a.s.\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} 0$. Third, `Theorem A.26` gives $𝔼[\widetilde{X} _ {i}] \to \mu$, so `Theorem A.4` (Davidson (1994, Theorem 2.26)) gives $n^{-1}\sum _ {i=1}^{n} 𝔼[\widetilde{X} _ {i}] \to \mu$, proving $\bar{X} _ {n} \overset{a.s.\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} \mu$. *Converse*: if i.i.d. $\bar{X} _ {n} \overset{a.s.\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} c \in ℝ$, then $n^{-1}X _ {n} = \bar{X} _ {n} - \frac{n-1}{n}\bar{X} _ {n-1} \overset{a.s.\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} 0$, so $ℙ[\vert X _ {n}\vert \ge n \text{ i.o.}] = 0$; by mutual independence and Bass (2024, Lemma 21.9) part (2), $\sum _ {n=1}^{\infty} ℙ[\vert X _ {1}\vert \ge n] \lt \infty$, whence $𝔼\vert X _ {1}\vert = \int _ {0}^{\infty} ℙ[\vert X _ {1}\vert \gt x]\thinspace dx \le 1 + \sum _ {n=1}^{\infty} ℙ[\vert X _ {1}\vert \ge n] \lt \infty$ by Bass (2024, Proposition 21.4).

**Note.** Section 7.13 explicitly strengthens the moment condition for this proof and refers to Ash or Billingsley for the complete argument. Section 7.13 Almost Sure Convergence and the Strong Law. Source passage: Ch_07/Ch_07.md, lines 431-435; proof lines 540-566; manuscript p. 159.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch07/UniformAndStrongLaws.lean#L481-L490)
