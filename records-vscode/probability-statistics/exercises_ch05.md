<!-- Source: Hansen, Bruce E. (2022). Probability and Statistics for Economists. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23594-3 — exercises_ch05.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 19 entries (19 Exercise); 19 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xvi + 383 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Exercise 5.1

**Depends on:** Definition 5.1, Theorem A.27

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 5.1** Verify that $\int_{-\infty}^{\infty} \phi(z) d z=1$. Use a change-of-variables and the Gaussian integral (Theorem A.27).

**Note.** Asks for a proof of Theorem 5.1. Section 5.12 Exercises. Source passage: Ch_05/Ch_05.md, lines 709-709; manuscript p. 126.

---

### Exercise 5.2

**Depends on:** Definition 5.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 5.2** For the standard normal density $\phi(x)$, show that $\phi^{\prime}(x)=-x \phi(x)$.

**Note.** Section 5.12 Exercises. Source passage: Ch_05/Ch_05.md, lines 711-711; manuscript p. 126.

---

### Exercise 5.3

**Depends on:** Definition 5.1, Exercise 5.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 5.3** Use Exercise 5.2 and integration by parts to show that $\mathbb{E}\left[Z^{2}\right]=1$ for $Z \sim \mathrm{~N}(0,1)$.

**Note.** Asks for the second-moment calculation cited immediately before Theorem 5.5. Section 5.12 Exercises. Source passage: Ch_05/Ch_05.md, lines 713-713; manuscript p. 126.

---

### Exercise 5.4

**Depends on:** Definition 5.1, Exercise 5.2, Exercise 5.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 5.4** Use Exercises 5.2 and 5.3 plus integration by parts to show that $\mathbb{E}\left[Z^{4}\right]=3$ for $Z \sim \mathrm{~N}(0,1)$.

**Note.** Section 5.12 Exercises. Source passage: Ch_05/Ch_05.md, lines 715-715; manuscript p. 126.

---

### Exercise 5.5

**Depends on:** Definition 5.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 5.5** Show that the moment generating function (MGF) of $Z \sim \mathrm{~N}(0,1)$ is $m(t)=\mathbb{E}[\exp (t Z)]=\exp \left(t^{2} / 2\right)$.

**Note.** Section 5.12 Exercises. Source passage: Ch_05/Ch_05.md, lines 717-717; manuscript p. 126.

---

### Exercise 5.6

**Depends on:** Definition 5.2, Exercise 5.5

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 5.6** Show that the MGF of $X \sim \mathrm{~N}\left(\mu, \sigma^{2}\right)$ is $m(t)=\mathbb{E}[\exp (t X)]=\exp \left(t \mu+t^{2} \sigma^{2} / 2\right)$.

**Hint (unverified, from source exercise, not a proof):**
Hint: Write $X=\mu+\sigma Z$.

**Note.** Asks for a proof of Theorem 5.3. Section 5.12 Exercises. Source passage: Ch_05/Ch_05.md, lines 719-719; manuscript p. 126.

---

### Exercise 5.7

**Depends on:** Definition 5.1, Exercise 5.5

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 5.7** Use the MGF from Exercise 5.5 to verify that $\mathbb{E}\left[Z^{2}\right]=m^{\prime \prime}(0)=1$ and $\mathbb{E}\left[Z^{4}\right]=m^{(4)}(0)=3$.

**Note.** Section 5.12 Exercises. Source passage: Ch_05/Ch_05.md, lines 722-722; manuscript p. 126.

---

### Exercise 5.8

**Depends on:** Definition 5.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 5.8** Find the convolution of the normal density $\phi(x)$ with itself, $\int_{-\infty}^{\infty} \phi(x) \phi(y-x) d x$. Show that it can be written as a normal density.

**Note.** Section 5.12 Exercises. Source passage: Ch_05/Ch_05.md, lines 724-724; manuscript p. 126.

---

### Exercise 5.9

**Depends on:** Theorem 5.20, Theorem 3.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 5.9** Show that if $T$ is distributed student t with $r>2$ degrees of freedom that $\operatorname{var}[T]=\frac{r}{r-2}$.

**Hint (unverified, from source exercise, not a proof):**
Hint: Use Theorems 3.3 and 5.20.

**Note.** Section 5.12 Exercises. Source passage: Ch_05/Ch_05.md, lines 726-726; manuscript p. 126.

---

### Exercise 5.10

**Depends on:** Definition 5.1, Definition 5.4

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 5.10** Write the multivariate $\mathrm{N}\left(0, \boldsymbol{I}_{k}\right)$ density as the product of $\mathrm{N}(0,1)$ density functions. That is, show that

$$
\frac{1}{(2 \pi)^{k / 2}} \exp \left(-\frac{x^{\prime} x}{2}\right)=\phi\left(x_{1}\right) \cdots \phi\left(x_{k}\right) .
$$

**Note.** Asks for the factorization in Result (5.7 product density of independent standard normals), derived immediately before Definition 5.4. Section 5.12 Exercises. Source passage: Ch_05/Ch_05.md, lines 729-733; manuscript p. 126.

---

### Exercise 5.11

**Depends on:** Definition 5.4, Exercise 5.5

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 5.11** Show that the MGF of $Z \in \mathbb{R}^{m}$ is $\mathbb{E}\left[\exp \left(t^{\prime} Z\right)\right]=\exp \left(\frac{1}{2} t^{\prime} t\right)$ for $t \in \mathbb{R}^{m}$.

**Hint (unverified, from source exercise, not a proof):**
Hint: Use Exercise 5.5 and the fact that the elements of $Z$ are independent.

**Note (addendum).** The exercise does not state the distribution of $Z$. Read $Z \sim \mathrm{N}(0,\boldsymbol{I}_{m})$, the multivariate standard normal distribution of Definition 5.4: the MGF to be shown is the MGF of that distribution, and the hint then applies Exercise 5.5 to each of the independent $\mathrm{N}(0,1)$ elements of $Z$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume integer dimension $m \ge 1$ and $Z \sim \mathrm{N}(0, \boldsymbol{I}_{m})$ as in `Definition 5.4`.

**Note.** Section 5.12 Exercises. Source passage: Ch_05/Ch_05.md, lines 735-735; manuscript p. 126.

---

### Exercise 5.12

**Depends on:** Definition 5.5, Exercise 5.11

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 5.12** Show that the MGF of $X \sim \mathrm{~N}(\mu, \Sigma) \in \mathbb{R}^{m}$ is

$$
M(t)=\mathbb{E}\left[\exp \left(t^{\prime} X\right)\right]=\exp \left(t^{\prime} \mu+\frac{1}{2} t^{\prime} \Sigma t\right) .
$$

**Hint (unverified, from source exercise, not a proof):**
Hint: Write $X=\mu+\Sigma^{1 / 2} Z$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume integer $m \ge 1$, $\mu \in \mathbb{R}^{m}$, symmetric positive semidefinite $\Sigma \in \mathbb{R}^{m \times m}$ ($\Sigma \ge 0$), and $t \in \mathbb{R}^{m}$; in the hint, $\Sigma^{1/2}$ denotes the unique symmetric positive semidefinite square root satisfying $(\Sigma^{1/2})' = \Sigma^{1/2} \ge 0$ and $\Sigma^{1/2}\Sigma^{1/2} = \Sigma$ (Horn and Johnson (2012, Theorem 7.2.6); `hansen_2022_econometrics :: Definition (A.13 matrix square root)`) with $Z \sim \mathrm{N}(0, \boldsymbol{I}_{m})$ (or any matrix factor $\boldsymbol{B}$ with $\boldsymbol{B}\boldsymbol{B}' = \Sigma$ as in `Definition 5.5`, without requiring $\Sigma$ to be invertible).

**Note.** Asks for a proof of Theorem 5.14. Section 5.12 Exercises. Source passage: Ch_05/Ch_05.md, lines 738-742; manuscript p. 127.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Exercise 5.13

**Depends on:** Definition 5.5, Exercise 5.11, Exercise 5.12

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 5.13** Show that the characteristic function of $X \sim \mathrm{~N}(\mu, \Sigma) \in \mathbb{R}^{m}$ is

$$
C(t)=\mathbb{E}\left[\exp \left(i t^{\prime} X\right)\right]=\exp \left(i \mu^{\prime} t-\frac{1}{2} t^{\prime} \Sigma t\right)
$$

for $t \in \mathbb{R}^{m}$.

**Hint (unverified, from source exercise, not a proof):**
Hint: Start with $m=1$. Establish $\mathbb{E}[\exp (i t Z)]=\exp \left(-\frac{1}{2} t^{2}\right)$ by integration. Then generalize to $X \sim \mathrm{~N}(\mu, \Sigma)$ for $t \in \mathbb{R}^{m}$ using the same steps as in Exercises 5.11 and 5.12.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume integer $m \ge 1$, $\mu \in \mathbb{R}^{m}$, and symmetric positive semidefinite $\Sigma \in \mathbb{R}^{m \times m}$ ($\Sigma \ge 0$); because Chapters 1–5 define expectation only for real-valued random variables (characteristic functions are introduced later in Chapter 9), interpret the complex-valued expectation via Euler's formula $\exp(iu) = \cos u + i\sin u$ as $\mathbb{E}[\exp(it'X)] := \mathbb{E}[\cos(t'X)] + i\mathbb{E}[\sin(t'X)] \in \mathbb{C}$ (well-defined since $|\cos(t'X)| \le 1$ and $|\sin(t'X)| \le 1$).

**Note.** Section 5.12 Exercises. Source passage: Ch_05/Ch_05.md, lines 746-752; manuscript p. 127.

---

### Exercise 5.14

**Depends on:** Definition 5.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 5.14** A random variable is $Y=\sqrt{Q} e$ where $e \sim \mathrm{~N}(0,1), Q \sim \chi_{1}^{2}$, and $e$ and $Q$ are independent. It will be helpful to know that $\mathbb{E}[e]=0, \mathbb{E}\left[e^{2}\right]=1, \mathbb{E}\left[e^{3}\right]=0, \mathbb{E}\left[e^{4}\right]=3, \mathbb{E}[Q]=1$, and $\operatorname{var}[Q]=2$. Find

(a) $\mathbb{E}[Y]$.

(b) $\mathbb{E}\left[Y^{2}\right]$.

(c) $\mathbb{E}\left[Y^{3}\right]$.

(d) $\mathbb{E}\left[Y^{4}\right]$.

(e) Compare these four moments with those of $\mathrm{N}(0,1)$. What is the difference? (Be explicit.)

**Note.** The question supplies the moments of e and Q. The chi-square distribution is defined in Section 3.16. Section 5.12 Exercises. Source passage: Ch_05/Ch_05.md, lines 755-765; manuscript p. 127.

---

### Exercise 5.15

**Depends on:** Definition 5.1, Theorem 5.5, Theorem 5.6

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 5.15** Let $X=\sum_{i=1}^{n} a_{i} e_{i}^{2}$ where $a_{i}$ are constants and $e_{i}$ are independent $\mathrm{N}(0,1)$. Find the following:

(a) $\mathbb{E}[X]$.

(b) $\operatorname{var}[X]$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume integer $n \ge 1$, deterministic real constants $a_{1}, \dots, a_{n} \in \mathbb{R}$, and mutually independent $e_{1}, \dots, e_{n} \sim \mathrm{N}(0, 1)$ (pairwise independence suffices for both parts (a) and (b)).

**Note.** Section 5.12 Exercises. Source passage: Ch_05/Ch_05.md, lines 767-771; manuscript p. 127.

---

### Exercise 5.16

**Depends on:** Theorem 5.22

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 5.16** Show that if $Q \sim \chi_{k}^{2}(\lambda)$, then $\mathbb{E}[Q]=k+\lambda$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume integer degrees of freedom $k \ge 1$ (when using the normal representation of `Theorem 5.22`, or any real $k > 0$ under the Poisson-mixture density of `Definition (3.19 non-central chi-square distribution)`) and noncentrality parameter $\lambda \ge 0$.

**Note.** Section 3.19 gives the noncentral chi-square density. Theorem 5.22 gives its normal quadratic-form representation. Section 5.12 Exercises. Source passage: Ch_05/Ch_05.md, lines 773-773; manuscript p. 127.

---

### Exercise 5.17

**Depends on:** Definition 5.2, Theorem 5.15

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 5.17** Suppose $X_{i}$ are independent $\mathrm{N}\left(\mu_{i}, \sigma_{i}^{2}\right)$. Find the distribution of the weighted sum $\sum_{i=1}^{n} w_{i} X_{i}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume integer $n \ge 1$, $\mu_{i} \in \mathbb{R}$, $\sigma_{i} \ge 0$, deterministic real weights $w_{1}, \dots, w_{n} \in \mathbb{R}$, and *mutual* independence of $(X_{1}, \dots, X_{n})$ (pairwise independence of normal variables does not ensure joint normality or normality of sums: for example, $(X_{1}, X_{2}, X_{3})$ with joint density $\phi(x_{1})\phi(x_{2})\phi(x_{3})[1 + x_{1}x_{2}x_{3}e^{-(x_{1}^{2}+x_{2}^{2}+x_{3}^{2})/2}] > 0$ on $\mathbb{R}^{3}$ are pairwise independent $\mathrm{N}(0, 1)$, yet $\mathbb{E}[(X_{1} + X_{2} + X_{3})^{3}] = 6\mathbb{E}[X_{1}X_{2}X_{3}] > 0$ so $X_{1} + X_{2} + X_{3}$ is not normal).

**Note.** Section 5.12 Exercises. Source passage: Ch_05/Ch_05.md, lines 775-775; manuscript p. 127.

---

### Exercise 5.18

**Depends on:** Definition 5.5, Theorem 5.15

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 5.18** Show that if $e \sim \mathrm{N}\left(0, \boldsymbol{I}_{n} \sigma^{2}\right)$ and $\boldsymbol{H}^{\prime} \boldsymbol{H}=\boldsymbol{I}_{n}$ then $u=\boldsymbol{H}^{\prime} e \sim \mathrm{~N}\left(0, \boldsymbol{I}_{n} \sigma^{2}\right)$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume integer $n \ge 1$, $\sigma \ge 0$, and that $\boldsymbol{H} \in \mathbb{R}^{n \times n}$ is a deterministic *square* $n \times n$ orthogonal matrix (implied jointly by conformability of $\boldsymbol{H}'e$ for $e \in \mathbb{R}^{n}$ and $\boldsymbol{H}'\boldsymbol{H} = \boldsymbol{I}_{n}$).

**Note.** Section 5.12 Exercises. Source passage: Ch_05/Ch_05.md, lines 777-777; manuscript p. 127.

---

### Exercise 5.19

**Depends on:** Definition 5.5, Theorem 5.15

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 5.19** Show that if $e \sim \mathrm{N}(0, \Sigma)$ and $\Sigma=\boldsymbol{A} \boldsymbol{A}^{\prime}$ then $u=\boldsymbol{A}^{-1} e \sim \mathrm{~N}\left(0, \boldsymbol{I}_{n}\right)$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume integer $n \ge 1$, $e \in \mathbb{R}^{n}$, strictly positive definite $\Sigma \in \mathbb{R}^{n \times n}$ ($\Sigma > 0$), and a deterministic square nonsingular matrix $\boldsymbol{A} \in \mathbb{R}^{n \times n}$ ($\det \boldsymbol{A} \ne 0$), since rectangular or singular factors $\Sigma = \boldsymbol{A}\boldsymbol{A}'$ permitted by `Definition 5.5` do not admit an inverse $\boldsymbol{A}^{-1}$.

**Note.** Section 5.12 Exercises. Source passage: Ch_05/Ch_05.md, lines 779-779; manuscript p. 127.
