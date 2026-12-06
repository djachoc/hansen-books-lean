<!-- Source: Hansen, Bruce E. (2022). Probability and Statistics for Economists. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23594-3 — exercises_ch10.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 16 entries (16 Exercise); 16 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xvi + 383 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Exercise 10.1

**Depends on:** Definition 10.4, Definition 10.5

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.1** Let $X$ be distributed Poisson: $\pi(k)=\frac{\exp (-\theta) \theta^{k}}{k!}$ for nonnegative integer $k$ and ${\theta\gt0}$.

(a) Find the log-likelihood function $\ell _ {n}(\theta)$.
(b) Find the MLE $\widehat{\theta}$ for $\theta$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $X _ {1}, \dots, X _ {n}$ ($n \ge 1$) are i.i.d. with mass function $\pi(k \mid \theta) = \exp(-\theta)\theta^{k}/k!$ ($k \in \lbrace0, 1, 2, \dots\rbrace$, ${\theta \gt 0}$). For part (b) to admit a maximizer in the stated open parameter space $\Theta = (0, \infty)$, restrict to sample realizations with $\sum _ {i=1}^{n} X _ {i} \gt 0$ (the all-zero realization $X _ {1} = \dots = X _ {n} = 0$ occurs with strictly positive probability $e^{-n\theta} \gt 0$, on which $L _ {n}(\theta) = e^{-n\theta}$ has no maximizer on $(0, \infty)$ unless $\Theta$ is extended to $[0, \infty)$ with $0^{0} := 1$).

**Note.** Section 10.21 Exercises. Source passage: Ch_10/Ch_10.md, lines 1352-1355; manuscript p. 221.

---

### Exercise 10.2

**Depends on:** Definition 10.4, Definition 10.5

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.2** Let $X$ be distributed as $\mathrm{N}\left(\mu, \sigma^{2}\right)$. The unknown parameters are $\mu$ and $\sigma^{2}$.

(a) Find the log-likelihood function $\ell _ {n}\left(\mu, \sigma^{2}\right)$.
(b) Take the first-order condition with respect to $\mu$ and show that the solution for $\widehat{\mu}$ does not depend on $\sigma^{2}$.
(c) Define the concentrated log-likelihood function $\ell _ {n}\left(\widehat{\mu}, \sigma^{2}\right)$. Take the first-order condition for $\sigma^{2}$ and find the MLE $\hat{\sigma}^{2}$ for $\sigma^{2}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $X _ {1}, \dots, X _ {n}$ are i.i.d. $\mathrm{N}(\mu, \sigma^{2})$ with parameter space $(\mu, \sigma^{2}) \in ℝ \times (0, \infty)$ and sample size $n \ge 2$ so that $\sum _ {i=1}^{n}(X _ {i} - \widehat{\mu})^{2} \gt 0$ holds with probability ${1}$ (when $n = 1$, $X _ {1} = \widehat{\mu}$ makes $\ell _ {n}(\widehat{\mu}, \sigma^{2}) = -\frac{1}{2}\log(2\pi\sigma^{2}) \to +\infty$ as $\sigma^{2} \downarrow 0$, so no joint MLE exists in $ℝ \times (0, \infty){}$).

**Note.** Section 10.21 Exercises. Source passage: Ch_10/Ch_10.md, lines 1360-1364; manuscript p. 222.

---

### Exercise 10.3

**Depends on:** Definition 10.4, Definition 10.5

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.3** Let $X$ be distributed Pareto with density $f(x)=\frac{\alpha}{x^{1+\alpha}}$ for $x \geq 1$ and ${\alpha\gt0}$.

(a) Find the log-likelihood function $\ell _ {n}(\alpha)$.
(b) Find the MLE $\widehat{\alpha}$ for $\alpha$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $X _ {1}, \dots, X _ {n}$ ($n \ge 1$) are i.i.d. with Pareto density $f(x \mid \alpha) = \alpha x^{-1-\alpha}$ on $x \ge 1$ (${\alpha \gt 0}$), and in part (b) restrict to realizations where $X _ {i} \gt 1$ for at least one $i$ (which holds with probability ${1}$ under continuous Pareto sampling; if $X _ {1} = \dots = X _ {n} = 1$, $L _ {n}(\alpha) = \alpha^{n}$ has no finite maximizer on $(0, \infty){}$).

**Note.** Section 10.21 Exercises. Source passage: Ch_10/Ch_10.md, lines 1366-1369; manuscript p. 222.

---

### Exercise 10.4

**Depends on:** Definition 10.4, Definition 10.5, Definition (10.7 likelihood score)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.4** Let $X$ be distributed Cauchy with density $f(x)=\frac{1}{\pi\left(1+(x-\theta)^{2}\right)}$ for $x \in ℝ$.

(a) Find the log-likelihood function $\ell _ {n}(\theta)$.
(b) Find the first-order condition for the MLE $\widehat{\theta}$ for $\theta$. You will not be able to solve for $\widehat{\theta}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $X _ {1}, \dots, X _ {n}$ ($n \ge 1$) are i.i.d. observations on $ℝ$ from the Cauchy location family $f(x \mid \theta) = \pi^{-1}(1 + (x - \theta)^{2})^{-1}$ with parameter space $\theta \in \Theta = ℝ$.

**Note.** Section 10.21 Exercises. Source passage: Ch_10/Ch_10.md, lines 1371-1374; manuscript p. 222.

---

### Exercise 10.5

**Depends on:** Definition 10.4, Definition 10.5

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.5** Let $X$ be distributed double exponential with density $f(x)=\frac{1}{2} \exp (-\vert x-\theta\vert)$ for $x \in ℝ$.

(a) Find the log-likelihood function $\ell _ {n}(\theta)$.
(b) Extra challenge: Find the MLE $\widehat{\theta}$ for $\theta$. This is challenging as it is not simply solving the FOC due to the nondifferentiability of the density function.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $X _ {1}, \dots, X _ {n}$ ($n \ge 1$) are i.i.d. observations on $ℝ$ from the logistic location family $f(x \mid \theta) = \frac{\exp(x - \theta)}{(1 + \exp(x - \theta))^{2}}$ with parameter space $\theta \in \Theta = ℝ$.

**Note.** Section 10.21 Exercises. Source passage: Ch_10/Ch_10.md, lines 1376-1379; manuscript p. 222-223.

---

### Exercise 10.6

**Depends on:** Definition (10.7 efficient score), Definition 10.6, Definition 10.7

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.6** Let $X$ be Bernoulli $\pi(X \mid p)=p^{x}(1-p)^{1-x}$.

(a) Calculate the information for $p$ by taking the variance of the score.
(b) Calculate the information for $p$ by taking the expectation of (minus) the second derivative. Did you obtain the same answer?

**Note (printed slip).** In 'π(X ∣ p) = pˣ(1 − p)¹⁻ˣ', read π(x ∣ p) on the left-hand side.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume support $x \in \lbrace0, 1\rbrace$ and an interior parameter $p \in (0, 1)$, since $\log \pi(x \mid p)$ and its first and second derivatives with respect to $p$ divide by $p$ and ${1} - p$ and are undefined at the boundary points $p \in \lbrace0, 1\rbrace$.

**Note.** Section 10.21 Exercises. Source passage: Ch_10/Ch_10.md, lines 1381-1384; manuscript p. 223.

---

### Exercise 10.7

**Depends on:** Definition 10.6, Theorem 10.5

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.7** Take the Pareto model $f(x)=\alpha x^{-1-\alpha}, x \geq 1$. Calculate the information for $\alpha$ using the second derivative.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume parameter domain $\alpha \in (0, \infty)$, which is required for $f(x \mid \alpha) = \alpha x^{-1-\alpha}$ ($x \ge 1$) to integrate to ${1}$ and for $\log f(x \mid \alpha)$ to be real-valued and twice differentiable in $\alpha$.

**Note.** Section 10.21 Exercises. Source passage: Ch_10/Ch_10.md, lines 1386-1386; manuscript p. 223.

---

### Exercise 10.8

**Depends on:** Exercise 10.6, Example (10.3 Bernoulli likelihood maximization), Definition 10.8

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.8** Find the Cramér-Rao lower bound for $p$ in the Bernoulli model (use the results from Exercise 10.6). In Section 10.3 we derived that the MLE for $p$ is $\widehat{p}=\bar{X} _ {n}$. Compute $\mathop{\mathrm{var}}\nolimits[\widehat{p}]$. Compare $\mathop{\mathrm{var}}\nolimits[\widehat{p}]$ with the CRLB.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $X _ {1}, \dots, X _ {n}$ ($n \ge 1$) are i.i.d. $\mathrm{Bernoulli}(p)$ with interior parameter $p \in (0, 1)$ so the Fisher information $ℐ _ {p}$ is finite and strictly positive.

**Note.** Section 10.21 Exercises. Source passage: Ch_10/Ch_10.md, lines 1388-1388; manuscript p. 223.

---

### Exercise 10.9

**Depends on:** Exercise 10.3, Theorem 7.4, Theorem 7.7

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.9** Take the Pareto model, Recall the MLE $\widehat{\alpha}$ for $\alpha$ from Exercise 10.3. Show that $\widehat{\alpha} \xrightarrow[p]{ } \alpha$ by using the WLLN and continuous mapping theorem.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $X _ {1}, \dots, X _ {n}$ ($n \ge 1$) are i.i.d. with true Pareto density $f(x \mid \alpha) = \alpha x^{-1-\alpha}$ on $x \ge 1$ and true parameter ${\alpha \gt 0}$ (if invoking `Theorem 10.9` literally, take $\Theta$ to be a compact interval $[\underline{\alpha}, \overline{\alpha}] \subset (0, \infty)$ containing the true $\alpha$ in its interior).

**Note.** Section 10.21 Exercises. Source passage: Ch_10/Ch_10.md, lines 1390-1390; manuscript p. 223.

---

### Exercise 10.10

**Depends on:** Example (10.5 exponential rate transformation), Definition 10.8, Theorem 10.9, Theorem 8.8

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.10** Take the model $f(x)=\theta \exp (-\theta x), x \geq 0, \theta\gt0$.

(a) Find the Cramér-Rao lower bound for $\theta$.
(b) Recall the MLE $\widehat{\theta}$ for $\theta$ from above. Notice that this is a function of the sample mean. Use this formula and the delta method to find the asymptotic distribution for $\widehat{\theta}$.
(c) Find the asymptotic distribution for $\widehat{\theta}$ using the general formula for the asymptotic distribution of MLE. Do you find the same answer as in part (b)?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $X _ {1}, \dots, X _ {n}$ ($n \ge 1$) are i.i.d. $\mathrm{Poisson}(\theta)$ as in `Exercise 10.1` with true parameter ${\theta \gt 0}$ (if invoking `Theorem 10.9` directly, take $\Theta$ to be a compact interval $[\underline{\theta}, \overline{\theta}] \subset (0, \infty)$ containing the true $\theta$ in its interior).

**Note.** Section 10.21 Exercises. Source passage: Ch_10/Ch_10.md, lines 1392-1396; manuscript p. 223.

---

### Exercise 10.11

**Depends on:** Definition 10.6, Theorem 10.9

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.11** Take the Gamma model

$$
    f(x \mid \alpha, \beta)=\frac{\beta^{\alpha}}{\Gamma(\alpha)} x^{\alpha-1} e^{-\beta x}, \quad x\gt0 .
$$

Assume $\beta$ is known, so the only parameter to estimate is $\alpha$. Let $g(\alpha)=\log \Gamma(\alpha)$. Write your answers in terms of the derivatives $g^{\prime}(\alpha)$ and $g^{\prime \prime}(\alpha)$. (You need not get the closed form solution for these derivatives.)

(a) Calculate the information for $\alpha$.
(b) Using the general formula for the asymptotic distribution of the MLE to find the asymptotic distribution of $\sqrt{n}(\widehat{\alpha}-\alpha)$ where $\widehat{\alpha}$ is the MLE.
(c) Letting $V$ denote the asymptotic variance from part (b), propose an estimator $\widehat{V}$ for $V$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume ${\alpha \gt 0}$, ${\beta \gt 0}$, and an i.i.d. sample $X _ {1}, \dots, X _ {n}$ from $f(x \mid \alpha, \beta)$ on $x \gt 0$ (note also that $g''(\alpha) = \frac{d^{2}}{d\alpha^{2}}\log \Gamma(\alpha) \gt 0$ for all ${\alpha \gt 0}$, and if applying `Theorem 10.9` literally in part (b), restrict $\alpha$ to an arbitrary compact interval $[\underline{\alpha}, \overline{\alpha}] \subset (0, \infty)$ containing the true $\alpha$ in its interior).

**Note.** Section 10.21 Exercises. Source passage: Ch_10/Ch_10.md, lines 1398-1408; manuscript p. 223.

---

### Exercise 10.12

**Depends on:** Exercise 10.8, Theorem 10.9, Definition (10.15 asymptotic standard errors)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.12** Take the Bernoulli model.

(a) Find the asymptotic variance of the MLE. (Hint: see Exercise 10.8.)
(b) Propose an estimator of the asymptotic variance $V$.

(c) Show that this estimator is consistent for $V$ as $n \rightarrow \infty$.
(d) Propose a standard error $s(\widehat{p})$ for the MLE $\widehat{p}$. (Recall that the standard error is supposed to approximate the variance of $\widehat{p}$, not that of the variance of $\sqrt{n}(\widehat{p}-p)$. What would be a reasonable approximation of the variance of $\widehat{p}$ once you have a reasonable approximation of the variance of $\sqrt{n}(\widehat{p}-p)$ from part (b)? )

**Note (printed slip).** Part (d)'s parenthetical states that the standard error approximates the variance of p̂; a standard error approximates the standard deviation of p̂, namely √(V̂/n) rather than V̂/n.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $X _ {1}, \dots, X _ {n}$ are i.i.d. $\mathrm{Bernoulli}(p)$ with true parameter $p \in (0, 1)$ in the interior of $[0, 1]$, so `Theorem 10.9` applies with finite, non-degenerate asymptotic variance $V \gt 0$.

**Note.** Section 10.21 Exercises. Source passage: Ch_10/Ch_10.md, lines 1410-1416; manuscript p. 223-224.

---

### Exercise 10.13

**Depends on:** Definition 10.5, Definition (10.7 likelihood score)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.13** Supose $X$ has density $f(x)$ and $Y=\mu+\sigma X$. You have a random sample $\left\lbrace Y _ {1}, \ldots, Y _ {n}\right\rbrace$ from the distribution of $Y$.

(a) Find an expression for the density $f _ {Y}(y)$ of $Y$.
(b) Suppose $f(x)=C \exp (-a(x))$ for some known differentiable function $a(x)$ and some $C$. Find $C$. (Since $a(x)$ is not specified you cannot find an explicit answer but can express $C$ in terms of an integral.)
(c) Given the density from part (b) find the log-likelihood function for the sample $\left\lbrace Y _ {1}, \ldots, Y _ {n}\right\rbrace$ as a function of the parameters $(\mu, \sigma)$.
(d) Find the pair of F.O.C. for the MLE $\left(\widehat{\mu}, \widehat{\sigma}^{2}\right)$. (You do not need to solve for the estimators.)

**Note (addendum).** Mathematical completion (problem hypotheses): Assume scale positivity ${\sigma \gt 0}$ (so $Y = \mu + \sigma X$ is non-degenerate, $\mu$ and $\sigma$ are identified, and $\log \sigma$ is defined) with $(\mu, \sigma) \in ℝ \times (0, \infty)$, and in part (b) assume $a : ℝ \to ℝ$ satisfies $0 \lt \int _ {-\infty}^{\infty} \exp(-a(x))\thinspace dx \lt \infty$ so $C \gt 0$ normalizes $f$ on $ℝ$. Note also the parameterization shift between part (c), written in $(\mu, \sigma)$, and part (d), written for $(\widehat{\mu}, \widehat{\sigma}^{2})$: at any interior solution $\widehat{\sigma} \gt 0$, differentiating $\ell _ {n}$ with respect to $\sigma^{2}$ vs $\sigma$ multiplies the scale first-order condition by $\frac{d\sigma}{d(\sigma^{2})} = (2\sigma)^{-1} \gt 0$, yielding equivalent equations with $\widehat{\sigma}^{2} = (\widehat{\sigma})^{2}$ by `Theorem 10.3`.

**Note.** Section 10.21 Exercises. Source passage: Ch_10/Ch_10.md, lines 1418-1423; manuscript p. 224.

---

### Exercise 10.14

**Depends on:** Definition 10.4, Theorem 10.9

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.14** Take the gamma density function. Assume $\alpha$ is known.

(a) Find the MLE $\widehat{\beta}$ for $\beta$ based on a random sample $\left\lbrace X _ {1}, \ldots, X _ {n}\right\rbrace$.
(b) Find the asymptotic distribution for $\sqrt{n}(\widehat{\beta}-\beta)$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume known ${\alpha \gt 0}$, unknown rate ${\beta \gt 0}$, and an i.i.d. sample $X _ {1}, \dots, X _ {n}$ ($n \ge 1$) from the gamma density $f(x \mid \alpha, \beta) = \frac{\beta^{\alpha}}{\Gamma(\alpha)}x^{\alpha-1}e^{-\beta x}$ on $x \gt 0$ (if invoking `Theorem 10.9` directly in part (b), take the parameter space to be a compact interval $[\underline{\beta}, \overline{\beta}] \subset (0, \infty)$ containing the true $\beta$ in its interior).

**Note.** The gamma density is given in Section 3.17 and written out in Exercise 10.11 with β as the rate. Section 10.21 Exercises. Source passage: Ch_10/Ch_10.md, lines 1425-1428; manuscript p. 224.

---

### Exercise 10.15

**Depends on:** Definition 10.4, Definition 10.5

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.15** Take the beta density function. Assume $\beta$ is known and equals $\beta=1$.

(a) Find $f(x \mid \alpha)=f(x \mid \alpha, 1)$.
(b) Find the log-likelihood function $L _ {n}(\alpha)$ for $\alpha$ from a random sample $\left\lbrace X _ {1}, \ldots, X _ {n}\right\rbrace$.
(c) Find the MLE $\widehat{\alpha}$.

**Note (printed slip).** Part (b) uses Lₙ for the log-likelihood, denoted ℓₙ in Definition 10.5.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume parameter domain ${\alpha \gt 0}$ and that $X _ {1}, \dots, X _ {n}$ ($n \ge 1$) are i.i.d. from the $\mathrm{Beta}(\alpha, 1)$ distribution on the open unit interval $x \in (0, 1)$, so $0 \lt X _ {i} \lt 1$ for all $i = 1, \dots, n$ holds with probability ${1}$.

**Note.** Section 3.20 gives the beta density and its parameterization. Section 10.21 Exercises. Source passage: Ch_10/Ch_10.md, lines 1430-1434; manuscript p. 224.

---

### Exercise 10.16

**Depends on:** Definition 10.4, Definition 10.5, Definition 10.6, Theorem 10.9

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.16** Let $g(x)$ be a density function of a random variable with mean $\mu$ and variance $\sigma^{2}$. Let $X$ be a random variable with density function

$$
    f(x \mid \theta)=g(x)(1+\theta(x-\mu)) .
$$

Assume $g(x), \mu$ and $\sigma^{2}$ are known. The unknown parameter is $\theta$. Assume that $X$ has bounded support so that $f(x \mid \theta) \geq 0$ for all $x$. (Basically, don't worry if $f(x \mid \theta) \geq 0$.)

(a) Verify that $\int _ {-\infty}^{\infty} f(x \mid \theta) d x=1$.
(b) Calculate $𝔼[X]$.
(c) Find the information $ℐ _ {\theta}$ for $\theta$. Write your expression as an expectation of some function of $X$.
(d) Find a simplified expression for $ℐ _ {\theta}$ when $\theta=0$.
(e) Given a random sample $\left\lbrace X _ {1}, \ldots, X _ {n}\right\rbrace$ write the log-likelihood function for $\theta$.
(f) Find the first-order-condition for the MLE $\widehat{\theta}$ for $\theta$. You will not be able to solve for $\widehat{\theta}$.
(g) Using the known asymptotic distribution for maximum likelihood estimators, find the asymptotic distribution for $\sqrt{n}(\widehat{\theta}-\theta)$ as $n \rightarrow \infty$.
(h) How does the asymptotic distribution simplify when $\theta=0$ ?

**Note (addendum).** Mathematical completion (problem hypotheses): To make the parenthetical nonnegativity and asymptotic normality hypotheses rigorous, assume $\sigma^{2} \gt 0$ (if $\sigma^{2} = 0$, $X = \mu$ a.s. leaves $\theta$ unidentified with $ℐ _ {\theta} = 0$), assume $g(x)$ is supported on a bounded interval $[\mu - M, \mu + M]$ ($0 \lt M \lt \infty$), and restrict $\theta$ to a compact parameter space $\Theta = [-\bar{\theta}, \bar{\theta}]$ with $0 \lt \bar{\theta} \lt 1/M$ and true parameter $\theta \in (-\bar{\theta}, \bar{\theta})$ (containing ${0}$ for parts (d) and (h)). Then $1 + \theta(x - \mu) \ge 1 - \bar{\theta}M \gt 0$ uniformly on the support of $g$ for all $\theta \in \Theta$, ensuring $f(x \mid \theta) \ge 0$ everywhere, parameter-independent support $\lbrace x : g(x) \gt 0\rbrace$, uniform boundedness of $\log(1 + \theta(x - \mu))$ and its $\theta$-derivatives, and $ℐ _ {\theta} \gt 0$ so `Theorem 10.9` applies in parts (g)–(h).

**Note.** Section 10.21 Exercises. Source passage: Ch_10/Ch_10.md, lines 1436-1451; manuscript p. 224.
