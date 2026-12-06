<!-- Source: Hansen, Bruce E. (2022). Probability and Statistics for Economists. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23594-3 — exercises_ch18.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 3 entries (3 Exercise); 3 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xvi + 383 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Exercise 18.1

**Depends on:** Definition (18.4 Lr and Lr(Q) parameter distances), Definition 18.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 18.1** Let $g(x, \theta)=\mathbb{1}\{x \leq \theta\}$ for $\theta \in[0,1]$ and assume $X \sim F=U[0,1]$. Let $N_{1}(\epsilon, F)$ be $L_{1}$ packing numbers.

(a) Show that $N_{1}(\epsilon, F)$ equal the packing numbers constructed with respect to the Euclidean metric $d\left(\theta_{1}, \theta_{2}\right)=\left|\theta_{2}-\theta_{2}\right|$.

(b) Verify that $N_{1}(\epsilon, F) \leq\lceil 1 / \epsilon\rceil$.

**Note (printed slip).** Part (a) prints the Euclidean metric as $d(\theta_{1}, \theta_{2}) = |\theta_{2} - \theta_{2}|$; read $d(\theta_{1}, \theta_{2}) = |\theta_{1} - \theta_{2}|$.

**Note (printed slip).** The exercise writes $N_{1}(\epsilon, F)$ for the $L_{1}$ packing numbers, whereas Definition 18.3 uses $D_{r}(\epsilon, Q)$ for packing numbers and $N_{r}(\epsilon, Q)$ for covering numbers.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\epsilon > 0$ so $1/\epsilon$ is well-defined. Note also that the bound $\le \lceil 1/\epsilon \rceil$ in part (b) relies on Definition 18.3's strict packing separation $d(\theta_{i}, \theta_{j}) > \epsilon$ (under a non-strict separation convention $d(\theta_{i}, \theta_{j}) \ge \epsilon$, at $\epsilon = 1/m$ for integer $m \ge 1$ the $m + 1$ grid points $\{0, 1/m, \dots, 1\}$ in $[0, 1]$ would exceed $\lceil 1/\epsilon \rceil = m$).

**Note.** Section 18.10 Exercises. Source passage: Ch_18/Ch_18.md, lines 495-499; manuscript p. 371.

---

### Exercise 18.2

**Depends on:** Definition (18.2 sample average function), Definition (18.2 normalized sample average process), Definition 18.7

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 18.2** Find conditions under which sample averages of the following functions are stochastically equicontinuous.

(a) $g(X, \theta)=X \theta$ for $\theta \in[0,1]$.

(b) $g(X, \theta)=X \theta^{2}$ for $\theta \in[0,1]$.

(c) $g(X, \theta)=X / \theta$ for $\theta \in[a, 1]$ and $a>0$. Can $a=0$ ?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $X_{1}, \dots, X_{n}$ are i.i.d. random variables (in $\mathbb{R}$, or $\mathbb{R}^{d}$ under Euclidean norm) and stochastic equicontinuity is evaluated with respect to Definition 18.7's default Euclidean metric $d(\theta_{1}, \theta_{2}) = |\theta_{1} - \theta_{2}|$. Clarify also that 'sample averages' refers to the normalized sample average process $\nu_{n}(\theta) = n^{-1/2}\sum_{i=1}^{n}(g(X_{i}, \theta) - \mathbb{E}[g(X_{i}, \theta)])$ in (18.2) analyzed throughout Section 18.6 and Section 18.7 (rather than the unnormalized average $\bar{g}_{n}(\theta)$ in (18.1), which requires weaker moment conditions), and in part (c) restrict to $0 < a \le 1$ so $[a, 1]$ is nonempty, interpreting 'Can $a = 0$?' as asking whether stochastic equicontinuity holds over the half-open interval $\theta \in (0, 1]$ since $X/\theta$ is undefined at $\theta = 0$.

**Note.** Section 18.10 Exercises. Source passage: Ch_18/Ch_18.md, lines 501-507; manuscript p. 371.

---

### Exercise 18.3

**Depends on:** Definition (18.6 stochastic process), Definition 18.6, Definition 18.7

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 18.3** Define $\nu_{n}(\theta)=\frac{1}{\sqrt{n}} \sum_{i=1}^{n} X_{i} \mathbb{1}\left\{X_{i} \leq \theta\right\}$ for $\theta \in[0,1]$ where $\mathbb{E}[X]=0$ and $\mathbb{E}\left[X^{2}\right]=1$.

(a) Show that $\nu_{n}(\theta)$ is stochastically equicontinuous.

(b) Find the stochastic process $\nu(\theta)$ which has asymptotic finite dimensional distributions of $\nu_{n}(\theta)$.

(c) Show that $\nu_{n} \xrightarrow[d]{ } \nu$.

**Note (addendum).** As posed, $\nu_{n}(\theta) = \frac{1}{\sqrt{n}} \sum_{i=1}^{n} X_{i} \mathbb{1}\{X_{i} \leq \theta\}$ omits subtracting the mean $\mathbb{E}[X_{i} \mathbb{1}\{X_{i} \leq \theta\}]$ (compare (18.2)), which is nonzero even though $\mathbb{E}[X] = 0$: for any i.i.d. sequence with $\mathbb{E}[X] = 0$ and $\mathbb{E}[X^{2}] = 1$, $\mathbb{E}[X \mathbb{1}\{X \leq 0\}] < 0$, so at $\theta = 0 \in [0, 1]$ the uncentered sum $\nu_{n}(0)$ diverges to $-\infty$ in probability and parts (b)-(c) fail (and part (a) also fails whenever $\mathbb{P}(0 < X \leq 1) > 0$). Read $\nu_{n}(\theta) = \frac{1}{\sqrt{n}} \sum_{i=1}^{n} (X_{i} \mathbb{1}\{X_{i} \leq \theta\} - \mathbb{E}[X_{i} \mathbb{1}\{X_{i} \leq \theta\}])$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $X_{1}, \dots, X_{n}$ are i.i.d. scalar random variables distributed as $X$ with $\mathbb{E}[X] = 0$ and $\mathbb{E}[X^{2}] = 1$, and read $\nu_{n}(\theta)$ in its centered form (18.2) as noted above. Moreover, for arbitrary discrete laws satisfying $\mathbb{E}[X] = 0$ and $\mathbb{E}[X^{2}] = 1$—for instance $\mathbb{P}(X_{i} = \pm 1) = 1/2$, where even after centering $|\nu_{n}(1) - \nu_{n}(1 - \delta)| = |n^{-1/2}\sum_{i=1}^{n}(\mathbb{1}\{X_{i} = 1\} - 1/2)| \xrightarrow{d} |\mathrm{N}(0, 1/4)|$ for every $\delta \in (0, 1)$—stochastic equicontinuity in part (a) holds unconditionally with respect to the intrinsic $L_{2}$ semimetric $d_{2}(\theta_{1}, \theta_{2}) = (\mathbb{E}[X^{2}\mathbb{1}\{\theta_{1} \wedge \theta_{2} < X \le \theta_{1} \vee \theta_{2}\}])^{1/2}$, whereas stochastic equicontinuity under Definition 18.7's default Euclidean metric $|\theta_{1} - \theta_{2}|$ additionally requires $X$ to have no atoms in $(0, 1]$.

**Note.** Section 18.10 Exercises. Source passage: Ch_18/Ch_18.md, lines 509-515; manuscript p. 371.
