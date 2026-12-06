[Econometrics: records](../README.md) / [`ch28`](README.md)

### Definition (28.7 hold-out evaluation criterion)

**Depends on:** none

**Statement.**
Dividing the sample into two parts, one for estimation and the second for evaluation, creates a simple device for model evaluation and selection. This procedure is often labelled **hold-out evaluation**. In the recent machine learning literature the data division is typically described as a **training sample** and a **test sample**.

The sample is typically divided randomly so that the estimation (training) sample has $N$ observations and the evaluation (test) sample has $P$ observations, where $N+P=n$. There is no universal rule for the choice of $N {\char"26} P$, but $N=P=n / 2$ is a standard choice.

Take the standard case of a bipartite division where $1 \leq i \leq N$ is the estimation sample and $N+1 \leq$ $i \leq N+P$ is the evaluation sample. On the estimation sample we construct the parameter estimates, for example the least squares coefficients

$$
    \widetilde{\beta} _ {N}=\left(\sum _ {i=1}^{N} X _ {i} X _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{N} X _ {i} Y _ {i}\right) .
$$

Combining this coefficient with the evaluation sample we calculate the prediction errors $\widetilde{e} _ {N, i}=Y _ {i}-X _ {i}^{\prime} \widetilde{\beta} _ {N}$ for $i \geq N+1$.

In Section 4.12 we defined the mean squared forecast error (MSFE) based on a estimation sample of size $N$ as the expectation of the squared out-of-sample prediction error $\mathop{\mathrm{MSFE}}\nolimits _ {N}=𝔼\left[\widetilde{e} _ {N, i}^{2}\right]$. The hold-out estimator of the MSFE is the average of the squared prediction errors

$$
    \widetilde{\sigma} _ {N, P}^{2}=\frac{1}{P} \sum _ {i=N+1}^{N+P} \widetilde{e} _ {N, i}^{2} .
$$

We can see that $\widetilde{\sigma} _ {N, P}^{2}$ is unbiased for $\mathop{\mathrm{MSFE}}\nolimits _ {N}$.

When $N=P$ we can improve estimation of the MSFE by flipping the procedure. Exchanging the roles of estimation and evaluation samples we obtain a second MSFE estimator, say $\widetilde{\omega} _ {N, P}^{2}$. The global estimator is their average $\widetilde{\sigma} _ {N, P}^{\ast 2}=\left(\widetilde{\sigma} _ {N, P}^{2}+\widetilde{\omega} _ {N, P}^{2}\right) / 2$. This estimator also has expectation MSFE ${\rule{0pt}{1ex}} _ {N}$ but has reduced variance.

The estimated MSFE $\widetilde{\sigma} _ {N, P}^{\ast 2}$ can be used for model selection. The quantity $\widetilde{\sigma} _ {N, P}^{\ast 2}$ is calculated for a set of proposed models. The selected model is the one with the smallest value of $\widetilde{\sigma} _ {N, P}^{\ast 2}$. The method is intuitive, general, and flexible, and does not rely on technical assumptions.

**Note (addendum).** Mathematical completion: Assume $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ are i.i.d. (independent of the random training/evaluation split of sizes $N \ge k$ and $P = n - N \ge 1$), $ℙ[\mathop{\mathrm{rank}}\nolimits(𝑿 _ {1:N}) = k] = 1$ so $\widetilde{\beta} _ {N}$ is a.s. unique, and $\mathrm{MSFE} _ {N} := 𝔼[(Y _ {N+1} - X _ {N+1}^{\prime}\widetilde{\beta} _ {N})^{2}] \lt \infty$ (under random design this requires $𝔼[Y _ {1}^{2}] \lt \infty$ and $𝔼[\Vert X _ {1}^{\prime}(\sum _ {j=1}^{N}X _ {j}X _ {j}^{\prime})^{-1}\sum _ {j=1}^{N}X _ {j}Y _ {j}\Vert^{2}] \lt \infty$). Because each test pair $(Y _ {i}, X _ {i})$ ($i = N + 1, \dots, N + P$) is independent of $\widetilde{\beta} _ {N}$ and identically distributed, $(Y _ {i} - X _ {i}^{\prime}\widetilde{\beta} _ {N})^{2}$ has common expectation $\mathrm{MSFE} _ {N}$, proving $𝔼[\widetilde{\sigma} _ {N,P}^{2}] = P^{-1}\sum _ {i=N+1}^{N+P}\mathrm{MSFE} _ {N} = \mathrm{MSFE} _ {N}$. When $N = P = n/2$ and $𝔼[\widetilde{e} _ {N,N+1}^{4}] \lt \infty$, exchangeability of the two halves implies $\mathop{\mathrm{var}}\nolimits[\widetilde{\sigma} _ {N,P}^{2}] = \mathop{\mathrm{var}}\nolimits[\widetilde{\omega} _ {N,P}^{2}] =: v _ {N} \lt \infty$, so Cauchy–Schwarz (`Result (Cauchy-Schwarz Inequality B.32)`) gives $\mathop{\mathrm{var}}\nolimits[\widetilde{\sigma} _ {N,P}^{\ast2}] = \frac{1}{4}(2v _ {N} + 2\mathop{\mathrm{cov}}\nolimits(\widetilde{\sigma} _ {N,P}^{2}, \widetilde{\omega} _ {N,P}^{2})) \le v _ {N}$, with strict inequality whenever $ℙ[\widetilde{\sigma} _ {N,P}^{2} \ne \widetilde{\omega} _ {N,P}^{2}] \gt 0$.

**Note.** Defines hold-out evaluation using a training sample of size $N$ and test sample of size $P$, the out-of-sample MSFE estimator $\widetilde{\sigma} _ {N,P}^2$, and the two-fold swapped estimator $\widetilde{\sigma} _ {N,P}^{\ast2}$ when $N=P$. Section 28.7 Hold-Out Criterion. Source passage: Ch_28/Ch_28.md, lines 342-344, 348-366; manuscript p. 877-878.
