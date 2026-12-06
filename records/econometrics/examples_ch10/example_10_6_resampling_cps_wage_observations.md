[Econometrics: records](../README.md) / [`examples_ch10`](README.md)

### Example (10.6 resampling CPS wage observations)

**Depends on:** Example (Section 10.2 CPS wage regression), Procedure (10.6 nonparametric bootstrap)

**Statement.**
To understand this it is useful to start with the concept of sampling with replacement from the dataset. To continue the empirical example used earlier in the chapter we focus on the dataset displayed in Table 3.1, which has $n=20$ observations. Sampling from this distribution means randomly selecting one row from this table. Mathematically this is the same as randomly selecting an integer from the set ${\lbrace1,2, \ldots, 20\rbrace}$. To illustrate, MATLAB has a random integer generator (the function `randi`). Using the random number seed of 13 (an arbitrary choice) we obtain the random draw 16. This means that we draw observation number 16 from Table 3.1. Examining the table we can see that this is an individual with wage &#8203;\$18.75 and education of 16 years. We repeat by drawing another random integer on the set \{1,2,...,20\} and this time obtain 5. This means we take observation 5 from Table 3.1, which is an individual with wage ${\char"24} 33.17$ and education of 16 years. We continue until we have $n=20$ such draws. This random set of observations are \{16, 5, 17, 20, 20, 10, 13, 16, 13, 15, 1, 6, 2, 18, 8, 14, 6, 7, 1, 8\}. We call this the **bootstrap sample**.

Notice that the observations 1, 6, 8, 13, 16, 20 each appear twice in the bootstrap sample, and the observations 3, 4, 9, 11, 12, 19 do not appear at all. That is okay. In fact, it is necessary for the bootstrap to work. This is because we are **drawing with replacement**. (If we instead made draws without replacement then the constructed dataset would have exactly the same observations as in Table 3.1, only in different order.)

Once again, the bootstrap sample is the constructed dataset with the 20 observations drawn randomly from the original sample. Notationally, we write the $i^{t h}$ bootstrap observation as $\left(Y _ {i}^{\ast}, X _ {i}^{\ast}\right)$ and the bootstrap sample as $\left\lbrace\left(Y _ {1}^{\ast}, X _ {1}^{\ast}\right), \ldots,\left(Y _ {n}^{\ast}, X _ {n}^{\ast}\right)\right\rbrace$. In our present example with $Y$ denoting the log wage the bootstrap sample is

$$
    \left\lbrace\left(Y _ {1}^{\ast}, X _ {1}^{\ast}\right), \ldots,\left(Y _ {n}^{\ast}, X _ {n}^{\ast}\right)\right\rbrace=\lbrace(2.93,16),(3.50,16) \ldots,(3.76,18)\rbrace .
$$

The bootstrap estimate $\widehat{\beta}^{\ast}$ is obtained by applying the least squares estimation formula to the bootstrap sample. Thus we regress $Y^{\ast}$ on $X^{\ast}$. The other bootstrap estimates, in our example $\hat{\sigma}^{2 \ast}$ and $\widehat{\mu}^{\ast}$, are obtained by applying their estimation formulae to the bootstrap sample as well. Writing $\widehat{\theta}^{\ast}= \left(\widehat{\beta} _ {1}^{\ast}, \widehat{\beta} _ {2}^{\ast}, \widehat{\sigma}^{\ast 2}, \widehat{\mu}^{\ast}\right)^{\prime}$ we have the bootstrap estimate of the parameter vector $\theta=\left(\beta _ {1}, \beta _ {2}, \sigma^{2}, \mu\right)^{\prime}$. In our example (the bootstrap sample described above) $\widehat{\theta}^{\ast}=(0.195,0.113,0.107,26.7)^{\prime}$. This is one draw from the bootstrap distribution of the estimates.

To continue our illustration we draw 20 more random integers \{19, 5, 7, 19, 1, 2, 13, 18, 1, 15, 17, 2, 14, 11, 10, 20, 1, 5, 15, 7\} and construct a second bootstrap sample. On this sample we again estimate the parameters and obtain $\widehat{\theta}^{\ast}(2)=(0.175,0.52,0.124,29.3)^{\prime}$. This is a second random draw from the distribution of $\widehat{\theta}^{\ast}$. We repeat this $B$ times, storing the parameter estimates $\widehat{\theta}^{\ast}(b)$. We have thus created a new dataset of bootstrap draws $\left\lbrace\widehat{\theta}^{\ast}(b): b=1, \ldots, B\right\rbrace$. By construction the draws are independent across $b$ and identically distributed.

The number of bootstrap draws, $B$, is often called the "number of bootstrap replications". Typical choices for $B$ are 1000, 5000, and 10,000. We discuss selecting $B$ later, but roughly speaking, larger $B$ results in a more precise estimate at an increased computation cost. For our application we set $B=10{,}000$.

To illustrate, Figure 13.1 displays the densities of the distributions of the bootstrap estimates $\widehat{\beta} _ {1}^{\ast}$ and $\widehat{\mu}^{\ast}$ across 10,000 draws. The dashed lines show the point estimate. You can notice that the density for $\widehat{\beta} _ {1}^{\ast}$ is slightly skewed to the left.

*[Figure 10.1: image not reproduced; see manuscript p. 265.]*

Figure 10.1: Bootstrap Distributions of $\widehat{\beta} _ {1}^{\ast}$ and $\widehat{\mu}^{\ast}$

**Note (printed slip).** The sentence introducing the densities of the bootstrap estimates prints “Figure 13.1”. Read Figure 10.1, the figure that follows it.

**Note (addendum).** Mathematical completion: In the first simulated resample of size $n = 20$, exactly ${14}$ distinct original indices (${14}/20 = 0.70$) appear (`3, 4, 9, 11, 12, 19` omitted), closely matching the exact theoretical expected distinct proportion $1 - (19/20)^{20} \approx 0.6415$ from `Result (10.6 observation inclusion probability)`. Notice why sampling *without* replacement of size $n$ from $\lbrace1, \dots, n\rbrace$ fails completely for any permutation-symmetric estimator $\widehat{\theta} _ n$: every permutation $(Y _ {\pi(1)}, \dots, Y _ {\pi(n)})$ yields $\widehat{\theta}^\ast \equiv \widehat{\theta}$ identically, collapsing the conditional variance to ${0}$.

**Note.** Section 10.6 The Bootstrap Algorithm. Source passage: Ch_10/Ch_10.md, lines 286-288, 300-306, 310-318; manuscript p. 263-265.
