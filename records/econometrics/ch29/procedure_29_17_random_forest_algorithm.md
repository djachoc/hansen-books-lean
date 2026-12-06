[Econometrics: records](../README.md) / [`ch29`](README.md)

### Procedure (29.17 random forest algorithm)

**Depends on:** Procedure (29.15 regression tree growth algorithm), Definition (29.16 bagging estimator)

**Statement.**
The basic random forest algorithm is as follows. The recommended defaults are taken from the description in Hastie, Tibshirani, and Friedman (2008).

1. Pick a minimum leaf size $N _ {\text {min }}$ (default $=5$), a minimal split fraction $\alpha \in[0,1)$, and a sampling number $m\lt p$ (default $=p / 3$).
2. For $b=1, \ldots, B$ :
    (a) Draw a nonparametric bootstrap sample.
    (b) Grow a regression tree on the bootstrap sample using the following steps:
        i. Select $m$ variables at random from the $p$ regressors.
        ii. Among these $m$ variables, pick the one which produces the best regression split, where each split subsample has at least $N _ {\text {min }}$ observations and at least a fraction $\alpha$ of the observations in the branch.
        iii. Split the bootstrap sample accordingly.
    (c) Stop when each leaf has between $N _ {\min }$ and $2 N _ {\min }-1$ observations.
    (d) Set $\widehat{m} _ {b}(x)$ as the sample mean of $Y$ on each leaf of the bootstrap tree.
3. $\widehat{m} _ {\mathrm{rf}}(x)=B^{-1} \sum _ {B=1}^{b} \widehat{m} _ {b}(x)$.

**Note (printed slip).** Step 3 prints the summation limits reversed as $\sum _ {B=1}^{b}$; read $\sum _ {b=1}^{B}$.

**Note (addendum).** Mathematical completion: Three parameter constraints are needed for well-posedness of Steps 1–3 (after correcting $\sum _ {B=1}^{b}$ to $\sum _ {b=1}^{B}$ in Step 3): (1) the feature-subsampling count must be an integer $m \in \lbrace1, \dots, p\rbrace$ (e.g., $m = \max(1, \lfloor p/3 \rfloor){}$); (2) the minimal split fraction must satisfy $\alpha \in [0, 1/2]$ rather than $\alpha \in [0, 1)$, because any binary partition $n _ {L} + n _ {R} = n _ {\mathrm{branch}}$ satisfies $\min(n _ {L}, n _ {R}) \le \frac{1}{2}n _ {\mathrm{branch}}$, so *no* split can place strictly more than half of the branch into both children; and (3) Step 2(c)'s terminal leaf range $[N _ {\min}, 2N _ {\min} - 1]$ holds guaranteedly only when $\alpha = 0$ and candidate regressors have untied values—when $\alpha \in (0, 1/2]$ or all $m$ drawn regressors are constant/tied on a branch of size $\ge 2N _ {\min}$, no valid split satisfying Step 2(b)(ii) may exist, so termination must be read as "stop splitting a branch when no candidate split among the $m$ drawn regressors satisfies $n _ {L}, n _ {R} \ge \max(N _ {\min}, \lceil \alpha n _ {\mathrm{branch}} \rceil)$". By Breiman (2001, Theorem 1.2), $\mathop{\mathrm{var}}\nolimits[\widehat{m} _ {\mathrm{rf}}(x)] = \rho(m)\sigma^{2}(m) + \frac{1 - \rho(m)}{B}\sigma^{2}(m)$, where restricting each split to $m \lt p$ random coordinates reduces inter-tree correlation $\rho(m)$ relative to bagged trees ($m = p$) by preventing a few dominant covariates from dictating top-level splits across all $B$ trees.

**Note.** Section 29.17 Random Forests. Source passage: Ch_29/Ch_29.md, lines 657-668; manuscript p. 942-943.

**Note (references).** (1) Breiman, Leo (2001): “Random forests,” *Machine Learning*, 45, 5-32. · [DOI 10.1023/a:1010933404324](https://doi.org/10.1023/a:1010933404324) (2) Hastie, Trevor, Robert Tibshirani, and Jerome Friedman (2008): *The Elements of Statistical Learning: Data Mining, Inference, and Prediction,* Springer. · [DOI 10.1007/978-0-387-84858-7](https://doi.org/10.1007/978-0-387-84858-7)
