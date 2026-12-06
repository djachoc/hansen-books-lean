[Probability and Statistics: records](../README.md) / [`ch18`](README.md)

### Result (18.4 covering bound from bracketing numbers)

**Depends on:** Definition 18.3, Definition (18.4 bracket and bracket cover), Definition 18.4

**Regime.** deterministic function-class comparison under any probability measure Q and r >= 1; no moment condition beyond finite bracket size

**Delivers.** upper bound on the Lr(Q) covering number N_r(epsilon, Q) by the bracketing number N\_[](2*epsilon, Lr(Q))

**Statement.**
This implies that the covering and bracketing numbers satisfy the relationship $N _ {r}(\epsilon, Q) \leq N _ {[]}\left(2 \epsilon, L _ {r}(Q)\right)$.

**Proof.**
If $g(x, \theta)$ is in a ${2 \epsilon}\text{-}L _ {r}(Q)$-bracket $[\ell, u]$ then it is in a ball of radius $\epsilon$ about $(\ell+u) / 2$.

**Note (addendum).** The argument centers the $\text{radius-}\epsilon$ ball at $(\ell + u)/2$, which need not belong to $\lbrace g(\cdot, \theta) : \theta \in \Theta\rbrace$, whereas Definition 18.3 restricts ball centers to points $\theta _ {j} \in \Theta$ with strict inequality $d _ {Q, r}(\theta, \theta _ {j}) \lt \epsilon$. For example, on $\Theta = \lbrace0, 2\epsilon\rbrace$ with $g(x, \theta) = \theta$, $[0, 2\epsilon]$ is a single ${2\epsilon}$-bracket ($N _ {[]}(2\epsilon, L _ {r}(Q)) = 1$) while internal open balls of radius $\epsilon$ require two centers ($N _ {r}(\epsilon, Q) = 2$); the stated bound holds when covering balls may be centered at arbitrary functions in $L _ {r}(Q)$ and are closed.

**Note (addendum).** Mathematical completion: For the midpoint step, if $\ell(x) \le g(x, \theta) \le u(x)$ for all $x \in 𝒳$ with $\Vert u - \ell\Vert _ {Q, r} \le 2\epsilon$, subtracting $(\ell(x) + u(x))/2$ yields $-(u(x) - \ell(x))/2 \le g(x, \theta) - (\ell(x) + u(x))/2 \le (u(x) - \ell(x))/2$, so $\vert g(x, \theta) - (\ell(x) + u(x))/2\vert \le (u(x) - \ell(x))/2$ pointwise and $\Vert g(\cdot, \theta) - (\ell + u)/2\Vert _ {Q, r} \le \frac{1}{2}\Vert u - \ell\Vert _ {Q, r} \le \epsilon$ by monotonicity and homogeneity of $\Vert\cdot\Vert _ {Q, r}$ (covering by external closed balls in $L _ {r}(Q){}$). Under Definition 18.3's strict internal open balls centered in $\Theta$ (compare Kosorok (2008, Lemma 9.18) for closed internal balls), an unconditional covering bound still follows at radius $\delta \lt \epsilon$: in each nonempty $\delta\text{-}L _ {r}(Q)$-bracket $[\ell _ {j}, u _ {j}]$ meeting $\lbrace g(\cdot, \theta) : \theta \in \Theta\rbrace$, pick one $\theta _ {j}^{\ast} \in \Theta$ with $\ell _ {j} \le g(\cdot, \theta _ {j}^{\ast}) \le u _ {j}$; then every $\theta$ in $[\ell _ {j}, u _ {j}]$ satisfies $\vert g(x, \theta) - g(x, \theta _ {j}^{\ast})\vert \le u _ {j}(x) - \ell _ {j}(x)$, whence $d _ {Q, r}(\theta, \theta _ {j}^{\ast}) \le \Vert u _ {j} - \ell _ {j}\Vert _ {Q, r} \le \delta \lt \epsilon$ and therefore $N _ {r}(\epsilon, Q) \le \inf _ {0 \lt \delta \lt \epsilon}N _ {[]}(\delta, L _ {r}(Q))$ (in particular, $N _ {r}(\epsilon, Q) \le N _ {[]}(\epsilon/2, L _ {r}(Q)){}$).

**Note.** The sentence immediately preceding the claim gives the midpoint ball-inclusion argument. Section 18.4 Packing, Covering, and Bracketing Numbers. Source passage: Ch_18/Ch_18.md, lines 147-147; proof lines 146-146; manuscript p. 361.

**Note (references).** (1) Kosorok, M.R. (2008). "Introduction to Empirical Processes and Semiparametric Inference." Springer Series in Statistics. Springer, New York. · [DOI 10.1007/978-0-387-74978-5](https://doi.org/10.1007/978-0-387-74978-5) · ISBN 978-0-387-74977-8

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch18/GlivenkoCantelliAndULLN.lean#L404-L422)
