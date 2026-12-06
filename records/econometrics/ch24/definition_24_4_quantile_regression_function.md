[Econometrics: records](../README.md) / [`ch24`](README.md)

### Definition (24.4 quantile regression function)

**Depends on:** Definition 24.2, Definition (24.4 quantile and quantile operator)

**Statement.**
Given this notation we define the conditional quantile operators $ℚ _ {\tau}[Y \mid X=x]$ and $ℚ _ {\tau}[Y \mid X]$. The function $q _ {\tau}(x)$ is also called the **quantile regression function**.

The conditional quantile function $q _ {\tau}(x)$ can take any shape with respect to $x$. It is monotonically increasing in $\tau$, thus if $\tau _ {1}\lt\tau _ {2}$ then $q _ {\tau _ {1}}(x) \leq q _ {\tau _ {2}}(x)$ for all $x$.

**Note (addendum).** Mathematical completion: To prove monotonicity of $\tau \mapsto q _ {\tau}(x)$ on $(0, 1)$: for $0 \lt \tau _ {1} \lt \tau _ {2} \lt 1$, $\lbrace y \in ℝ : F(y \mid x) \ge \tau _ {2}\rbrace \subset \lbrace y \in ℝ : F(y \mid x) \ge \tau _ {1}\rbrace$, so taking infima yields $q _ {\tau _ {1}}(x) \le q _ {\tau _ {2}}(x)$ for every $x$ (equivalently, under `Definition 24.2`, if $F(q _ {\tau _ {j}}(x) \mid x) = \tau _ {j}$ and $q _ {\tau _ {1}}(x) \gt q _ {\tau _ {2}}(x)$, nondecreasingness of $F(\cdot \mid x)$ gives the contradiction $\tau _ {1} = F(q _ {\tau _ {1}}(x) \mid x) \ge F(q _ {\tau _ {2}}(x) \mid x) = \tau _ {2}$). Note that \"monotonically increasing\" here means *nondecreasing*: strict inequality $q _ {\tau _ {1}}(x) \lt q _ {\tau _ {2}}(x)$ holds whenever $y \mapsto F(y \mid x)$ is continuous (since $q _ {\tau _ {1}}(x) = q _ {\tau _ {2}}(x)$ would force $\tau _ {1} = \tau _ {2}$), whereas an atom of mass $\ge \tau _ {2} - \tau _ {1}$ produces $q _ {\tau _ {1}}(x) = q _ {\tau _ {2}}(x)$.

**Note.** Section 24.4 Quantile Regression. Source passage: Ch_24/Ch_24.md, lines 163-165; manuscript p. 793.
