[Econometrics: records](../README.md) / [`ch12`](README.md)

### Assumption 12.3

**Depends on:** Definition (12.34 potential outcomes and complier types for binary IV)

**Statement.**
**Assumption 12.3** $U$ and $Z$ are independent and $ℙ[X(1)-X(0)\lt0]=0$.

**Note (addendum).** Mathematical completion: Two measure-theoretic points clarify `Assumption 12.3` (Imbens and Angrist (1994, Conditions 1–2)): (1) Assuming $U \perp Z$ with Borel-measurable maps $h(x, \cdot)$ and $g(z, \cdot)$ implies joint independence $(Y(0), Y(1), X(0), X(1)) \perp Z$ (`hansen_2022_probabilitystatistics :: Theorem 4.7`); in fact, `Result (12.34 Wald identification of LATE)` requires only the weaker mean-independence conditions $𝔼[Y(0) \mid Z] = 𝔼[Y(0)]$, $𝔼[X(0)(Y(1) - Y(0)) \mid Z] = 𝔼[X(0)(Y(1) - Y(0))]$, $𝔼[(X(1) - X(0))(Y(1) - Y(0)) \mid Z] = 𝔼[(X(1) - X(0))(Y(1) - Y(0))]$, and $𝔼[X(z) \mid Z] = 𝔼[X(z)]$ for $z \in \lbrace0, 1\rbrace$, though full independence $(Y(0), Y(1), X(0), X(1)) \perp Z$ also identifies the separate marginal outcome distributions of $Y(1)$ and $Y(0)$ for Compliers (Imbens and Rubin (1997, Theorem 1))! (2) For binary $X(z) \in \lbrace0, 1\rbrace$, $X(1) - X(0) \in \lbrace-1, 0, 1\rbrace$, so $ℙ[X(1) - X(0) \lt 0] = 0 \iff ℙ[X(1) = 0, X(0) = 1] = 0 \iff X(1) \ge X(0)$ $ℙ$-a.s.; by Vytlacil (2002, Theorem 1), `Assumption 12.3` together with potential-outcome exclusion is observationally and structurally equivalent to a nonparametric latent-index selection model $X(z) = \mathbb{1}\lbrace\mu(z) \ge V\rbrace$ with $V \perp Z$. Note finally that `Result (12.34 Wald identification of LATE)` additionally requires two conditions omitted from `Assumption 12.3`: non-degenerate instrument support $ℙ(Z = 1) \in (0, 1)$ and non-zero first stage $ℙ(X(1) - X(0) = 1) \gt 0$.

**Note.** States instrument independence ($U$ independent of $Z$) and monotonicity ($ℙ[X(1) - X(0) \lt 0] = 0$, ruling out Defiers). Section 12.34 Local Average Treatment Effects. Source passage: Ch_12/Ch_12.md, lines 2474-2474; manuscript p. 384.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Imbens, Guido W. and Donald B. Rubin (1997): “Estimating outcome distributions for compliers in instrumental variables models,” *Review of Economic Studies*, 64, 555-574. · [DOI 10.2307/2971731](https://doi.org/10.2307/2971731) (3) Imbens, Guido W., and Joshua D. Angrist (1994): “Identification and estimation of local average treatment effects,” *Econometrica*, 62, 467-476. · [DOI 10.2307/2951620](https://doi.org/10.2307/2951620) (4) Vytlacil, Edward (2002): “Independence, monotonicity, and latent index models: an equivalence result,” *Econometrica*, 70, 331-341. · [DOI 10.1111/1468-0262.00277](https://doi.org/10.1111/1468-0262.00277)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/LATEAndWeakInstruments.lean#L22-L30)
