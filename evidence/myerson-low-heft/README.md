# A lower bound for Myerson’s interval-cover heft

Gerry Myerson asked whether a finite interval can have a restricted congruence cover with heft below $49/50$. The answer is **no**. For every positive integer $N$, the following bound holds under the four conditions below. [Myerson’s fourth question](https://mathoverflow.net/a/499017)

$$
h=\sum_i \frac1{m_i}\ \ge\ \frac{1784286816}{1818425449}\ >\ \frac{49}{50}.
$$

1. The interval consists of the integers $1,\ldots,N$.
2. The finite family of residue classes has pairwise distinct positive moduli $m_i$.
3. Every integer in the interval belongs to exactly one class.
4. Each class contains at least two integers in the interval.

### Checking the result

Download [MyersonLowHeft.lean](MyersonLowHeft.lean). With Elan and the Lean 4.33.1 toolchain installed, run the following command in the directory containing the file.

```sh
lean +leanprover/lean4:v4.33.1 MyersonLowHeft.lean
```

The file imports only `Std`. The definitions `interval`, `hit`, `valid` and `heft` appear at the top. The last two theorems, `lower_bound` and `no_low_heft_cover`, use these definitions directly. The file prints the axioms of each theorem so the result can be audited. Both lists contain only `propext`, `Classical.choice` and `Quot.sound`.

### Why the calculation covers every length

Give each integer $x$ in the interval a nonnegative weight $w_x$. If every class of modulus $m$ with at least two hits has weight at most $B/m$, then summing over an exact cover gives $\sum_x w_x\le B h$. It therefore suffices to find weights with a large total and a uniform bound on the weight of one class.

The file constructs the weights from a piecewise linear function with knots at $0,1/20,\ldots,1$. Divide the unit interval into $N$ equal cells and sample twenty equally spaced midpoints in each. Every knot lies on the boundary of a fine cell, so midpoint summation is exact on each linear segment. In the integer normalization used by Lean, the total weight is $392496N^2$.

When $4m\le N$, split a class modulo $m$ into its two classes modulo $2m$. Each still hits the interval at least twice, and their reciprocal costs sum to $1/m$. Repeating this step reduces the class estimate to $4m>N$, where each class hits at most four points. For each midpoint phase, Lean bounds their combined contribution by subdividing the possible starting positions and spacings into rectangles. On rectangles near the maximum, completing the square gives the required rational bound. The finite checks and the fact that their rectangles cover the admissible parameters are both verified in Lean.

This gives $B=40N^2(1818425449/181840)$. Dividing the total weight by $B$ cancels $N^2$ and yields the stated bound for every positive $N$.

Codex developed the proof and formalization. Gemini assisted with the corollary answering the existence question. References to earlier proofs of this bound or the $49/50$ threshold are welcome.
