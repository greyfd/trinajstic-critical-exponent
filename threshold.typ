#set document(title: "The second-order term for star minimization of the general Trinajstić index")
#set page(paper: "us-letter", margin: (x: 0.95in, top: 0.9in, bottom: 0.88in),
  header: context [#set text(size: 8.5pt, fill: rgb("415366"))
    GRAPH THEORY #h(1fr) RESEARCH NOTE   /   29 DECEMBER 2026
    #v(2pt)#line(length: 100%, stroke: 0.5pt + rgb("a9b8c6"))],
  footer: context [#set text(size: 9pt, fill: rgb("415366"))
    AI-generated draft for review  /  Lean 4.32.0 proof: #text(font: "DejaVu Sans Mono", size: 8pt)[Verify.lean] #h(1fr) #counter(page).display("1 / 1", both: true)])
#set text(font: "Libertinus Serif", size: 11.5pt, lang: "en")
#set par(justify: true, leading: 0.58em)
#set heading(numbering: "1.")
#show heading: set text(size: 14pt, fill: rgb("143d56"))
#show link: set text(fill: rgb("15567a"))
#let numbered(n, body) = math.equation(block: true, numbering: (..) => [(#n)], body)
#let ee = $upright(e)$
#let proofend = [#h(1fr)$square$]
#text(size: 21pt, weight: "bold")[The second-order term for star minimization of the general Trinajstić index]

#v(3pt)
For a tree $T$ on $n>=4$ vertices, let $N(u,v)$ count the vertices strictly closer to $u$ than to $v$. Set $Delta(u,v) = abs(N(u,v) - N(v,u))$. For $p>0$ write
$ F_T (p) = sum_(\{u,v\}) (Delta(u,v)/(n-2))^p. $
The sum runs over unordered pairs of distinct vertices. This is the general Trinajstić index of Wang, Lin and Zhang [1], divided by $(n-2)^p$. Each endpoint counts for itself, so $0 <= Delta <= n-2$. In particular, $F_T$ is nonincreasing. In the star $S_n$, only the $n-1$ edges contribute, each with weight one.

Let $alpha_n$ be the infimum of the positive exponents for which some non-star tree has $F_T (p) <= n-1$. Pacheco, Ponciano and Dantas [2, Theorem 14] prove that the star uniquely minimizes the index up to isomorphism below $alpha_n$. It ties at $alpha_n$ and loses above it. Their Proposition 15 gives $limsup alpha_n / sqrt(log_2 n) <= 1$. Proof Ledger [3] gives a matching lower bound at leading order and explicitly leaves the next term undetermined.

#block(inset: 10pt, width: 100%, fill: rgb("eef4f7"), stroke: (left: 2pt + rgb("185470")))[
  *Theorem.* As $n -> infinity$,
  $ alpha_n^2 = log_2 n + log_2 ee + o(1). $
  Equivalently, $sqrt(log_2 n) (alpha_n - sqrt(log_2 n)) -> (log_2 ee)/2$.
]

Fix a real constant $c$. Throughout the proof put
$ p = sqrt(log_2 n+c), quad q=2^(-p), quad n q^p = 2^(-c). $
We work with sufficiently large $n$. For $c<log_2 ee$, no non-star can tie or beat the star. For $c>log_2 ee$, a balanced double broom beats it. Monotonicity and the definition of the infimum then give the limit without a separate assumption about ties.

= A branch with small contribution
Root $T$ at a centroid $r$, so each component of $T-r$ has size at most $n/2$. Such a vertex exists: moving toward a component of size $s>n/2$ lowers the sum of distances by $2s-n$. Call the components branches. Write $s(v)$ for the size of the rooted subtree at $v$, including $v$.

For each branch $B$ of size $b$, consider ancestor–descendant pairs with descendant in $B$. Let $Q$ sum their weights at distances one and two, allowing $r$ as ancestor. Let $D$ sum their weights at distances at least three, requiring both vertices in $B$. We discard all other pairs. The branches count disjoint pairs, and singleton branches contribute one each. Since the branch sizes sum to $n-1$, a non-star with $F_T (p)<= n-1$ must have a branch satisfying
#numbered(1, $b>=2, quad Q + D <= b.$)
We work in this branch along any sequence of such trees with $n -> infinity$.

#pagebreak()
= Short pairs force many large subtrees
For an ancestor and a descendant, the midpoint of their path determines the two counts [2, Lemma 3]. For a middle edge with deeper endpoint $w$, they are $n-s(w)$ and $s(w)$. For a middle vertex $w$, let $u$ be its child toward the descendant. The counts are $n-s(w)$ and $s(u)$. Indeed, cutting the middle edge or deleting the middle vertex separates the two strict sides. In the latter case, all other vertices are equidistant. The ancestor's side is at least as large by the centroid condition.

Call $v in B$ *heavy* if $s(v)>n/(8p)$, and *light* otherwise. Let $h$ count the heavy vertices. We claim
#numbered(2, $Q >= (1+q)(b-h).$)
Group the short pairs by $v in B$: take its edge to its parent, then pair that parent with each child of $v$. This lists every short pair exactly once.

- A leaf contributes one through its edge. Its parent belongs to $B$ since $b>=2$. The pair with its grandparent has imbalance at least $n/2-1$, so its weight is at least $q$.
- At a light non-leaf $v$ with $t>=1$ children, each of its $1+t$ pairs has imbalance at least $n-2s(v)$. Each weight is therefore at least $(1-1/(4p))^p >= 3/4$ by Bernoulli's inequality. Since $q<=1/4$, we have $3(1+t)/4 >= 1+q+t q$. This covers $1+q$ for $v$ and the $q$ needed by each leaf child.
- At a heavy vertex, retain only the $q$ for each leaf child. All leaves are light for large $n$.

Thus no pair has been charged twice. By (1) and (2),
#numbered(3, $h >= (b q)/(1+q)>0, quad D <= h.$)
In particular $b>n/(8p)$, and $h>=n q/(8p(1+q))=n^(1-o(1))$.

= Almost all heavy vertices lie on a single path
Put $A=1-p^(-2)$. Call a vertex in $B$ *large* if $s(v)> A n/2$. Every large vertex is heavy. Let $K$ count the large vertices. We show
#numbered(4, $0 <= h-K <= 24p + (8p)/n p^(2p) h.$)
Count ordered incidences $(v,z)$ where $v$ is heavy but not large and $z$ belongs to its subtree, possibly $v$ itself. There are at least $(h-K)n/(8p)$ incidences. At most $3b$ have distance at most two: for each $z$ only itself, its parent and its grandparent qualify.

Every other incidence gives a distinct pair in $D$, with $v$ the shallower endpoint. Its imbalance is at least $n-2s(v)>=n/p^2$ by the midpoint rule. Each therefore contributes at least $p^(-2p)$. It follows that
$ (h-K)n/(8p) <= 3b+p^(2p)D <= 3n+p^(2p)h. $
Multiplication by $8p/n$ proves (4).

#pagebreak()
= The cost of the long path
By (3) and (4), $0 <= p(1-K/h) <= 24p^2/h + 8p^(2p+2)/n -> 0$, since $p log p = o(log n)$. In particular $K$ tends to infinity, $p/K -> 0$, and $(K/h)^(p+1) -> 1$. No two large vertices in $B$ can be incomparable: their disjoint subtrees would have combined size greater than $A n > n/2 >= b$. All their ancestors in $B$ are large too. They therefore form a path $v_1,...,v_K$ starting at depth one. Also $b>= A n/2$.

For $1<= i <= K-3$, pair $v_i$ with every vertex $z$ in the subtree of $v_K$. Write $j$ for the depth of $z$, so $j>=K$. Every vertex at depth $d$ in $B$ has subtree size at most $b-d+1$, because it excludes its $d-1$ ancestors in $B$. Consequently,
#numbered(5, $Delta(v_i,z) >= n-2b+i+j-1 >= K+i-1.$)
Indeed, when $i+j$ is odd the deeper endpoint of the middle edge has depth $(i+j+1)/2$. When $i+j$ is even the two subtree sizes subtracted from $n$ are at depths $(i+j)/2$ and $(i+j)/2+1$. Both cases give (5).

All these pairs are distinct and have distance at least three. We use these pairs to bound $D$ afresh, without adding the count in (4). Hence
#numbered(6, $D >= (A n)/2 sum_(t=K)^(2K-4) (t/n)^p >= R_n (n h)/(p+1) ((2h)/n)^p.$)
For the second inequality, bound $sum_(t=K)^(2K-4) t^p$ below by $integral_(K-1)^(2K-4) x^p dif x$. Evaluating the integral gives
$ R_n = A (((K-2)/h)^(p+1) - ((K-1)/(2h))^(p+1)) -> 1. $
Indeed, $p(1-(K-2)/h) -> 0$, while $(K-1)/(2h)<=1/2$.

= The lower bound on the threshold
Set $x = 2h/(n q)>0$. Combining (1), (2) and (6), and using $b >= A n/2$, gives
#numbered(7, $1+q >= (b q)/h + D/h >= A/x + (B_n x^p)/(p+1), quad B_n = R_n 2^(-c).$)
For large $n$, $B_n>0$. The weighted arithmetic-geometric mean inequality, with weights $p/(p+1)$ and $1/(p+1)$, gives
$ (1+q)^(p+1) >= ((p+1)/p A)^p B_n. $
Here the two inputs are $(p+1)A/(p x)$ and $B_n x^p$, so $x$ cancels exactly. Now $p q -> 0$, $A^p -> 1$ and $(1+1/p)^p -> ee$. Taking limits gives $1>=ee dot 2^(-c)$. Thus $c>=log_2 ee$. For fixed $c<log_2 ee$, no such sequence of non-stars exists.

#pagebreak()
#set par(leading: 0.5em)
#set text(size: 11.2pt)
= A matching construction
Take $c>log_2 ee$. As in [2, Proposition 15], use a path on $k$ vertices with $a=(n-k)/2$ leaves at each end. Choose $k$ of the same parity as $n$ with
$ abs(k-n q(1+1/p)) <= 1. $
Such a $k$ exists since $n q -> infinity$ and $q -> 0$. Write $T$ for this double broom. We count directly, refining the estimate in [2]. Label the path $v_1,...,v_k$. For a leaf attached to $v_1$, the imbalance with $v_j$ is
$ cases(n-2 & quad j=1, a+k-2 & quad j=2, k+1-j & quad 3<=j<=k.) $
For $j=2$ the strict sides have sizes $1$ and $a+k-1$. For $j>=3$ the two groups of $a$ leaves cancel. The path contributes $floor((j-1)/2)$ vertices on the leaf side and $k-floor(j/2)$ on the other. Their difference gives the last line. Reflection treats the other endpoint. Two leaves have imbalance zero by symmetry. Two path vertices have imbalance at most $k$, since again the two groups of leaves cancel.

Using $sum_(t=1)^(k-2) t^p <= integral_1^(k-1) x^p dif x <= k^(p+1)/(p+1)$, we obtain
$ F_T (p) <= n-k + (n-k) q (1+(k-2)/(n-2))^p + ((n-k) k/(p+1) + binom(k,2)) (k/(n-2))^p. $
Now $k/n=O(q)$, $p^2 q -> 0$, and $p/k ->0$. Thus the second term equals $n q (1+o(1/p))$, and the final term is $(1+o(1)) n k (k/n)^p/(p+1)$. Rounding $k$ changes $k/(n q)$ by at most $1/(n q)=o(1/p)$. Consequently
$ p(n q/k - 1) -> -1, quad n (k/n)^p = 2^(-c) (k/(n q))^p -> ee dot 2^(-c). $
It follows that
$ p/k (F_T (p)-(n-1)) <= -1 + ee dot 2^(-c) + o(1) < 0. $
For any $delta>0$, apply Section 5 and this construction with $c=log_2 ee - delta/2$ and $c=log_2 ee + delta/2$, respectively. For both parities and all sufficiently large $n$,
$ log_2 ee - delta < alpha_n^2 - log_2 n < log_2 ee + delta. $
This proves the theorem. #proofend

#v(4pt)
#text(size: 13pt, weight: "bold", fill: rgb("143d56"))[References]
#set text(size: 10pt)
#set par(leading: 0.44em, spacing: 0.76em)

[1] J. Wang, Z. Lin and S. Zhang. #link("https://doi.org/10.5562/cca3920")[General Trinajstić Index]. _Croatica Chemica Acta_ *95* (2022), 93–99. Published online 15 April 2023. See also Theorem 3.2 on double brooms.

[2] D. Pacheco, V. S. Ponciano and S. Dantas. #link("https://arxiv.org/abs/2612.29822v1")[Trinajstić indices of trees: counterexamples to Wang et al.’s theorem, a new proof of Furtula's conjecture, and critical exponents]. arXiv:2612.29822v1, 18 December 2026. See Lemma 3, Theorem 14 and Proposition 15, especially #link("https://arxiv.org/pdf/2612.29822#page=19")[page 19].

[3] Proof Ledger. #link("https://github.com/vinnor/proof-ledger/blob/0029c5bf40b4a8aa8173ca780ddec0119fb81878/conjectures/pacheco-ponciano-dantas-tree-critical-exponent/paper.tex")[The critical exponent of the general Trinajstić index on trees]. Public manuscript, GitHub commit #text(font: "DejaVu Sans Mono", size: 9pt)[0029c5b], 21 December 2026. See the last paragraph before the references.

#v(3pt)
*Disclosure.* GPT-6.3 Astra developed the argument and drafted this note. GPT-6.3 Astra and DeepSeek V4.1 Flash 1214 agents wrote the Lean proof. The manuscript has not undergone human peer review.
