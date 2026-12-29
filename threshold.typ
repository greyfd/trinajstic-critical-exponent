#set document(title: "The second-order term for star minimization of the general Trinajstić index")
#let repo = "https://github.com/greyfd/trinajstic-critical-exponent"
#let proof = repo + "/blob/edfb569f31a7c109a3453e93a476b1aa9ec0f261/"
#show link: set text(fill: rgb("15567a"))
#set page(paper: "us-letter", margin: (x: 0.95in, top: 0.9in, bottom: 0.88in),
  header: context [#set text(size: 8.5pt, fill: rgb("415366"))
    GRAPH THEORY #h(1fr) RESEARCH NOTE   /   29 DECEMBER 2026
    #v(2pt)#line(length: 100%, stroke: 0.5pt + rgb("a9b8c6"))],
  footer: context [#set text(size: 9pt, fill: rgb("415366"))
    AI-generated draft for review #h(1em) #link(repo)[#underline[GitHub repository]] #h(1em) #link(proof + "StarThreshold.lean")[#underline[Lean 4.32.0 proof]] #h(1fr) #counter(page).display("1 / 1", both: true)])
#set text(font: "Libertinus Serif", size: 11.5pt, lang: "en")
#set par(justify: true, leading: 0.58em, spacing: 1.04em)
#set heading(numbering: "1.")
#show heading: set text(size: 14pt, fill: rgb("143d56"))
#let subhead(title) = heading(numbering: none, title)
#let numbered(n, body) = math.equation(block: true, numbering: (..) => [(#n)], body)
#let ee = $upright(e)$
#let proofend = [#h(1fr)$square$]
#text(size: 21pt, weight: "bold")[The second-order term for star minimization of the general Trinajstić index]

#v(3pt)
In a tree $T$ on $n>=4$ vertices, let $N(u,v)$ count the vertices strictly closer to $u$ than to $v$. Define the imbalance by $Delta(u,v) = abs(N(u,v) - N(v,u))$. For $p>0$ write
$ F_T (p) = sum_(\{u,v\}) (Delta(u,v)/(n-2))^p. $
Summing over unordered pairs of distinct vertices gives the general Trinajstić index of Wang, Lin and Zhang [1] divided by $(n-2)^p$. Each endpoint counts for itself, so $0 <= Delta <= n-2$ and each pair's weight is nonincreasing in $p$. In the star $S_n$, only the $n-1$ edges contribute, each with weight one.

Let $alpha_n$ be the infimum of the positive exponents for which some non-star tree has $F_T (p) <= n-1$. Pacheco, Ponciano and Dantas [2, Theorem 14] prove that the star uniquely minimizes the index up to isomorphism below $alpha_n$. It ties at $alpha_n$ and loses above it. Their Proposition 15 bounds the limit superior of $alpha_n / sqrt(log_2 n)$ by one. Proof Ledger [3] gives a matching lower bound at leading order and explicitly leaves the next term undetermined.

#block(inset: 10pt, width: 100%, fill: rgb("eef4f7"), stroke: (left: 2pt + rgb("185470")))[
  *Theorem.* As $n -> infinity$,
  $ alpha_n^2 = log_2 n + log_2 ee + o(1). $
  Equivalently, $sqrt(log_2 n) (alpha_n - sqrt(log_2 n)) -> (log_2 ee)/2$.
]

#subhead[Why the constant appears]
Fix a real number $c$. For all sufficiently large $n$, put
$ p = sqrt(log_2 n+c), quad q=2^(-p), quad n q^p = 2^(log_2 n-p^2) = 2^(-c). $
Consider the double broom in Section 6: a path on $k = n q (1+1/p) + O(1)$ vertices with equally many leaves attached at each end. Its $n-k$ leaf edges contribute one each. To tie or beat the star, all other pairs together must contribute at most $k-1$.

Pair each leaf with the path vertex two steps away. These pairs contribute $n q + o((n q)/p)$ in total, leaving $(1+o(1))(n q)/p$ for the other pairs. After division by $(n q)/p$, the upper bound in Section 6 for those other pairs has leading term
$ n (k/n)^p = 2^(-c) (k/(n q))^p -> ee dot 2^(-c). $
Although $k/(n q)$ tends to one, raising it to the power $p$ preserves the effect of the extra $1/p$: $(1+1/p)^p -> ee$. Thus the double broom beats the star when $ee dot 2^(-c)<1$.

Conversely, suppose a non-star ties or beats the star for arbitrarily large $n$. Sections 1–4 locate a path of vertices with large subtrees. Short and long pairs impose opposing constraints on its length. Eliminating that length in Section 5 gives $ee dot 2^(-c) <= 1$. The two bounds meet at $c=log_2 ee$.

#pagebreak()
= A branch with small contribution
Suppose that along a sequence $n -> infinity$ there are non-star trees $T$ with $F_T (p) <= n-1$. Root each $T$ at a centroid $r$, so each component of $T-r$ has size at most $n/2$. Such a vertex exists: moving toward a component of size $s>n/2$ lowers the sum of distances by $2s-n$. Call the components branches. Write $s(v)$ for the size of the rooted subtree at $v$, including $v$.

For each branch $B$, consider ancestor–descendant pairs whose descendant lies in $B$. Write $Q_B$ for their total weight at distances one and two, allowing $r$ as ancestor. Write $D_B$ for their total weight at distances of at least three, requiring both vertices in $B$. Each selected pair belongs to just one branch, so
$ sum_B (Q_B+D_B) <= F_T (p) <= n-1 = sum_B abs(B). $
A singleton branch contributes exactly one through its edge to $r$. Since $T$ is not a star, at least one branch has size two or more. If every such branch contributed more than its size, the left sum would exceed the right. Thus we can choose a branch $B$ with $b=abs(B)$, $Q=Q_B$ and $D=D_B$ satisfying
#numbered(1, $b>=2, quad Q + D <= b.$)

= Short pairs force many heavy vertices
The midpoint of an ancestor–descendant path determines the two counts [2, Lemma~3]. For a middle edge with deeper endpoint $w$, they are $n-s(w)$ and $s(w)$. For a middle vertex $w$, let $u$ be its child toward the descendant. The counts are $n-s(w)$ and $s(u)$. Indeed, cutting the middle edge or deleting the middle vertex separates the two strict sides. In the latter case, all other vertices are equidistant. The ancestor's side is at least as large by the centroid condition.

Call $v in B$ *heavy* if $s(v)>n/(8p)$, and *light* otherwise. Let $h$ count the heavy vertices. We claim
#numbered(2, $Q >= (1+q)(b-h).$)
Assign each edge in $Q$ to its deeper endpoint and each distance-two pair to its middle vertex. The group at $v in B$ consists of its parent edge and the pairs joining its parent to its children. We distribute the weight of these disjoint groups as follows.

- A leaf's group contains only its edge, of weight one. Its parent lies in $B$ since $b>=2$. The extra $q$ for the leaf comes only from its parent's group.
- At a light non-leaf $v$ with $t>=1$ children, each of the $1+t$ imbalances is at least $n-2s(v)$. Bernoulli's inequality bounds each weight below by $(1-1/(4p))^p >= 3/4$. Since $q<=1/4$, the group has weight at least $(3(1+t))/4 >= 1+q+t q$. Allocate $1+q$ to $v$ and $q$ to each leaf child.
- At a heavy vertex $v$, use only the pairs joining its leaf children to their grandparent. Each such pair has imbalance $n-s(v)-1 >= (n-2)/2$, so its weight is at least $2^(-p)=q$. Allocate $q$ to the leaf.

All leaves are light for large $n$. Each light vertex thus receives $1+q$ without counting any pair twice, proving (2). Now (1) and (2) give $b q+D <= (1+q)h$. Since $D>=0$ and $h<=b$,
#numbered(3, $h >= (b q)/(1+q)>0, quad D <= (1+q)h-b q = h-q(b-h) <= h.$)
Since $h>0$, the branch contains a heavy vertex, so $b>n/(8p)$. Thus $h>=(n q)/(8p(1+q))=n^(1-o(1))$.

#pagebreak()
= Almost all heavy vertices lie on a single path
Put $A=1-p^(-2)$. Let $K$ count the *large* vertices $v in B$, those with $s(v)>(A n)/2$. Each is heavy. We claim
#numbered(4, $0 <= h-K <= 24p + (8p^(2p+1))/n h.$)
For each of the $h-K$ heavy vertices $v$ that are not large, count every pair $(v,z)$ with $z$ in its subtree, including $v$ itself. Each $v$ gives more than $n/(8p)$ pairs. At most $3b$ pairs have distance at most two: for each $z$, only $z$, its parent and its grandparent qualify as $v$.

Every other pair occurs once in $D$, with $v$ the shallower vertex. By the midpoint rule its imbalance is at least $n-2s(v)>=n/p^2$, so its weight is at least $p^(-2p)$. Hence
$ (h-K) n/(8p) <= 3b+p^(2p)D <= 3n+p^(2p)h. $
Multiplying by $(8p)/n$ proves (4). Since $p log p = o(log n)$ and $h = n^(1-o(1))$, we get
$ 0 <= p(1-K/h) <= (24p^2)/h + (8p^(2p+2))/n -> 0. $
In particular $K$ tends to infinity and $p/K -> 0$. No two large vertices in $B$ can be incomparable: their disjoint subtrees would have combined size greater than $A n > n/2 >= b$. All their ancestors in $B$ are large too. They therefore form a path $v_1,...,v_K$ starting at depth one. Also $b>= (A n)/2$.

= The cost of the long path
Pair $v_i$ for $1<=i<=K-3$ with every $z$ below $v_K$, including $v_K$. Write $j>=K$ for the depth of $z$. A subtree at depth $d$ omits $d-1$ ancestors in $B$, so its size is at most $b-d+1$. Hence
#numbered(5, $Delta(v_i,z) >= n-2b+i+j-1 >= K+i-1.$)
Indeed, when $i+j$ is odd the deeper endpoint of the middle edge has depth $(i+j+1)/2$. When $i+j$ is even the two subtree sizes subtracted from $n$ are at depths $(i+j)/2$ and $(i+j)/2+1$. Both cases give (5).

These distinct pairs have distance at least three. We bound $D$ anew, without adding the count in (4). Each $t=K+i-1$ gives $s(v_K)>(A n)/2$ pairs of weight at least $(t/n)^p$. Since $t^p >= integral_(t-1)^t x^p dif x$,
#numbered(6, $D &>= (A n)/(2 n^p) sum_(t=K)^(2K-4) t^p \
  &>= (A n^(1-p))/(2(p+1)) [(2K-4)^(p+1)-(K-1)^(p+1)] \
  &= R_n (n h)/(p+1) ((2h)/n)^p.$)
Here we factored $(2h)^(p+1)$ out of the brackets, leaving
$ R_n = A (((K-2)/h)^(p+1) - ((K-1)/(2h))^(p+1)) -> 1. $
Indeed, $p(1-(K-2)/h) = p(1-K/h)+(2p)/h -> 0$, while $(K-1)/(2h)<=1/2$.

#pagebreak()
= The lower bound on the threshold
Set $x = (2h)/(n q)$, so $(2h)/n = q x$. Divide the inequality $b q + D <= (1+q)h$ from Section 2 by $h$. Applying (6) with $b >= (A n)/2$ and $n q^p = 2^(-c)$ gives
#numbered(7, $1+q >= (b q)/h + D/h >= A/x + (B_n x^p)/(p+1), quad B_n = R_n 2^(-c).$)
The first term decreases with $x$ and the second increases. To eliminate $x$, write their sum as a weighted arithmetic mean and bound it below by the corresponding geometric mean:
$ 1+q >= p/(p+1) dot ((p+1)A)/(p x) + 1/(p+1) dot B_n x^p
  >= (((p+1)A)/(p x))^(p/(p+1)) (B_n x^p)^(1/(p+1)). $
Here $B_n>0$ for large $n$. Raising both sides to the power $p+1$ cancels $x$ exactly:
$ (1+q)^(p+1) >= (((p+1)A)/p)^p B_n. $
Now $p q -> 0$, $A^p -> 1$ and $(1+1/p)^p -> ee$. Since $R_n -> 1$, taking limits gives $1>=ee dot 2^(-c)$, or $c>=log_2 ee$. Thus for fixed $c<log_2 ee$ and all sufficiently large $n$, every non-star has $F_T (p)>n-1$.

= A matching construction
Take $c>log_2 ee$ and put $X=n q(1+1/p)$. Round $X$ to a nearest integer $k$ of the same parity as $n$. Consecutive integers of that parity differ by two, so $abs(k-X)<=1$. Since $n q -> infinity$ and $X/n -> 0$, we have $3<=k<n$ for large $n$. Thus $a=(n-k)/2$ is a positive integer for either parity of $n$.

As in [2, Proposition 15], form a double broom $T$ by attaching $a$ leaves to each end of a path $v_1,...,v_k$. We refine the estimate in [2] by counting pairs directly. For a leaf $ell$ attached to $v_1$,
$ Delta(ell,v_j) = cases(n-2 & quad j=1, a+k-2 & quad j=2, k+1-j & quad 3<=j<=k.) $
For $j=2$ the strict sides have sizes $1$ and $a+k-1$. For $j>=3$ the two groups of $a$ leaves cancel. The path contributes $floor((j-1)/2)$ vertices on the leaf side and $k-floor(j/2)$ on the other. Their difference gives the last line. Reflection treats the other endpoint. Two leaves have imbalance zero by symmetry. Two path vertices have imbalance at most $k$, since again the two groups of leaves cancel.

For each leaf, number the path from its attachment point. At $j=2$ the normalized imbalance is $(a+k-2)/(n-2)=1/2 (1+(k-2)/(n-2))$. For $3<=j<=k$ the imbalances run from $k-2$ down to one. We bound their power sum by an integral:
$ sum_(t=1)^(k-2) t^p <= integral_1^(k-1) x^p dif x <= k^(p+1)/(p+1). $
Combining the contributions of the $n-k$ leaves and the $binom(k,2)$ pairs of path vertices gives
#numbered(8, $ F_T (p) <= (n-k) + (n-k) q (1+(k-2)/(n-2))^p + (((n-k) k)/(p+1) + binom(k,2)) (k/(n-2))^p. $)

#pagebreak()
*Estimating the three terms in (8).* Rounding changes $k/(n q)$ by at most $1/(n q)=o(1/p)$. Hence
$ k/(n q) = 1+1/p+o(1/p), quad n (k/n)^p = 2^(-c) (k/(n q))^p -> ee dot 2^(-c). $
Since $k/n=O(q)$ and $p^2 q -> 0$, the factor $(1+(k-2)/(n-2))^p$ is $1+O(p q)=1+o(1/p)$. The second term is therefore $n q + o((n q)/p)$. Subtracting the star's value from the first two terms gives
$ n-k + n q + o((n q)/p) - (n-1) = - (n q)/p + o((n q)/p). $
In the last term, $binom(k,2)$ is negligible compared with $((n-k) k)/(p+1)$ because $(p k)/n -> 0$. Also $(n/(n-2))^p -> 1$. Dividing the last term by $(n q)/p$ gives
$ (1+o(1)) p/(p+1) dot k/(n q) dot n (k/n)^p -> ee dot 2^(-c). $
Combining these estimates, we find that for all sufficiently large $n$,
$ p/(n q) (F_T (p)-(n-1)) <= -1 + ee dot 2^(-c) + o(1) < 0. $

*Locating the threshold.* For any $delta>0$, put
$ c_(plus.minus) = log_2 ee plus.minus delta/2, quad p_(plus.minus) = sqrt(log_2 n + c_(plus.minus)). $
For large $n$, every non-star has $F_T (p_(-)) > n-1$ by Section 5. Since $F_T$ is nonincreasing, the same holds at every smaller positive exponent. Thus the infimum $alpha_n$ is at least $p_(-)$. The double broom beats the star at $p_(+)$, so $alpha_n <= p_(+)$. Squaring these bounds gives
$ log_2 ee - delta/2 = c_(-) <= alpha_n^2 - log_2 n <= c_(+) = log_2 ee + delta/2. $
Since $delta$ was arbitrary, this proves the limit and implies $alpha_n / sqrt(log_2 n) -> 1$. Dividing the difference of squares by $alpha_n / sqrt(log_2 n) + 1$ gives the equivalent form. #proofend

#subhead[Formal verification]
The #link(proof + "Verify.lean")[#underline[statement in Verify.lean]] uses graph distances and the unnormalized index. Run #raw("./verify.sh") from the #link(repo)[#underline[repository]] to build the proof, audit its axioms and replay the modules through Lean's kernel.

#subhead[References]
#set text(size: 10pt)
#set par(leading: 0.44em, spacing: 0.76em)

[1] J. Wang, Z. Lin and S. Zhang. #link("https://doi.org/10.5562/cca3920")[General Trinajstić Index]. _Croatica Chemica Acta_ *95* (2022), 93–99. Published online 15 April 2023. See also Theorem 3.2 on double brooms.

[2] D. Pacheco, V. S. Ponciano and S. Dantas. #link("https://arxiv.org/abs/2612.29822v1")[Trinajstić indices of trees: counterexamples to Wang et al.’s theorem, a new proof of Furtula's conjecture, and critical exponents]. arXiv:2612.29822v1, 18 December 2026. See Lemma 3, Theorem 14 and Proposition 15, especially #link("https://arxiv.org/pdf/2612.29822#page=19")[page 19].

[3] Proof Ledger. #link("https://github.com/vinnor/proof-ledger/blob/0029c5bf40b4a8aa8173ca780ddec0119fb81878/conjectures/pacheco-ponciano-dantas-tree-critical-exponent/paper.tex")[The critical exponent of the general Trinajstić index on trees]. Public manuscript, GitHub commit #text(font: "DejaVu Sans Mono", size: 9pt)[0029c5b], 21 December 2026. See the last paragraph before the references.

#v(3pt)
*Disclosure.* GPT-6.3 Astra developed the argument and drafted this note. GPT-6.3 Astra and DeepSeek V4.1 Flash 1214 agents wrote the Lean proof. The manuscript has not undergone human peer review.
