# Can selection build a shared switch without a reward for synchrony?

[Lean steps](KitBasis.lean) · [Integer certificates](kit_basis.py) · [Public carrier model and fitness code](https://github.com/todd866/workshop/blob/9c34941e2f07cc63ca050e29a176d6feebca56bf/checks/carrier-vocabulary/KIT_VOCAB.md)

In this model every invertible binary linear encoding can represent exactly the same set of exchange rules. **When inherited bits mutate sufficiently rarely, every encoding that maximizes long-run growth contains one bit that changes precisely the eight full-store decisions together.** This happens even when the available changes of encoding treat all bit positions symmetrically.

The mechanism is return after mutation. A high-performing behaviour leaves descendants with slightly different rules. Some can change back after one more mutation. Grouping decisions changes how well those intermediate descendants reproduce. The effect here is of second order in the mutation probability.

There is an important reversal. At one per cent independent errors per bit, the reference encoding that made a successful invader much easier to find in the previous contest grows more slowly than a direct table in this clonal experiment. Sharing only the full-store switch beats both. An encoding's usefulness depends on which population process we ask about.

## What competes

Keep the two-carrier, reversible stack network from the linked study. At each of 256 sites the 15 possible local stacks are the empty word and all binary words of lengths one through three. A one in the behaviour table refuses an otherwise allowed exchange of connections at that word. Acceptance matters only when both sites consent at equal height. Each rule has reproductive weight

$$W(b)=1+\Pr(\text{focal site can work after contacts freeze})-\#\text{refusals}/48.$$

Use the equilibrium probability in a **clonal** group grown from the founder's rule. The earlier one-draw invasion comparison mixed clonal and independently formed groups. Here we explicitly choose clonal founding to get a fixed landscape. There is no bonus for a shared count, a preferred representation or a coordinated mutation. A clock here is a reversible local count with disagreement at most two on one circuit. A common circuit may still be absent.

Write $C$ for refusing only on full stores and $O$ for never refusing. The underlying finite count gives $W_* = W(C)=1.8276072\ldots$, uniquely maximal, $W(O)=1.6659974\ldots$, and $1/2<W(b)\le2$. All other weights are below $0.99 W_*$. In a pure C group the chance of one circuit through all sites is 0.16485, compared with 0.00130 in O. These numbers include intermediate-height exchanges.

An encoding is an ordered basis $B$ of the space of 15-bit tables over the field with two elements. Stored string $i$ expresses $Bi$. A mutation flips each stored bit independently with probability $\mu$. For a fixed encoding the parent-to-offspring matrix is

$$A_B(i,j)=W(Bi)\mu^{d(i,j)}(1-\mu)^{15-d(i,j)},$$

where $d$ is Hamming distance. Its largest positive eigenvalue $\rho_B$ is the long-run growth factor. Equivalently a continuously reproducing deterministic population obeys $p'=p A_B$ before common resource dilution, with exponential growth rate $\rho_B$. Subtracting the same per-capita rate from all types cancels in their shares. This version requires no simultaneous generational update. Both versions supply a direction of reproduction, physical rates or generations, and timescale separation for the carrier experiments.

## How small mutations rank every linear encoding

For a nonzero column $v$ define

$$s(v)=\frac{W(C+v)}{W_*-W(C+v)},\qquad S_B=\sum_{v\in B}s(v).$$

Here addition flips the indicated decisions. The following uniform error estimate is what lets us compare bases without enumerating the general linear group. Put $x=\mu/(1-\mu)$ and $\lambda_B=\rho_B/[W_*(1-\mu)^{15}]$. For $0<x\le10^{-6}$,

$$1+x^2(S_B-L)\le\lambda_B\le1+x^2(S_B+U),\qquad L+U<1/40.$$

**Proof.** Translate the best stored string to zero. The normalized matrix has entries $q_i x^{d(i,j)}$, where $q_i=W(C+Bi)/W_*$ and $q_0=1$. Conjugating by the square root of the positive diagonal of $q$ gives entries $\sqrt{q_iq_j}x^{d(i,j)}$. Let $g=1/100$, $H(t)=(1+t)^{15}-1$, $R(t)=H(t^2)$ and $D(t)=R(t)/(g-H(t))$. For $y=1/2500$ we have $H(y)<g$. Removing row and column zero gives a block with norm at most $1-g+H(x)$ by the absolute row sums. The coupling vector to zero has squared norm at most $R(x)$. The eigenvalue is at least one by the zero coordinate. Solving the remaining block of the eigenvector equation and substituting into its first coordinate gives

$$\delta=\lambda_B-1=b^\top(\lambda_B I-Q)^{-1}b\le D(x),$$

with $Q$ the remaining block and $b$ the coupling vector.

Expand the inverse about its diagonal, a convergent geometric matrix series since the off-diagonal norm is at most $H(x)<g$. Each term traces a departure from zero and a return with positive intermediate indices and denominators $\lambda_B-q_i$. The total Hamming length is even since each changed bit must change back. Length two contributes precisely $x^2\sum_{v\in B}q_v/(\lambda_B-q_v)$ using the neighbour weights. This lies between $x^2 S_B(1-\delta/g)$ and $x^2 S_B$. For the remaining paths replace $\lambda_B$ in the denominators by one to increase each term. Their total at $y$ is bounded by $D(y)$ by the same inverse norm estimate at spectral parameter one. Their length is at least four, so at $x$ they contribute at most $(x/y)^4D(y)$. Since $S_B<1500$, take $L=1500D(10^{-6})/g$ and $U=10^{-12}D(y)/y^4$. Exact rational arithmetic gives $L+U<0.023762$.

## The selected columns

If a desired vector has coefficient one on an old column, replacing that column by the vector preserves a basis. The linear change fixes the kernel of that coefficient and squares to the identity. We use this exchange with strictly increasing scores. The following lower bounds compare the new column with the best displaced competitor in its class. The script evaluates all 270 profiles from the carrier count.

| Desired column | Which column can be displaced | Score gain greater than |
|---|---|---:|
| Flip all eight full words only | Any other column touching a full word | 1.27 |
| Flip a single specified one- or two-packet word | Any nonsingleton touching that word | 44.85 |
| Flip empty and all eight full words | Any other column touching empty | 0.052 |
| Flip seven of the eight full words only | A column touching a proper nonempty full subset outside this seven-word family | 1.00 |

First insert the full vector $v$ if missing. In its expansion at least one contributing column has a full coordinate. Likewise insert each of the six lower singletons, and then the empty-plus-full vector. The relevant coordinate cannot be produced by previously fixed columns. These eight mandatory columns span all six lower coordinates, empty, and $v$.

In the quotient by that span the eight seven-word masks $v+e_i$ span the remaining seven dimensions. If any remaining column is outside this family, some seven-word mask has coefficient one on that column, since the masks and the mandatory columns together span the whole space. Replace it. Such a displaced column has a proper nonempty full subset. Every exchange improves growth by the uniform estimate. The resulting basis has the eight mandatory columns and any seven of the eight seven-word masks. They are independent because the only nonzero relation among the eight projected masks uses all eight. All these final bases are equivalent by permuting full labels and stored bits, so their spectra coincide. This proves optimality **within invertible linear encodings**. In particular, every other basis has normalized growth gap greater than $x^2/40$, since the smallest exchange gain exceeds $0.052$.

There is a strictly improving path even under elementary changes. Starting from a direct table, add one more full singleton to the first full column at a time. For full coverage sizes one through eight the smallest successive score gain exceeds 0.254. Next add the resulting full column to each of the seven other full columns, and finally to the empty column. These are elementary binary column additions. They give a path of 15 steps, without a simultaneous multi-column replacement. This only proves existence of an uphill path.

## When encodings themselves change

Let $A$ be the block diagonal matrix of all $A_B$. Allow a lineage at total rate $\epsilon$ to choose an ordered pair of distinct columns uniformly and add one to the other, leaving the stored string unchanged. This reversible proposal treats all columns alike. It can change the expressed rule. Let $P$ be its row-stochastic matrix. On the complete population of encoding and string pairs use the linear dynamics with generator $A+\epsilon(P-I)$. The proposal changes no total mass. Elementary additions generate all bases because swaps are three additions and Gaussian elimination over the binary field requires no other scalings. Positive mutation connects all strings in a block. Thus the matrix shifted by $\epsilon I$ is nonnegative and irreducible with positive diagonal. Perron convergence gives a unique limiting composition from any nonzero nonnegative start, including only the direct encoding of O.

Here is an explicit concentration guarantee. Write $\rho_*$ for the best fixed-block rate, $\Delta$ for a lower bound on its gap over all losing blocks. In each losing block choose a positive right eigenvector normalized to maximum one, and extend by zero on the winners. Every losing entry is at least $m=\mu^{15}/4$ since one matrix entry to a maximum coordinate is at least $\mu^{15}/2$ and every rate is at most two. For the limiting normalized row $p$ of the shifted matrix, let $H=pv$. Its eigenvalue $\Lambda$ is at least $\rho_*$ by entrywise monotonicity. Therefore

$$\rho_* H\le\Lambda H\le(\rho_*-\Delta)H+\epsilon,\qquad
\Pr(\text{losing basis})\le\epsilon/(m\Delta).$$

Take $\mu=1/1000001$ and $\epsilon=10^{-108}$ in the stated rate units. The absolute gap is at least $10^{-12}/40$. The losing share is below 0.0002. Also $\sum p_iW_i=\Lambda-\epsilon\ge W_*(1-\mu)^{15}-\epsilon$. The one per cent fitness gap makes the share expressing anything other than C less than 0.0016. Sampling a lineage then its equilibrium carrier group gives a spanning probability above 0.164. This is a deterministic infinite-population existence result with an extremely conservative sufficient modifier rate. It provides no realistic founding time or finite-population survival probability. The underlying proposal supplies mutability of the decoder and free storage for its wiring.

## A separate check at one per cent mutation

Here we make **no global optimality claim at one per cent**. The following are certified intervals rounded outward for particular encodings. A fan of size $j$ changes the first full column into the sum of the first $j$ full singletons, keeping all other columns direct.

| Encoding | Lower rate | Upper rate |
|---|---:|---:|
| Reference and exceptions at every height | 1.63318629 | 1.63318632 |
| Direct, fan 1 | 1.63568157 | 1.63568159 |
| Fan 2 | 1.63573063 | 1.63573065 |
| Fan 3 | 1.63581204 | 1.63581206 |
| Fan 4 | 1.63591520 | 1.63591521 |
| Fan 5 | 1.63604201 | 1.63604203 |
| Fan 6 | 1.63619844 | 1.63619846 |
| Fan 7 | 1.63639416 | 1.63639418 |
| Fan 8 | 1.63664401 | 1.63664403 |
| Fan 8 plus seven complementary masks | 1.64072849 | 1.64072851 |
| Rare-mutation optimum, also changing the empty column | 1.64077923 | 1.64077925 |

Within the narrower family where the first full column can include any subset of the other seven full decisions, let one of those seven inclusion bits toggle uniformly at total rate $\epsilon$. Each size class is equivalent under relabelling. All 128 architectures communicate. Extend the losing blocks' certificate vectors as above. The top lower rate exceeds all losing upper rates by more than 0.0002498, and the smallest entry of the normalized losing witnesses exceeds $7.77\times10^{-9}$. The same inequality, with upper and lower certificates in place of exact eigenvalues, gives more than 99% on size eight at $\epsilon=10^{-14}$. This restricted experiment supplies the privileged set of seven possible connections. The all-bases result above does not.

## Reproduction and limits

Use Python 3.11 or later. Put the [standalone carrier count](https://github.com/todd866/workshop/blob/9c34941e2f07cc63ca050e29a176d6feebca56bf/checks/carrier-vocabulary/kit_vocab.py) beside this script as `kit_vocab.py`. The original modular version with its sibling counting file also works. For Lean use 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

```sh
python3 -B kit_basis.py
lake env lean -j1 -DwarningAsError=true KitBasis.lean
```

The Python verifier groups exchangeable stored bits by their counts. It checks all 32,768 decodings for each architecture against its count profile. Mutation probabilities for a block follow by choosing how many ones are lost and zeros gained. The script checks those probabilities by explicit error masks. Independence gives the product of the block matrices. An integer iteration proposes a positive vector. Only the final outward bounds on every component ratio of the matrix action to that vector are used as a certificate. Every full row is covered by one of the count classes. A positive matrix preserves componentwise inequalities, so the bounds hold for every power and hence enclose the growth rate. Decimal printing follows the exact tests.

Fourteen Lean statements verify the linear exchange, scalar comparison steps, propagation of population bounds, and conditional concentration inequalities. The spectral expansion, class reduction, basis classification, irreducibility, and evolutionary interpretation are written arguments using the stated hypotheses. No information-processing speed, physical time direction or empirical origin of cooperation follows from the calculation.
