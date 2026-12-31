# When does a near return certify a matrix trace?

[Lean proof](../checks/FirstReturnTrace.lean) · [Exact tests](../checks/verify_first_return_trace.py)

Three rotating phases can stay distinct and still give exactly the right average for a matrix product. The question is how many symbols per index we can trust. In the example below, **five work and six fail**. Every pair of phases passes even at six.

A *return* here means that two side phases come close to their starting positions at a completed turn of a third, primary phase. We use the earlier misses as evidence. Any incorrect product that survives the proposed average would force a return too early to be consistent with those misses.

The exact average is on a **rational comparison cycle** inferred from the return. The theorem allows bounded errors in observing the return. It does not give exact cancellation on the original noisy path.

## A test using observed turns

Measure angles in turns. Suppose the side phases advance by fixed amounts $x,y$ per primary revolution. The speed along the path may vary. Write $\|z\|_{\mathbb T}$ for distance to the nearest integer. Suppose we know integers $q>0,a,b$ and real bounds $G,E$ satisfying

$$
\begin{aligned}
|qx-a|,\ |qy-b| &\le E,\qquad 0\le E\le 2G,\\
\max(\|nx\|_{\mathbb T},\|ny\|_{\mathbb T}) &>G
           \qquad (1\le n<q).
\end{aligned}
$$

The second line is strict. If $q=1$ there are no earlier tests.

For instance, take the first positive revolution whose **observed** maximum distance is at most $\tau$. If each observed displacement differs from the true displacement by at most $\eta$ turns, take $G=\tau-\eta$ and $E=\tau+\eta$. Use lifts consistent with the error bound when choosing the two integers at the hit. If the observed final miss is $\rho\le\tau$, tighten the bound to $E=\rho+\eta$. The error must cover the entire displacement, including the starting measurement. Verify $E\le 2G$ before using the test.

Choose $D$ marks per primary turn and a positive integer side $s$ satisfying

$$
  s\le \min(q,D), \qquad s-1\le q(G-E/2). \tag{1}
$$

Set $L=Dq$. The comparison phases at mark $h=0,\ldots,L-1$ are $h(q,a,b)/L$ turns. Use $\zeta=\exp(2\pi i/L)$. For three arbitrary complex $s\times s$ matrices, form the following three numbers at each mark, with all indices running from $0$ to $s-1$.

$$
\begin{aligned}
F_A(h)&=\sum_{i,j} A_{ij}\zeta^{h(qi-aj)},\\
F_B(h)&=\sum_{v,w} B_{vw}\zeta^{h(av-bw)},\\
F_C(h)&=\sum_{k,u} C_{ku}\zeta^{h(bk-qu)}.
\end{aligned}
$$

**Theorem.** Under (1) and the return bounds,

$$
\frac1L\sum_{h=0}^{L-1} F_A(h)F_B(h)F_C(h)
=\sum_{i,j,k}A_{ij} B_{jk} C_{ki}
=\operatorname{tr}(ABC).
$$

The inputs are independent choices. No statistical independence of the phases is required. The test is sufficient. Failure to certify a width does not by itself exhibit an error.

## Why an incorrect product forces an earlier return

1. **The three integers have no common divisor greater than one.** A common divisor $g\ge2$ would give an earlier return at $q/g$ with both errors at most $E/g\le G$.

2. **The two side frequencies have no short relation.** Suppose $q$ divides $aJ+bK$ with $|J|,|K|<s$. By step 1 choose integers $l,m,t$ with $al+bm+qt=1$. Then $r=Kl-Jm$ satisfies $ra\equiv K$ and $rb\equiv-J$ modulo $q$. Replace $r$ by a representative $n$ with $|n|\le q/2$. If $n=0$, both $J,K$ are multiples of $q$ and therefore zero. Otherwise for suitable integers $U,V$,

$$
 |nx-U|\le (|K|+|n|E)/q\le G,\qquad
 |ny-V|\le (|J|+|n|E)/q\le G.
$$

This contradicts rejection at $|n|$. Taking the nearer of the two directions around the cycle accounts for the half in (1). In particular all $s^2$ residues $aj+bk$ for digit pairs are distinct modulo $q$, so $s^2\le q$ and $s^3\le L$.

3. **Averaging selects exactly the three matching indices.** The product of the three characters has signed frequency

$$
 d=q(i-u)+a(v-j)+b(k-w).
$$

Its average is one if $L$ divides $d$ and zero otherwise, by the finite geometric sum. Divisibility implies $q\mid a(v-j)+b(k-w)$, so step 2 gives $v=j$ and $k=w$. Now $D\mid i-u$ forces $i=u$. Conversely these three equalities make $d=0$. Expanding the finite sums proves the theorem.

## A failure that all pairwise checks miss

Take $q=46$, $a=48$, $b=51$ and $D=12$. The [test](../checks/verify_first_return_trace.py) starts from $x=(48+\eta)/46$ and $y=(51-\eta)/46$ with $\eta=1/10000$. At primary turn $n$ add $(-1)^n\eta$ to the first displacement and subtract it from the second. With threshold $0.1+\eta$ the first observed return is at 46. Using the threshold alone would certify only three symbols. The final observed miss is $2\eta$. The bounds $G=0.1$ and $E=3\eta$ give $q(G-E/2)=4.5931$, certifying side five.

| Side | Products checked | Correct products retained | Incorrect products retained |
| ---: | ---: | ---: | ---: |
| 5 | 15,625 | 125 | 0 |
| 6 | 46,656 | 216 | 24 |

At side six, each of the three frequency pairs $(p,r)$ gives 36 distinct residues $pi+rj$ modulo 552. Yet $3\cdot46-5\cdot48+2\cdot51=0$. Put a single one in each of $A_{4,5},B_{0,2},C_{4,1}$, with every other entry zero. The true trace is zero and the comparison average is **one**. Adding more marks per revolution cannot fix a frequency that already vanishes before reduction modulo $L$.

## Why the half-error term is sharp

This part is a written argument. For odd $q\ge11$, put

$$
 t=\frac{2q-1}{q(q+1)},\qquad x=(2+t)/q,\qquad y=(2-t)/q.
$$

At $q$ the two target integers are both 2 and the miss is $t$. If at some $1\le n<q$ the two displacements were within $t$ of integers, those integers would coincide since $4t<1$. The maximum error to that common integer is at least $\|2n/q\|_{\mathbb T}+nt/q$. The first term is at least $2/q>t$ except at $n=(q\pm1)/2$. There the sum is at least $1/q+(q-1)t/(2q)>t$. Thus we may take $G=E=t$.

Since $qt\to2$, replacing $E/2$ by $cE$ for any fixed $c<1/2$ would eventually admit side two for $D\ge2$. But the two equal frequencies have the relation $(1,-1)$. The side-two choice $i=u=j=k=0$, $v=w=1$ already gives an incorrect product with zero residual. The coefficient is sharp for this universal inequality.

## Scope and reproducibility

* `observedPassage` converts lifted observation bounds into the true gap and miss inequalities with separate rejection and endpoint bounds. `certified` excludes the short relations and `capacity` proves $s^2\le q$.
* `factor`, `signed`, `cancellation` and `certifiedTrace` give the factorization, exact selection and expanded trace identity for any primitive root of the required order. `examplePassage` proves the bounds directly for the two true drifts. `fiveTrace` proves the five-symbol identity and `sixthLeak` proves the false response for every positive $D$ at side six. The Python check supplies the observed stopping decision, pairwise checks and table.
* `scaledDrift` bounds the true side error relative to the comparison at ideal marks by $E$ turns per coordinate. For a single product the resulting change in its averaged coefficient is at most $4\pi(s-1)E$ by the chord bound. That last estimate is written and assumes exact sampling of the true turns. It is a per-product bound.

The certificate takes three phase readings and the matrix factors as given. It leaves open how a physical system might produce those signals or read them out. It establishes neither a turbulence exponent nor a faster matrix algorithm. For context on exact integration of trigonometric polynomials using rank-one lattices, see [Kämmerer](https://arxiv.org/abs/2012.14263). We make no priority claim.

Run from the repository root with the usual Mathlib cache available.

```sh
(cd lean/mathlib && lake env lean ../../checks/FirstReturnTrace.lean)
python3 -B checks/verify_first_return_trace.py
```

The Lean file uses Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` from the repository manifest. It prints axiom reports for all 20 theorems. The Python check uses only the standard library. It enumerates 34,169 rational threshold cases with denominators 5 through 32, including 25,444 that certify at least two symbols. It also checks four members of the sharpness family and every product in the table using integer divisibility.
