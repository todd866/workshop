# How long can an endpoint reveal the sign of a starting position?

A walker starts at either $x$ or $-x$ on a ring of $2L$ sites. The choices are equally likely. Each step is independently left or right with probability one half. You see only the endpoint after $n$ steps.

**The optimal guess needs only the half of the ring where the walker finishes.** Guess plus on sites $1,\ldots,L-1$, minus on the opposite half and toss a fair coin on the two boundaries. Its advantage over chance, measured as twice the success probability minus one, is exactly the probability that a walk from $x$ has avoided both boundaries through step $n$.

For instance, take $L=4$ and $x=2$. After two steps half the walks finish back at the starting site and the other half finish on a boundary. The best success probability is $3/4$.

## Why it works

Let $P$ average over the two neighbouring sites. A score $f$ has period $2L$ and takes values in $[-1,1]$. Its odd part $g(y)=(f(y)-f(-y))/2$ changes sign under reflection about both 0 and $L$. Averaging preserves both symmetries, so every $P^n g$ vanishes at those walls.

By symmetry of the random walk, $P^n g(x)$ is half the difference of expected scores from the two starts. Inside the interval this evolves by the same recursion as survival with absorbing boundaries. Its initial magnitude is at most one. The half-ring score $s(y)=\operatorname{sign}(\sin(\pi y/L))$ attains one everywhere inside. This is the discrete reflection argument.

For integers $L>0$, $0\le x\le L$, $n\ge0$ the [Lean proof](../checks/RadialFold.lean) establishes

$$
 |P^n g(x)|\le P^n s(x)=S_n(x),\qquad
 (n+1)S_n(x)\le x(L-x)\le L^2/4 .
$$

Here $S_n$ counts survival from step zero, so starting at a wall gives zero even when $n=0$. With $L=1$ every site is a wall. The bound follows by induction since averaging the quadratic $x(L-x)$ subtracts one at an interior site. The exact survival identity can be much sharper than the bound.

The formal statements concern scores and recursions. Their equal-prior decision interpretation uses the symmetry just described. No direction of physical time or thermodynamic irreversibility follows. The result assumes a fair walk and endpoint access. A path record gives a different problem.

## Reproduce

From the repository root with the pinned Mathlib environment available, run

```sh
(cd lean/mathlib && lake env lean -DwarningAsError=true ../../checks/RadialFold.lean)
python3 -B checks/verify_radial_fold.py
```

The [integer replay](../checks/verify_radial_fold.py) compares full endpoint counts, the half-ring score, survival counts and the quadratic bound. It includes both boundaries and the two-site ring.
