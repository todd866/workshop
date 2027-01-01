# A symmetric interaction entangles a clock pair with the oscillator population

[Exchange observable](CLOCK_SWAP.md) · [Branch phase](CLOCK_JITTER.md) · [Lean algebra](ClockCharge.lean) · [Numerical check](clock_charge.py) · Output

Two clock fields can obey identical laws, with the allocation of a conserved charge replacing the unequal coefficients of the exchange example. A coherent superposition of allocations has **no net signed exchange signal**. The signal occurs in the joint statistics. A classical mixture gives the same conditional signal, but it fails a second test involving a coherent exchange of the clocks.

## One interaction strength

Use two homogeneous compact scalar fields of period $2\pi$, each with the same unit wedge interaction with its own group of isotropic amplitudes. The assignment of partners is a premise. Write $B_i$ for the gradient energy of group $i$ and use the reduced matter Lagrangian
$$
 \sum_{i=A,B}(V+2B_i)\dot T_i^2/2+V\sum_j\dot q_j^2/2-B_A-B_B .
$$
Each integer clock momentum $P_i$ is conserved. In the two-dimensional subspace $|0\rangle=|2p,p\rangle$, $|1\rangle=|p,2p\rangle$ for integer $p>0$, total charge is $3p$ and $C^2=6(P_A^2+P_B^2)=30p^2$. The expanding positive root commutes with both charges. With $Z_i=W_i/C^2$, $d=(P_A^2+P_B^2)/V^2$, its square divided by $C^2$ in sector zero is
$$
 (U+W_A+W_B)/C^2+\tfrac45(I+dZ_A)^{-1}+\tfrac15(I+dZ_B)^{-1}.
$$
In sector one exchange the weights. This follows by substituting $P_i=(V+2B_i)\dot T_i$ in the Hamiltonian constraint. The formula uses **two separate inverses**. Replacing them by the inverse of a weighted sum changes the finite dynamics. The uncut convergence proof applies to the positive weighted sum term by term.

To respect charge quantisation take $H_b=\sqrt{6/C}$, $V_0=H_b^{-3}$ and choose coordinate side $2\pi j$ nearest $2^{1/3}H_b^{-2/3}$ with $a_0=1/(2\pi j H_b)$. Round $a_0/(2H_b)$ down to an even $N$. As $p\to\infty$, $r=NH_b/(6a_0)\to1/12$, $C/N\to\infty$, $C/N^{3/2}\to24$, and $Cd=36e^{-6\alpha}$. Both allocations have identical bare clock energy. The shared bare reference volume and initial probe fraction are those of the exchange calculation.

## Exact two-qubit reduction

Start from the product of the equal positive clock superposition and the equal positive oscillator superposition in [Clock swap](CLOCK_SWAP.md). Only the split **clock pair versus all amplitudes** starts unentangled. The initial states within each side already have coherence. Write $l,h$ for the evolved unit amplitude branches under sector zero, with opposite parity at every amplitude. Sector one evolves them as $Sh,Sl$, where $S$ exchanges the groups. The joint state is
$$
 (|0\rangle(l+h)+|1\rangle S(l+h))/2 .
$$
Thus $X_c\otimes S$ has eigenvalue one throughout, where $X_c$ interchanges the clock allocations. With $M=i[S,P]/2$ for first-A parity $P$, the two conditional means are $s$ and $-s$ where $s=\operatorname{Im}\langle Sl,h\rangle$. Hence $\langle I\otimes M\rangle=0$ and $\langle Z_c\otimes M\rangle=s$.

On the amplitude side alone, map any vector $v$ in the low parity sector to $|0\rangle v$ and $Sv$ to $|1\rangle v$. The sectors are orthogonal, so this fixed decoding is an isometry on the support, independent of the endpoint. In this representation $S=X$ and $M=Y$ on the decoded bit. The joint state becomes
$$
 (\Phi^+\otimes l+\Psi^+\otimes Sh)/\sqrt2
$$
with $\Phi^+=(|00\rangle+|11\rangle)/\sqrt2$, $\Psi^+=(|01\rangle+|10\rangle)/\sqrt2$. Trace out the remaining amplitudes and average over any common unrecorded endpoint law. Put $c+is=\mathbb E\langle l,Sh\rangle$ from here on. In this Bell basis the density is $\tfrac12\left(\begin{smallmatrix}1&c-is\\c+is&1\end{smallmatrix}\right)$. Applying a Hadamard on each side leaves support on $00,11$ with diagonal $(1\pm c)/2$ and off-diagonal $is/2$ at row $00$. Partial transpose therefore has eigenvalues
$$
 (1+c)/2,\quad(1-c)/2,\quad |s|/2,\quad -|s|/2.
$$
The decoded negativity (sum of absolute negative eigenvalues) is exactly $|s|/2$. A separable density stays positive under partial transpose by applying transpose to each product term. Thus $s\ne0$ proves entanglement of the original partition, since the decoding and discard are local to the amplitude side.

## A fixed witness without knowing the endpoint

Measure $X_c,Z_c$ on the clock side and $D_\pm=(9999 S\pm200 M)/10001$ on the amplitude side. These are Hermitian contractions because $S$ anticommutes with $M$ globally and $9999^2+200^2=10001^2$. The CHSH combination is
$$
 \langle X_c\otimes(D_++D_-)+Z_c\otimes(D_+-D_-)\rangle
 =2(9999+200s)/10001 .
$$
For product states the scalar expression $x(u+v)+z(u-v)$ is at most $|u+v|+|u-v|\le2$ for local means in $[-1,1]$. Mixtures preserve this bound. Dephasing the clock allocations leaves $s$ as the joint $Z_c M$ correlation but removes $X_c S$, giving a separable control. Measuring only $Z_c M$ cannot exclude that control without a separate guarantee of exchange coherence.

## Why the signal stays positive

In the mixed-root argument of [Clock jitter](CLOCK_JITTER.md) the perturbation is now
$$
 Q=36e^{-6\alpha}\sum_i w_i Z_i(I+dZ_i)^{-1},\qquad (w_A,w_B)=(4/5,1/5).
$$
Each $Z_i$ has the individual concentration and uniform second-power estimates in [Clock swap](CLOCK_SWAP.md). The inverse error in norm on a bare branch is at most $d\sum_i w_i\|Z_i^2\psi\|$ before the prefactor. Likewise the bound relative to the ladder weight holds by summing the two bounds. The limiting phase difference thus uses contrast $3/5$.
$$
 \Delta(\alpha)=\frac9{20}\int_0^\alpha\frac{e^{-4u}}{\sqrt{1+e^{2u}/6}}\,du,\qquad
 s=\mathbb E\sin\Delta+o(1).
$$
For any endpoint distribution on $[0.05,0.20]$, $\Delta$ lies between $(9/20)(0.05-2(0.05)^2)/1.1$ and $9/80$, by the bounds in the exchange note. Thus $\sin\Delta\ge\Delta-\Delta^3/6>0.018$ with a uniform positive margin. For all sufficiently large populations the decoded negativity exceeds 0.009 and the fixed CHSH value exceeds 2.0003. No finite onset population is certified.

## Boundaries and checks

The sector swap conserves total charge while changing the individual charges. It must be an allowed joint operation on the two rotors. Under individual-charge superselection the coherent test is unavailable. The two sides are mathematical subsystems, with no spacelike separation claim. Direct clock–matter interaction is present, so the calculation cannot certify quantum mediation by gravity. Log volume is still the evolution parameter. This replaces a difference of coupling constants with a charge preparation and a symmetric pairing rule. It does not derive spontaneous pairing.

Eight Lean checks cover scalar algebra and bounds. The operator proof and late limit remain analytical. The Python diagnostic tests 672 complex overlaps with dephased controls. It also evolves the distinct inverse terms on two truncated ladders at four populations, with continuous asymptotic scaling rather than rounding the charge. Its mixed result averages four equally weighted endpoints. All claims of uniformity over endpoint distributions come from the argument above.

[Free rotors](CLOCK_ROTOR.md) remove the wedge term and classify multipartite matter entanglement under a common volume constraint.
