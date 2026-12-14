# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Askey–Wilson polynomials from Jackson derivatives of the continuous dual Hahn generating series

## Original statement

    Does the following identity hold for the continuous dual Hahn polynomials $\psi_i(x\mid a,b,c,q)$ in every case specified below?
    
    $$
    D_{q,t}^{n}\left(\sum_{i\ge0}\frac{t^i}{(q)_i}\psi_i(x\mid a,b,c,q)\right)=\frac{(1-q)^nAW_n(x\mid a,b,c,t,q)}{(at,bt,ct)_n}\sum_{i\ge0}\frac{t^i}{(q)_i}\psi_i(x\mid a,b,c,q).
    $$
    
    The fourth parameter of the Askey–Wilson polynomial $AW_n$ is the generating variable $t$.

## Source or original work

    Paweł J. Szabłowski, On Peculiar Properties of Generating Functions of Some Orthogonal Polynomials, second arXiv version, 2012, Section Three, Conjecture One, page seven.

## Definitions and assumptions

    Take real $a,b,c,q,x,t$ and $n\in\mathbb N$ with $-1<q<1$, $|x|\le1$ and $|t|<1$.
    
    Use the finite products defined in the paper.
    $$
    (z;q)_m=\prod_{j=0}^{m-1}(1-zq^j),\qquad (z_1,\ldots,z_r)_m=\prod_{h=1}^r(z_h;q)_m,\qquad (q)_m=(q;q)_m.
    $$
    The polynomial $\psi_k$ is defined by equation (1.5), with $\psi_{-1}=0$, $\psi_0=1$ and the backward term at $k=0$ set to zero.
    $$
    \begin{aligned}
    \psi_{k+1}(x\mid a,b,c,q)&=(2x-d_k)\psi_k(x\mid a,b,c,q)
     -(1-q^k)f_{k-1}\psi_{k-1}(x\mid a,b,c,q),\\
    d_k&=(a+b+c)q^k+abc\,q^{k-1}(1-q^k-q^{k+1}) \qquad (k\ge1),\\
    d_0&=a+b+c-abc,\qquad f_k=(1-abq^k)(1-acq^k)(1-bcq^k)\qquad(k\ge0).
    \end{aligned}
    $$
    The value of $d_0$ is the cancellation of the displayed coefficient at index zero, including its removable value at $q=0$.
    
    Use the Askey–Wilson normalization in equation (1.6).
    $$
    AW_n(x\mid a,b,c,d,q)=
    \sum_{i=0}^n
    \begin{bmatrix}n\\i\end{bmatrix}_q
    (-a)^{n-i}q^{\binom{n-i}{2}}
    \frac{(bcq^i,bdq^i,cdq^i)_{n-i}}{(abcdq^{n+i-1})_{n-i}}
    \psi_i(x\mid b,c,d,q).
    $$
    Here $\begin{bmatrix}n\\ i\end{bmatrix}_q=[n]_q!/([i]_q![n-i]_q!)$, $[m]_q!=\prod_{k=1}^m [k]_q$ and $[k]_q=1+q+\cdots+q^{k-1}$ for $k\ge1$. An empty product equals one, including the connection denominator at $n=i=0$. Require $(at,bt,ct)_n\ne0$ and, with $d=t$, require every connection denominator $(abctq^{n+i-1})_{n-i}$ for $0\le i\le n$ to be nonzero.
    
    Let $F(u)=\sum_{i\ge0}u^i\psi_i(x\mid a,b,c,q)/(q)_i$. Require absolute convergence of this series at each argument used through order $n$.
    $$
    \sum_{i\ge0}\left|\frac{(q^jt)^i}{(q)_i}\psi_i(x\mid a,b,c,q)\right|<\infty
    \qquad (j=0,\ldots,n).
    $$
    For $u\ne0$, use the Jackson operator of Remark 3 and its $n$-fold iterate, with $D_q^0F=F$.
    $$
    (D_q f)(u)=\frac{f(qu)-f(u)}{u(q-1)},\qquad
    D_{q,t}^{\,n}F(t)=(D_q^{\,n}F)(t).
    $$
    At zero, equation (3.1) gives the power-series value of each iterate.
    $$
    (D_q^{\,n}F)(0)=\frac{\psi_n(x\mid a,b,c,q)}{(1-q)^n}.
    $$
    Remark 4 treats the separately rescaled classical limit at $q=1$.
