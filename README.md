# Period seventy of the signed two-color partition series with parameter five

## Original statement

Let $G_5(q)=\sum_{n\ge0}G(5,n)q^n=\sum_{n\ge0}q^{2n+1}\frac{(-q^{2n+10},q^{2n+2};q^2)_\infty}{(q^{2n+1},-q^{2n+1};q^2)_\infty}$. Then $G(5,n+70)=G(5,n)$ for every $n\ge0$, whereas $2N_5=2\operatorname{lcm}(1,3,5,7)=210$. Hence the period $2N_k$ of Theorem 2 is not always the least period.

## Source or original work

George E. Andrews and Mohamed El Bachraoui, Periodicity of two-color partitions and their limits, arXiv version 1, Section 6, Remark 1.

## Definitions and assumptions

$(a;q)_\infty=\prod_{j\ge0}(1-aq^j)$ and $(a,b;q)_\infty=(a;q)_\infty(b;q)_\infty$, expanded as formal power series in $q$ with integer coefficients. For $k\ge2$, $N_k=\operatorname{lcm}(1,3,5,\dots,2k-3)$. An integer sequence $a(n)$ has period $T$ when $a(n+T)=a(n)$ for all $n\ge0$.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Section 6, further questions and conjectures

https://arxiv.org/pdf/2612.08279v1

Paper 6b29fa7f003f8976b91607db / 6 / s6

SHA-256: da6f4959cb90528273c8c34a91666739f3d8e220023beaaba681b9da8a6f870a

Page 12, Section 6, Remark 1

Remark 1. The period 2N_k in Theorem 2 need not be the least period. For example, when k = 5, the coefficients of G_5(q) have period 70, whereas 2N_5 = 210. We do not consider the least-period problem here.
