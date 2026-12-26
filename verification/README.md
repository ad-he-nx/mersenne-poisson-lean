# Finite calculations

Run all three commands from this directory using Python 3.10 or later with assertions enabled.

```sh
python3 check_mersenne.py
python3 verify.py --check
python3 independent.py
```

- [check_mersenne.py](check_mersenne.py) checks the first interval in Theorem 1, the bound $1/2304$ in Theorem 2 and examples of the equality of the two counts in Proposition 3.
- [verify.py](verify.py) reconstructs [certificate.txt](certificate.txt) using rational interval arithmetic and a cyclic bit sieve. Without `--check` it prints the certificate.
- [independent.py](independent.py) checks the same quantities by a different series for the logarithm and a segmented sieve of ordinary integers.

## Certificate format

Each of the first nine lines gives a name and a pair of integers. Divide both integers by $10^{10}$ to obtain the lower and upper bounds.

| Name | Quantity |
|---|---|
| `six` | $(1-5\log(6/5))/162$ in equation (2) |
| `three` | The Poisson tail in equation (1) |
| `cap2` through `cap8` | $T_r$ for $2\le r\le 8$ in Proposition 2 |

Each `wheel` line gives $z,Q,K^*(z),t,c$ from Section 7, then the frequencies of successive gap sizes $2,4,\ldots,2(K^*(z)+1)$ in one period of the integers coprime to $2Q$. The last frequency is $h$ in the table. The frequencies sum to $\varphi(Q)$. Weighted by the corresponding half-gap sizes, they sum to $Q$.
