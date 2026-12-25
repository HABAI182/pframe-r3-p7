# Exact 3-point certificates for three open rows of the BGMPV (2019) p-frame energy table

All numbers are copied from `phase1_baseline.json`, `phase2_exactness.json`, `phase3_verified.json` and the certificates `cert_*.json`
(script: `src/make_report.py`). "Verified" means accepted by `src/verify_exact_cert.py`, a Python/FLINT program that uses exact rational
arithmetic and Arb balls. It is computer-assisted evidence that depends on that program; the machine-checked Lean status is reported
separately in `step2_lean_report.md`.

## Claim

For a probability measure mu on S^(m-1), I_p(mu) = double integral of |<x,y>|^p. The certificates give I_p(mu) >= E* for every mu, with
equality for the listed two-orbit configuration. For unit x, y, z,

    (|<x,y>|^p + |<y,z>|^p + |<x,z>|^p)/3 = E* + K_z(x,y) + K_x(y,z) + K_y(z,x) + s(x,y,z),
    K_z(x,y) = sum_{k<=K} phi_k(|<x,z>|)^T A_k phi_k(|<y,z>|) Q_k,   A_k >= 0,   s >= 0,

where Q_k is the zonal (Gegenbauer) kernel of z-perp = R^(m-1) and phi_k,i(a) = a^(k mod 2) T_i(2a-1), i <= 8. Integrating against mu^3
gives the bound. Uniqueness of the minimizer is not claimed.

## Summary

| case | field | E* exact | E* | K | splits | leaves (out/contact/plain/mult) | contacts | seconds | verified |
|---|---|---|---|---|---|---|---|---|---|
| m7_p5 | Q(sqrt3) | (36+16*sqrt(3))/2079 | 0.030645893660944 | 6 | 2733 | 3559/90/13597/2125 | 29 | 38.5 | True |
| m6_p5 | Q(sqrt6) | (7661+2538*sqrt(6))/326628 | 0.042488105634495 | 7 | 3317 | 5836/118/13474/4031 | 30 | 60.6 | True |
| m3_p7 | Q(a), 45a^4-30a^2+1=0, a=sqrt((5+2sqrt5)/15) | coefficients below | 0.124867143799450 | 7 | 4405 | 7895/154/18813/4213 | 24 | 74.9 | True |

## m7_p5: R^7, p=5, E7 roots (63 lines) + E7* minimal vectors (28 lines)

- Field: Q(sqrt3). E* coefficients in the power basis: ['4/231', '16/2079'].
- Total orbit weights (power-basis coefficients, first orbit then second): ['7/11', '2/33'] and ['4/11', '-2/33']; numerically 0.741336412580 and 0.258663587420.
- Two-point LP comparison: 2-point LP m7 p5 L 0.030603821 target 0.030645894 gap 4.21e-05.
- Slack polynomial: degree 14 per variable, 1851 monomials. Failures: 0. Certificate: 108565 bytes. Maximum B&B depth: 18.

| k | size | kernel dim | rank | min LDL^T pivot of the reduced block |
|---|---|---|---|---|
| 0 | 9 | 2 | 7 | 4.296e-07 |
| 1 | 9 | 0 | 9 | 1.175e-06 |
| 2 | 9 | 0 | 9 | 2.963e-07 |
| 3 | 9 | 0 | 9 | 5.664e-06 |
| 4 | 9 | 1 | 8 | 2.058e-07 |
| 5 | 9 | 1 | 8 | 5.862e-07 |
| 6 | 9 | 3 | 6 | 1.727e-07 |

Contacts (|inner products|, sign sector, type, certified box half-width 2^-e). A contact with a zero coordinate lies in both sectors.

| contact | sector | type | e |
|---|---|---|---|
| [0.0, 0.0, 0.0] | -1 | interior | 12 |
| [0.0, 0.0, 0.333333] | -1 | interior | 11 |
| [0.0, 0.0, 0.5] | -1 | interior | 9 |
| [0.0, 0.0, 0.57735] | -1 | interior | 13 |
| [0.0, 0.0, 1.0] | -1 | coplanar | 17 |
| [0.0, 0.333333, 0.57735] | -1 | interior | 9 |
| [0.0, 0.5, 0.5] | -1 | interior | 9 |
| [0.0, 0.5, 0.57735] | -1 | interior | 9 |
| [0.0, 0.57735, 0.57735] | -1 | interior | 10 |
| [0.333333, 0.333333, 0.333333] | -1 | interior | 10 |
| [0.333333, 0.57735, 0.57735] | -1 | coplanar | 16 |
| [0.5, 0.5, 0.5] | -1 | coplanar | 12 |
| [0.0, 0.0, 0.0] | +1 | interior | 12 |
| [0.0, 0.0, 0.333333] | +1 | interior | 10 |
| [0.0, 0.0, 0.5] | +1 | interior | 12 |
| [0.0, 0.0, 0.57735] | +1 | interior | 8 |
| [0.0, 0.0, 1.0] | +1 | coplanar | 16 |
| [0.0, 0.333333, 0.57735] | +1 | interior | 11 |
| [0.0, 0.5, 0.5] | +1 | interior | 9 |
| [0.0, 0.5, 0.57735] | +1 | interior | 9 |
| [0.0, 0.57735, 0.57735] | +1 | interior | 13 |
| [0.333333, 0.333333, 0.333333] | +1 | interior | 7 |
| [0.333333, 0.333333, 1.0] | +1 | coplanar | 12 |
| [0.333333, 0.57735, 0.57735] | +1 | interior | 9 |
| [0.5, 0.5, 0.5] | +1 | interior | 8 |
| [0.5, 0.5, 1.0] | +1 | coplanar | 13 |
| [0.5, 0.57735, 0.57735] | +1 | interior | 9 |
| [0.57735, 0.57735, 1.0] | +1 | coplanar | 13 |
| [1.0, 1.0, 1.0] | +1 | coincident | 14 |

## m6_p5: R^6, p=5, E6 roots (36 lines) + E6* minimal vectors (27 lines)

- Field: Q(sqrt6). E* coefficients in the power basis: ['7661/326628', '141/18146'].
- Total orbit weights (power-basis coefficients, first orbit then second): ['5107/9073', '189/9073'] and ['3966/9073', '-189/9073']; numerically 0.613904283190 and 0.386095716810.
- Two-point LP comparison: 2-point LP m6 p5 L 0.042402449 target 0.042488106 gap 8.57e-05.
- Slack polynomial: degree 16 per variable, 2650 monomials. Failures: 0. Certificate: 88867 bytes. Maximum B&B depth: 19.

| k | size | kernel dim | rank | min LDL^T pivot of the reduced block |
|---|---|---|---|---|
| 0 | 9 | 2 | 7 | 1.445e-07 |
| 1 | 9 | 0 | 9 | 3.970e-07 |
| 2 | 9 | 0 | 9 | 2.622e-07 |
| 3 | 9 | 0 | 9 | 1.578e-06 |
| 4 | 9 | 2 | 7 | 1.305e-07 |
| 5 | 9 | 1 | 8 | 4.554e-07 |
| 6 | 9 | 3 | 6 | 1.922e-07 |
| 7 | 9 | 0 | 9 | 8.197e-07 |

Contacts (|inner products|, sign sector, type, certified box half-width 2^-e). A contact with a zero coordinate lies in both sectors.

| contact | sector | type | e |
|---|---|---|---|
| [0.0, 0.0, 0.0] | -1 | interior | 7 |
| [0.0, 0.0, 0.25] | -1 | interior | 7 |
| [0.0, 0.0, 0.5] | -1 | interior | 10 |
| [0.0, 0.0, 0.612372] | -1 | interior | 11 |
| [0.0, 0.0, 1.0] | -1 | coplanar | 9 |
| [0.0, 0.25, 0.612372] | -1 | interior | 9 |
| [0.0, 0.5, 0.5] | -1 | interior | 11 |
| [0.0, 0.5, 0.612372] | -1 | interior | 10 |
| [0.0, 0.612372, 0.612372] | -1 | interior | 14 |
| [0.25, 0.25, 0.5] | -1 | interior | 13 |
| [0.25, 0.612372, 0.612372] | -1 | coplanar | 15 |
| [0.5, 0.5, 0.5] | -1 | coplanar | 18 |
| [0.0, 0.0, 0.0] | +1 | interior | 8 |
| [0.0, 0.0, 0.25] | +1 | interior | 10 |
| [0.0, 0.0, 0.5] | +1 | interior | 10 |
| [0.0, 0.0, 0.612372] | +1 | interior | 11 |
| [0.0, 0.0, 1.0] | +1 | coplanar | 16 |
| [0.0, 0.25, 0.612372] | +1 | interior | 8 |
| [0.0, 0.5, 0.5] | +1 | interior | 10 |
| [0.0, 0.5, 0.612372] | +1 | interior | 12 |
| [0.0, 0.612372, 0.612372] | +1 | interior | 10 |
| [0.25, 0.25, 0.25] | +1 | interior | 7 |
| [0.25, 0.25, 1.0] | +1 | coplanar | 13 |
| [0.25, 0.5, 0.5] | +1 | interior | 11 |
| [0.25, 0.612372, 0.612372] | +1 | interior | 10 |
| [0.5, 0.5, 0.5] | +1 | interior | 9 |
| [0.5, 0.5, 1.0] | +1 | coplanar | 12 |
| [0.5, 0.612372, 0.612372] | +1 | interior | 11 |
| [0.612372, 0.612372, 1.0] | +1 | coplanar | 13 |
| [1.0, 1.0, 1.0] | +1 | coincident | 7 |

## m3_p7: R^3, p=7, icosahedron (6 lines) + dodecahedron (10 lines)

- Field: Q(a), 45a^4-30a^2+1=0, a=sqrt((5+2sqrt5)/15). E* coefficients in the power basis: ['-162950051766899/98874621984027660', '-55977839235063/3295820732800922', '807564144277293/6591641465601844', '411466298097915/3295820732800922'].
- Total orbit weights (power-basis coefficients, first orbit then second): ['-4044118226055725/6591641465601844', '34887949365881205/6591641465601844', '10715407207933725/6591641465601844', '-55990072102870125/6591641465601844'] and ['10635759691657569/6591641465601844', '-34887949365881205/6591641465601844', '-10715407207933725/6591641465601844', '55990072102870125/6591641465601844']; numerically 0.356537517661 and 0.643462482339.
- Two-point LP comparison: 2-point LP m3 p7 L 0.124840575 target 0.124867144 gap 2.66e-05.
- Slack polynomial: degree 16 per variable, 2654 monomials. Failures: 0. Certificate: 1030967 bytes. Maximum B&B depth: 16.

| k | size | kernel dim | rank | min LDL^T pivot of the reduced block |
|---|---|---|---|---|
| 0 | 9 | 2 | 7 | 2.276e-07 |
| 1 | 9 | 0 | 9 | 3.707e-07 |
| 2 | 9 | 0 | 9 | 3.298e-07 |
| 3 | 9 | 1 | 8 | 4.020e-07 |
| 4 | 9 | 0 | 9 | 3.342e-07 |
| 5 | 9 | 1 | 8 | 4.330e-07 |
| 6 | 9 | 1 | 8 | 3.828e-07 |
| 7 | 9 | 0 | 9 | 6.166e-07 |

Contacts (|inner products|, sign sector, type, certified box half-width 2^-e). A contact with a zero coordinate lies in both sectors.

| contact | sector | type | e |
|---|---|---|---|
| [0.187592, 0.187592, 0.447214] | -1 | interior | 9 |
| [0.187592, 0.187592, 0.745356] | -1 | interior | 9 |
| [0.187592, 0.333333, 0.794654] | -1 | interior | 11 |
| [0.187592, 0.447214, 0.794654] | -1 | coplanar | 14 |
| [0.333333, 0.333333, 0.333333] | -1 | interior | 8 |
| [0.333333, 0.333333, 0.745356] | -1 | interior | 11 |
| [0.447214, 0.447214, 0.447214] | -1 | interior | 9 |
| [0.187592, 0.187592, 0.333333] | +1 | interior | 8 |
| [0.187592, 0.187592, 1.0] | +1 | coplanar | 9 |
| [0.187592, 0.333333, 0.794654] | +1 | interior | 9 |
| [0.187592, 0.447214, 0.794654] | +1 | interior | 11 |
| [0.187592, 0.745356, 0.794654] | +1 | coplanar | 14 |
| [0.333333, 0.333333, 0.333333] | +1 | interior | 9 |
| [0.333333, 0.333333, 0.745356] | +1 | interior | 10 |
| [0.333333, 0.333333, 1.0] | +1 | coplanar | 10 |
| [0.333333, 0.745356, 0.745356] | +1 | interior | 11 |
| [0.333333, 0.794654, 0.794654] | +1 | interior | 11 |
| [0.447214, 0.447214, 0.447214] | +1 | interior | 8 |
| [0.447214, 0.447214, 1.0] | +1 | coplanar | 12 |
| [0.447214, 0.794654, 0.794654] | +1 | interior | 12 |
| [0.745356, 0.745356, 1.0] | +1 | coplanar | 12 |
| [0.745356, 0.794654, 0.794654] | +1 | interior | 10 |
| [0.794654, 0.794654, 1.0] | +1 | coplanar | 10 |
| [1.0, 1.0, 1.0] | +1 | coincident | 9 |

## Negative controls

| control | m3_p7 | m6_p5 | m7_p5 |
|---|---|---|---|
| rejects L + 1e-30 | rejected | rejected | rejected |
| rejects weight + 1e-30 | rejected | rejected | rejected |
| rejects block entry + 1e-30 (contact equality) | rejected | rejected | rejected |
| rejects indefinite block | rejected | rejected | rejected |

12 of 12 tampered certificates were rejected. Cross-check of the slack polynomial against raw vectors (300 random triples): maximum discrepancy m=3: 6.3e-16, m=6: 3.7e-16, m=7: 6.1e-16.

## Other exponents

The following are floating-point feasibility results only, not proofs: m3_p6.5, m3_p7.5, m3_p7.9, m7_p4.5, m7_p5.5, m6_p4.5, m6_p5.5.

## Discrepancy with the Step 1 brief

The floating-point starting gaps were larger than the brief stated for two cases (reproduced / claimed): m7_p5: 4.13e-06 / 6.8e-07, m6_p5: 2.72e-05 / 8.3e-07, m3_p7: 3.79e-08 / 3.8e-08. These gaps concern the pre-rounding kernels only; the exact certificates have zero gap.
