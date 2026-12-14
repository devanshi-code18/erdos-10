# E_2 inside the class (2^32 - 1) | n, n < 2^63 (CHECKED: fclass and fclass_b identical)

fclass: excludes candidates m with gcd(m, 2^32-1) > 1 (then a Fermat prime divides n - m), MR 7 bases.
fclass_b: scans all 1,954 weight-<=2 candidates per n, BPSW, plain 128-bit arithmetic. Both validated against the
full search below 2^47 (8 members) and fclass against all 4,378 members with 65535 | n in [2^40, 2^46).

Members: 224856; all b°(n) = 3 (weight-3 witness prime for each; 300 random members rechecked with GMP:
no weight-<=2 prime); min s_2(n-1) = 31, so every N = n+1 needs exactly 4. No member needs 4 at odd n or 5 at n+1.

| k | members in [2^k,2^(k+1)) | model prediction (blind for k >= 47, commit bb74411) | min r_3 (sample) | median r_3 |
|---|---|---|---|---|
| 42 | 1 | 0.4701 |  |  |
| 44 | 1 | 1.177 |  |  |
| 46 | 6 | 3.784 |  |  |
| 47 | 13 | 7.632 | 1033 | 1092 |
| 48 | 10 | 12.46 | 1054 | 1137 |
| 49 | 28 | 25.38 | 1040 | 1175 |
| 50 | 55 | 50.32 | 1123 | 1218 |
| 51 | 85 | 96.99 | 1170 | 1270 |
| 52 | 170 | 169.3 | 1215 | 1326 |
| 53 | 311 | 326.9 | 1199 | 1376 |
| 54 | 634 | 596.5 | 1224 | 1445 |
| 55 | 1197 | 1154.0 | 1350 | 1495 |
| 56 | 2189 | 2501.0 | 1354 | 1558 |
| 57 | 4091 | 4617.0 | 1371 | 1584 |
| 58 | 8137 | 8358.0 | 1375 | 1638 |
| 59 | 15286 | 15160.0 | 1443 | 1689 |
| 60 | 29375 | 29120.0 | 1531 | 1754 |
| 61 | 56332 | 52960.0 | 1612 | 1810 |
| 62 | 106935 | 121600.0 | 1590 | 1894 |

# E_2 inside the class 65535 | n, n < 2^52 (CHECKED: fclass and fclass_b identical on [2^46, 2^52); below 2^46 from the full search)

Members in [2^46, 2^52): 121398; all b°(n) = 3; min s_2(n-1) = 15; so every n+1 needs exactly 4.

| k | members in [2^k,2^(k+1)) | model prediction (blind for k >= 47, commit bb74411) | min r_3 (sample) | median r_3 |
|---|---|---|---|---|
| 40 | 115 | 124 |  |  |
| 41 | 221 | 186 |  |  |
| 42 | 368 | 383 |  |  |
| 43 | 612 | 606 |  |  |
| 44 | 1090 | 1236 |  |  |
| 45 | 1972 | 2108 |  |  |
| 46 | 3563 | 3263 | 938 | 1020 |
| 47 | 6522 | 6185 | 940 | 1063 |
| 48 | 11678 | 12740 | 1009 | 1113 |
| 49 | 18947 | 19480 | 1052 | 1167 |
| 50 | 30379 | 28670 | 1104 | 1210 |
| 51 | 50309 | 51160 | 1158 | 1257 |
