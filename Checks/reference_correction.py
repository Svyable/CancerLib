# SPDX-License-Identifier: 0BSD
"""Synthetic exact minimum-edit oracle; not a clinical dataset."""
pairs = checks = interval_checks = marginal_checks = 0
for n in range(10):
    full = (1 << n) - 1
    for p in range(n + 1):
        pos = (1 << p) - 1
        neg = full ^ pos
        for a in range(full + 1):
            m, r = (a & neg).bit_count(), a.bit_count()
            best = {}
            for b in range(full + 1):
                x, y = (b & neg).bit_count(), (b & pos).bit_count()
                key, cost = (x, y), (a ^ b).bit_count()
                pairs += 1
                best[key] = min(best.get(key, n + 1), cost)
            for x in range(n - p + 1):
                for y in range(p + 1):
                    t = x + y
                    required = abs(x - m) + abs(y - (r - m))
                    checks += 1
                    if best[x, y] != required:
                        raise SystemExit(("minimum edit", n, p, a, x, y))
                    for k in range(n + 1):
                        linear = abs(t - r) <= k and 2*x + r <= t + 2*m + k and t + 2*m <= 2*x + r + k
                        interval_checks += 1
                        if (required <= k) != linear:
                            raise SystemExit(("interval", n, p, a, x, y, k))
                for k in range(n + 1):
                    feasible = any(best[x, y] <= k for y in range(p + 1))
                    expected = max(0, m-k) <= x <= min(n-p, m+k)
                    marginal_checks += 1
                    if feasible != expected:
                        raise SystemExit(("marginal", n, p, a, x, k))
print(f"Reference correction: {pairs} synthetic pairs, {checks} minimum-count checks, {interval_checks} linear interval checks, {marginal_checks} marginal checks")
