# SPDX-License-Identifier: 0BSD
"""Exact control for Bridges/DoubleReading.lean. Lengths are whole tenths of a millimetre.

It runs the reading rule on every pattern of measurements on a grid, without using the theorem,
measures the worst error and the number of readings, and checks that two readings can't do better.
"""
import itertools

EPS = 2
FAR = 9


def rule(read, eps=EPS):
    """Twice the reported value, and how many readings were used."""
    if not isinstance(eps, int) or eps < 0:
        raise ValueError("the tolerance is a whole number of tenths, at least zero")
    a, b = read(0), read(1)
    if abs(a - b) <= 2 * eps:
        return a + b, 2
    return 2 * sorted((a, b, read(2)))[1], 3


def main():
    values = range(-FAR, FAR + 1)
    worst = {2: 0, 3: 0}
    chosen = 0
    most = {0: 0, 1: 0}
    # The true diameter is taken as the origin.
    for reads in itertools.product(values, repeat=3):
        twice, used = rule(lambda t: reads[t])
        wrong = sum(abs(r) > EPS for r in reads[:used])
        if wrong > 1:
            continue
        worst[used] = max(worst[used], abs(twice))
        most[wrong] = max(most[wrong], used)
        if used == 3:
            a, b, c = reads
            near = min(abs(a - c), abs(b - c))
            chosen = max([chosen] + [abs(r) for r in (a, b) if abs(r - c) == near])
    assert worst[2] == 2 * (2 * EPS) and worst[3] == 2 * EPS, worst
    assert most == {0: 2, 1: 3}, most
    assert chosen == 3 * EPS, chosen
    print("Two who agree: off by at most two tolerances; the middle of three: by at most one")
    print("No mistake: two readings; one mistake: at most three; a third who only picks: off by three")

    # Two readings at the edge of agreement leave true values four tolerances apart when one of them
    # may be a mistake. So any promise below two tolerances takes a third, even if all is well.
    for a, b in itertools.product(values, repeat=2):
        ok = [x for x in range(-3 * FAR, 3 * FAR + 1) if min(abs(a - x), abs(b - x)) <= EPS]
        assert max(ok) - min(ok) == abs(a - b) + 2 * EPS
        if abs(a - b) <= 2 * EPS:
            assert max(ok) - min(ok) <= 2 * (2 * EPS)
    print("Readings one tolerance above and below leave the truth open by two tolerances each way")

    # The example: five lesions within 2 mm; 26, 18 and 22 mm for a lesion of 20 mm.
    assert (2 * 5 + 1, 3 * 5) == (11, 15)
    assert rule(lambda t: (260, 180, 220)[t], 20) == (2 * 220, 3)
    assert abs(260 - 220) == abs(180 - 220)
    for bad in (-1, 0.5):
        try:
            rule(lambda t: 0, bad)
        except ValueError:
            continue
        raise AssertionError("bad input accepted")
    print("The example holds, and input outside the hypotheses is refused")


if __name__ == "__main__":
    main()
