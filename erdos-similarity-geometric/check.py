#!/usr/bin/env python3
"""Numeric / simulation checks for family 084
"The geometric case of the Erdos similarity conjecture" (OpenAI, 5 Oct 2026).

Everything is exact rational arithmetic (fractions.Fraction) except the
Monte Carlo frequencies.  Tables are sampled lazily (a table entry is drawn
the first time it is read), which is the same law as drawing the whole table.

Run:  python3 check.py
"""
import math
import random
from fractions import Fraction as F

rng = random.Random(84)
VIOL = []


def report(name, ok, detail=""):
    print(("PASS " if ok else "FAIL ") + name + (" :: " + detail if detail else ""))
    if not ok:
        VIOL.append(name)


# ----------------------------------------------------------------------------
# Section 2: the global sum (eq:global-measure)
# ----------------------------------------------------------------------------
def check_global():
    # sum_k 4^{-|k|} max(1,2^k) = 1/3 + 1 + 1 = 7/3 ; 12/64 * 7/3 = 7/16
    s = sum(F(1, 4 ** abs(k)) * max(1, F(2) ** k) for k in range(-60, 61))
    report("global sum -> 7/3", abs(s - F(7, 3)) < F(1, 10 ** 15), str(float(s)))
    report("12/64 * 7/3 = 7/16 < 1", F(12, 64) * F(7, 3) == F(7, 16))
    # s = 2^k t normalisation, both signs
    ok = True
    for _ in range(2000):
        s_ = F(rng.randint(1, 10 ** 6), rng.randint(1, 10 ** 6))
        k = math.floor(math.log2(s_))
        while F(2) ** k > s_:
            k -= 1
        while F(2) ** (k + 1) <= s_:
            k += 1
        t = s_ / F(2) ** k
        ok &= (1 <= t < 2)
    report("s = 2^k t with t in [1,2)", ok)


# ----------------------------------------------------------------------------
# Section 3: construction
# ----------------------------------------------------------------------------
class Construction:
    def __init__(self, q, M, d, g, r0):
        self.q, self.M, self.d, self.g, self.r0 = q, M, d, g, r0
        self.c = F(4) / (1 - q)
        # lengths
        r = {1: r0}
        sig = {1: M * r0 + (M - 1) * g}
        for h in range(2, d + 1):
            r[h] = max(r0, g + sig[h - 1])
            sig[h] = M * (r[h] + g + sig[h - 1]) + (M - 1) * g
        self.r, self.sig = r, sig
        n0 = 1
        while 2 * q ** n0 > F(1, 4):
            n0 += 1
        self.n0 = n0
        # preorder edges; a vertex is a tuple path, height = d - len(path)
        self.edges = []
        self._pre(())
        nxt = n0
        self.win = {}
        for e in self.edges:
            h = d - len(e[0])
            self.win[e] = (nxt, nxt + r[h] - 1)
            nxt = nxt + r[h] + g
        self.K = len(self.edges)
        self.pos = {e: j for j, e in enumerate(self.edges)}
        self._N = {}
        # b_e^* : largest endpoint among W_e and windows in subtree at child
        self.bstar = {}
        for e in self.edges:
            child = e[0] + (e[1],)
            m = self.win[e][1]
            for f in self.edges:
                if f[0][:len(child)] == child:
                    m = max(m, self.win[f][1])
            self.bstar[e] = m

    def _pre(self, P):
        if len(P) == self.d:
            return
        for i in range(1, self.M + 1):
            self.edges.append((P, i))
            self._pre(P + (i,))

    def height(self, P):
        return self.d - len(P)

    def N(self, b):
        if b not in self._N:
            target = self.c / self.q ** b
            n = 1
            while n < target:
                n *= 2
            self._N[b] = n
        return self._N[b]

    def J(self, b, z):
        N = self.N(b)
        fr = z - math.floor(z)
        return math.floor(N * fr)

    def stable(self, x):
        for j, e in enumerate(self.edges):
            if j == 0:
                continue
            bp = self.win[self.edges[j - 1]][1]
            a = self.win[e][0]
            N = self.N(bp)
            # (x, x+2q^a] cap Gamma_{b'} empty  <=>  floor(N(x+2q^a)) == floor(N x)
            if math.floor(N * (x + 2 * self.q ** a)) != math.floor(N * x):
                return False
        return True


def rand_real(den_bits=400):
    den = 1 << den_bits
    return F(rng.randrange(den) * 2 + 1, den * 2)  # odd numerator: never on a grid we use


def check_grids(C):
    ok1 = ok2 = ok3 = True
    last = C.win[C.edges[-1]][1]
    prev = None
    for b in range(1, last + 1):
        N = C.N(b)
        ok1 &= (C.c / C.q ** b <= N < 2 * C.c / C.q ** b)
        if prev is not None:
            ok2 &= (N % prev == 0)
        prev = N
    for _ in range(300):
        z = rand_real()
        b = rng.randint(1, last)
        b2 = rng.randint(b, last)
        ok3 &= (C.J(b, z) == C.J(b2, z) // (C.N(b2) // C.N(b)))
    report("eq:grid-size  c q^-b <= N_b < 2c q^-b", ok1)
    report("N_b nondecreasing powers of two (divisibility)", ok2)
    report("nesting J_b = floor(J_b' / (N_b'/N_b))", ok3)


def check_windows(C):
    ok = True
    gaps = True
    for j, e in enumerate(C.edges):
        h = C.height(e[0])
        a, b = C.win[e]
        ok &= (C.bstar[e] - a + 1 <= 2 * C.r[h])
        if h >= 2:
            ok &= (C.bstar[e] - a + 1 == C.r[h] + C.g + C.sig[h - 1])
        else:
            ok &= (C.bstar[e] == b)
        if j > 0:
            gaps &= (a == C.win[C.edges[j - 1]][1] + C.g + 1)
    total = C.win[C.edges[-1]][1] - C.win[C.edges[0]][0] + 1
    report("Lemma 3.1 window span <= 2 r_h (every edge)", ok)
    report("gaps exactly g; total span == sigma_d", gaps and total == C.sig[C.d],
           "sigma_d=%d K=%d" % (C.sig[C.d], C.K))
    report("2 q^n0 <= 1/4", 2 * C.q ** C.n0 <= F(1, 4))


def check_stability(C, trials=1500):
    unstable = 0
    ok = True
    tested = 0
    for _ in range(trials):
        x = rand_real()
        if not C.stable(x):
            unstable += 1
            continue
        for _ in range(4):
            e = rng.choice(C.edges)
            j = C.pos[e]
            if j == 0:
                continue
            n = rng.randint(*C.win[e])
            t = rng.choice([F(1), F(2), 1 + rand_real(60)])
            y = x + t * C.q ** n
            for f in C.edges[:j]:
                bf = C.win[f][1]
                tested += 1
                if C.J(bf, y) != C.J(bf, x):
                    ok = False
    bound = 4 * C.K * C.c * C.q ** (C.g + 1)
    report("Lemma 3.2 key preservation at stable centres", ok, "%d key comparisons" % tested)
    freq = unstable / trials
    report("Lemma 3.2 unstable density <= 4Kc q^(g+1)",
           freq <= float(bound) + 3 * math.sqrt(0.25 / trials),
           "empirical %.4f, bound %.4f" % (freq, float(bound)))
    # boundary case: x exactly on a grid point of the predecessor grid, translation to the right
    e = C.edges[1]
    bp = C.win[C.edges[0]][1]
    x = F(3, C.N(bp))
    if C.stable(x):
        n = C.win[e][0]
        report("Lemma 3.2 boundary centre (x on grid) keeps key at t=2",
               C.J(bp, x + 2 * C.q ** n) == C.J(bp, x))
    else:
        report("Lemma 3.2 boundary centre: x on grid unstable for another window (skipped)", True)


def check_separation(C, trials=400):
    ok = True
    for _ in range(trials):
        x = rng.choice([rand_real(), F(rng.randint(0, 50), 64)])
        t = rng.choice([F(1), F(2), 1 + rand_real(60)])
        e = rng.choice(C.edges)
        a, b = C.win[e]
        pts = [x] + [x + t * C.q ** n for n in range(a, b + 1)]
        for bb in (b, C.bstar[e], C.win[C.edges[-1]][1]):
            keys = [C.J(bb, z) for z in pts]
            ok &= (len(set(keys)) == len(keys))
    report("Lemma 3.3 separation (keys of x and x+tq^n distinct, b >= b_e)", ok)


# ----------------------------------------------------------------------------
# Section 4: random routing, lazily sampled tables
# ----------------------------------------------------------------------------
class Outcome:
    def __init__(self, C, p):
        self.C, self.p = C, p
        self.S, self.T = {}, {}

    def sel(self, e, key):
        k = (e, key)
        if k not in self.S:
            self.S[k] = 1 if rng.random() < 0.5 else 0
        return self.S[k]

    def term(self, L, key):
        k = (L, key)
        if k not in self.T:
            self.T[k] = 1 if rng.random() < self.p else 0
        return self.T[k]

    def route(self, z, start=()):
        """returns (leaf, first default vertex or None)"""
        C = self.C
        P = start
        first_default = None
        while len(P) < C.d:
            choice = C.M
            for i in range(1, C.M):
                e = (P, i)
                if self.sel(e, C.J(C.win[e][1], z)) == 1:
                    choice = i
                    break
            if choice == C.M and first_default is None:
                first_default = P
            P = P + (choice,)
        return P, first_default

    def leaf_bit(self, L, z):
        C = self.C
        e = (L[:-1], L[-1])
        return self.term(L, C.J(C.win[e][1], z))

    def inB(self, z):
        L, _ = self.route(z)
        return self.leaf_bit(L, z)

    def Q(self, U, i, z):
        C = self.C
        e = (U, i)
        if self.sel(e, C.J(C.win[e][1], z)) == 0:
            return 0
        L, _ = self.route(z, start=U + (i,))
        return self.leaf_bit(L, z)


def find_stable(C):
    for _ in range(100000):
        x = rand_real()
        if C.stable(x):
            return x
    raise RuntimeError("no stable centre found (g too small)")


def check_routing(C, p, samples=20000):
    x = find_stable(C)
    t = 1 + rand_real(60)
    nodef = 0
    dens = 0
    byh = {}
    impl_ok = True
    z0 = rand_real()
    for _ in range(samples):
        w = Outcome(C, p)
        _, U = w.route(x)
        dens += w.inB(z0)
        if U is None:
            nodef += 1
            continue
        h = C.height(U)
        allfail = True
        for i in range(1, C.M):
            a, b = C.win[(U, i)]
            for n in range(a, b + 1):
                y = x + t * C.q ** n
                qv = w.Q(U, i, y)
                if qv == 1:
                    allfail = False
                    if w.inB(y) != 1:
                        impl_ok = False
        cnt = byh.setdefault(h, [0, 0])
        cnt[0] += 1
        cnt[1] += allfail
    pn = (1 - 2.0 ** (1 - C.M)) ** C.d
    se = math.sqrt(pn * (1 - pn) / samples) + 1e-9
    report("eq (4.3) P(no default) = (1-2^(1-M))^d",
           abs(nodef / samples - pn) < 4 * se, "emp %.4f exact %.4f" % (nodef / samples, pn))
    se = math.sqrt(p * (1 - p) / samples)
    report("Lemma 4.1 P(z in B) = p", abs(dens / samples - p) < 4 * se,
           "emp %.4f p %.2f" % (dens / samples, p))
    report("Lemma 4.2 Q_i(y_n(t))=1 => y_n(t) in B (every sample)", impl_ok)
    for h, (tot, fail) in sorted(byh.items()):
        exact = (1 - p / 2) ** ((C.M - 1) * C.r[h])
        se = math.sqrt(exact * (1 - exact) / tot) + 1e-9
        report("Lemma 4.3 conditional failure prob, first default at height %d" % h,
               abs(fail / tot - exact) < 4 * se,
               "emp %.4f exact %.4f (n=%d, tests=%d)" % (fail / tot, exact, tot, (C.M - 1) * C.r[h]))


# ----------------------------------------------------------------------------
# Section 5: scale representatives
# ----------------------------------------------------------------------------
def check_scales(C, p, outcomes=12, probes=250):
    ok_count = True
    ok_rep = True
    worst = 0.0
    done = 0
    while done < outcomes:
        x = rand_real()
        w = Outcome(C, p)
        U = ()          # root; the counting argument is the same at any vertex
        done += 1
        h = C.height(U)
        r = C.r[h]
        rec = {F(1), F(2)}
        perpair_ok = True
        for i in range(1, C.M):
            e = (U, i)
            a, b = C.win[e]
            N = C.N(C.bstar[e])
            for n in range(a, b + 1):
                qn = C.q ** n
                lo = math.ceil(N * (x + qn))
                hi = math.floor(N * (x + 2 * qn))
                cnt = max(0, hi - lo + 1)
                perpair_ok &= (cnt <= 1 + 2 * C.c * C.q ** (-2 * r))
                for k in range(lo, hi + 1):
                    rec.add((F(k, N) - x) / qn)
        rec = sorted(rec)
        Tset = list(rec) + [(rec[j] + rec[j + 1]) / 2 for j in range(len(rec) - 1)]
        D = 4 + 2 * (C.M - 1) * r * (1 + 2 * C.c * C.q ** (-2 * r))
        ok_count &= perpair_ok and (len(Tset) <= D)
        worst = max(worst, len(Tset) / float(D))

        def vec(t):
            return tuple(w.Q(U, i, x + t * C.q ** n)
                         for i in range(1, C.M)
                         for n in range(C.win[(U, i)][0], C.win[(U, i)][1] + 1))

        import bisect
        for _ in range(probes):
            mode = rng.random()
            if mode < 0.2:
                t = rng.choice(rec)
            else:
                t = 1 + rand_real(70)
            j = bisect.bisect_left(rec, t)
            if j < len(rec) and rec[j] == t:
                rep = t
            else:
                rep = (rec[j - 1] + rec[j]) / 2
            if vec(t) != vec(rep):
                ok_rep = False
    report("eq (5.3)/(5.1) per-pair boundary count and |T| <= D_{M,q}(r)", ok_count,
           "max |T|/D = %.3f" % worst)
    report("Lemma 5.1 test vector at any t equals vector at its representative", ok_rep)


def check_parameters():
    ok = True
    for q in (F(1, 2), F(7, 10), F(9, 10), F(1, 10)):
        for p in (0.5, 0.1, 0.01):
            M = 2
            while p * (M - 1) / 2 <= 2 * math.log(1 / q):
                M += 1
            alpha = p * (M - 1) / 2
            c = 4 / (1 - float(q))
            lq = math.log(1 / float(q))

            def logDe(r):
                # log( D(r) e^{-alpha r} ) computed in logs to avoid overflow
                main = math.log(2 * (M - 1) * r * 2 * c) + 2 * r * lq
                return math.log1p((4 + 2 * (M - 1) * r) / math.exp(min(main, 700))) + main - alpha * r

            # tail is eventually decreasing: derivative of main part is 1/r - (alpha - 2 lq) < 0
            # for r > 1/(alpha - 2 lq); find r_* by scanning past that point
            r = 1
            turn = 1 / (alpha - 2 * lq)
            while not (r > turn + 1 and logDe(r) < math.log(p)):
                r += 1
                if r > 10 ** 7:
                    ok = False
                    break
            # verify on a stretch beyond r_*
            ok &= all(logDe(r + j) < math.log(p) for j in range(0, 2000, 7))
            # smallest d with (1-2^(1-M))^d < p, in logs (d is astronomically large for big M)
            log10_d = math.log10(math.log(1 / p)) + (M - 1) * math.log10(2)
            print("   q=%s p=%s: M=%d alpha=%.3f > 2log(1/q)=%.3f, r_* <= %d, d ~ 10^%.1f"
                  % (q, p, M, alpha, 2 * lq, r, log10_d))
    report("parameter choices in proof of Prop 2.1 exist (M, d, r_*)", ok)
    # (1-p/2)^m <= exp(-p m /2)
    ok = all((1 - p / 2) ** m <= math.exp(-p * m / 2) + 1e-15
             for p in (0.001, 0.3, 0.999) for m in (1, 5, 50))
    report("(1-p/2)^m <= e^{-pm/2}", ok)


def main():
    check_global()
    check_parameters()
    # (q, M, d, g, r0).  The first block uses small g: the stability bound
    # 4Kc q^(g+1) is then >= 1 and (as the script shows) no centre is stable,
    # so only the deterministic grid/window/separation lemmas are exercised.
    small = [
        (F(1, 2), 2, 2, 1, 1),
        (F(7, 10), 2, 3, 1, 1),
        (F(1, 3), 3, 2, 2, 2),
        (F(9, 10), 2, 1, 1, 1),   # degenerate: height-1 tree
        (F(1, 2), 2, 1, 1, 3),
    ]
    # g large enough that 4Kc q^(g+1) < 1, so stable centres exist
    big = [
        (F(1, 2), 2, 2, 9, 1),
        (F(1, 2), 3, 2, 10, 1),
        (F(7, 10), 2, 2, 20, 1),
        (F(1, 3), 3, 2, 6, 2),
        (F(9, 10), 2, 1, 70, 1),
    ]
    for (q, M, d, g, r0) in small + big:
        print("--- q=%s M=%d d=%d g=%d r0=%d ---" % (q, M, d, g, r0))
        C = Construction(q, M, d, g, r0)
        print("   r_h=%s sigma_h=%s n0=%d K=%d last index=%d"
              % (C.r, C.sig, C.n0, C.K, C.win[C.edges[-1]][1]))
        check_grids(C)
        check_windows(C)
        check_stability(C, trials=600)
        check_separation(C, trials=200)
    for (q, M, d, g, r0, p) in [(F(1, 2), 2, 2, 9, 1, 0.1), (F(7, 10), 2, 2, 20, 1, 0.05),
                                (F(1, 2), 3, 2, 10, 1, 0.05), (F(1, 2), 2, 3, 10, 1, 0.02)]:
        print("--- routing simulation q=%s M=%d d=%d g=%d r0=%d p=%s ---" % (q, M, d, g, r0, p))
        C = Construction(q, M, d, g, r0)
        check_routing(C, p, samples=6000)
    # piecewise constancy of the test vector does not use stability, so small g
    # (enumerable boundary lists) and U = root are enough here
    for (q, M, d, g, r0, p) in [(F(1, 2), 2, 2, 1, 1, 0.5), (F(7, 10), 2, 2, 1, 1, 0.5),
                                (F(1, 2), 3, 2, 1, 1, 0.5)]:
        print("--- scale representatives q=%s M=%d d=%d g=%d r0=%d ---" % (q, M, d, g, r0))
        C = Construction(q, M, d, g, r0)
        check_scales(C, p)
    print()
    print("VIOLATIONS: %d %s" % (len(VIOL), VIOL))


if __name__ == "__main__":
    main()
