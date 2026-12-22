"""Numerical checks of the identities and constants of the paper, on random finite systems."""
import itertools, json, math, sys
import numpy as np

rng = np.random.default_rng(20260824)
OUT = {}


def record(name, worst, bound, ok, **kw):
    OUT[name] = json.loads(json.dumps(
        dict(worst=float(worst), bound=float(bound), ok=bool(ok), **kw)))
    print(name, OUT[name], flush=True)


class Tree:
    """Random nested partitions; level 0 trivial, last level separates points."""

    def __init__(self, depth, spread=1.0):
        paths = [()]
        for _ in range(depth):
            paths = [p + (i,) for p in paths for i in range(rng.integers(1, 4))]
        if len(paths) > 60:
            keep = set(rng.choice(len(paths), 60, replace=False))
            paths = [p for i, p in enumerate(paths) if i in keep]
        self.N, self.n = depth, len(paths)
        self.m = np.exp(spread * rng.normal(size=self.n))
        self.E = []
        for k in range(depth + 1):
            lab = {}
            c = np.array([lab.setdefault(p[:k], len(lab)) for p in paths])
            self.E.append((c[:, None] == c[None, :]).astype(float))
        self.M = [e @ self.m for e in self.E]
        self.D = max([1.0] + [float((self.M[k] / self.M[k + 1]).max()) for k in range(depth)])

    def avg(self, k, f):
        return self.E[k] @ (self.m * f) / self.M[k]

    def A(self, k):
        return self.E[k] * self.m[None, :] / self.M[k][:, None]

    def a2(self, w, v):
        return max(float((self.avg(k, w) * self.avg(k, v)).max()) for k in range(self.N + 1))


def tree():
    return Tree(int(rng.integers(2, 6)), float(rng.uniform(0, 1.2)))


def carleson(T, S):
    best = 0.0
    for i in range(T.N + 1):
        tot = sum(T.E[i] @ (T.m * S[k]) for k in range(i, T.N + 1))
        best = max(best, float((tot / T.M[i]).max()))
    return best


def stopping(T, H, lam, S0=None):
    """H(i, j) is the i-th stopping function attached to the parent level j."""
    par = np.zeros(T.n, int)
    S = [np.ones(T.n)]
    for k in range(1, T.N + 1):
        new, sel = par.copy(), np.zeros(T.n)
        for x in range(T.n):
            j = par[x]
            hit = S0 is not None and S0[k][x] > 0
            for h in H:
                f = h(j)
                hit = hit or T.avg(k, f)[x] > lam * T.avg(j, f)[x]
            if hit:
                new[x], sel[x] = k, 1
        par = new
        S.append(sel)
    return S


def random_family(T, q=0.5):
    """Random cells; the cell of level 0 is always included, so the family is not empty."""
    S = []
    for k in range(T.N + 1):
        pick = rng.random(T.n) < q
        first = (T.E[k] > 0).argmax(axis=1)
        S.append(pick[first].astype(float))
    S[0][:] = 1
    return S


# 1. off-diagonal part of the commutator with an indicator
err, wrong = 0.0, 0.0
for _ in range(200):
    n = 12
    L, f, g = rng.normal(size=(n, n)), rng.normal(size=n), rng.normal(size=n)
    e = rng.integers(0, 2, n).astype(float)
    for m in range(1, 5):
        lhs = (L * (e[None, :] - e[:, None]) ** m * np.outer(f, g)).sum()
        B = lambda a, b: a @ L @ b
        rhs = B((1 - e) * f, e * g) + (-1) ** m * B(e * f, (1 - e) * g)
        swapped = B(e * f, (1 - e) * g) + (-1) ** m * B((1 - e) * f, e * g)
        err = max(err, abs(lhs - rhs))
        if m % 2:
            wrong = max(wrong, abs(lhs - swapped))
record("offdiagonal_identity", err, 1e-9, err < 1e-9, swapped_roles_error_for_odd_m=wrong)

# 2. maximal inequality, Coifman-Rochberg estimate, Fujii-Wilson, reverse Holder
r = dict(lp=0.0, coifman_rochberg=0.0, fw=0.0, rh=0.0)
for _ in range(150):
    T = tree()
    f = np.exp(2.5 * rng.normal(size=T.n))
    p, d = rng.uniform(1.1, 4), rng.uniform(0.1, 0.95)
    Mf = np.max([T.avg(k, f) for k in range(T.N + 1)], axis=0)
    r["lp"] = max(r["lp"], (T.m @ Mf**p) / ((p / (p - 1)) ** p * (T.m @ f**p)))
    for k in range(T.N + 1):
        Mk = np.max([T.avg(i, f) for i in range(k + 1)], axis=0)
        r["coifman_rochberg"] = max(r["coifman_rochberg"], (T.avg(k, Mf**d) * (1 - d) / Mk**d).max())
    w = np.exp(rng.uniform(0.1, 1.5) * rng.normal(size=T.n))
    K = T.a2(w, 1 / w)
    eps = 1 / (8 * T.D * K)
    for j in range(T.N + 1):
        Mj = np.max([T.avg(k, w) for k in range(j, T.N + 1)], axis=0)
        r["fw"] = max(r["fw"], (T.avg(j, Mj) / (4 * K * T.avg(j, w))).max())
        r["rh"] = max(r["rh"], (T.avg(j, w ** (1 + eps)) / (2 * T.avg(j, w) ** (1 + eps))).max())
for k, v in r.items():
    record("ratio_" + k, v, 1.0, v <= 1 + 1e-9)

# 3. packing constant 2 (1 + L0) of stopping families
worst = 0.0
for _ in range(80):
    T = tree()
    I = int(rng.integers(1, 3))
    fs = [[np.exp(2 * rng.normal(size=T.n)) for _ in range(T.N + 1)] for _ in range(I)]
    H = [lambda j, i=i: fs[i][j] for i in range(I)]
    S0 = random_family(T, 0.15) if rng.random() < 0.5 else None
    L0 = carleson(T, S0) if S0 is not None else 0.0
    worst = max(worst, carleson(T, stopping(T, H, 2 * I, S0)) / (2 * (1 + L0)))
record("ratio_stopping_packing", worst, 1.0, worst <= 1 + 1e-9)

# 4. each pair is separated below exactly one selected cell; expectation of the signs
bad = 0
for _ in range(100):
    T = tree()
    S = random_family(T)
    tot = np.zeros((T.n, T.n))
    for k in range(T.N + 1):
        same = np.zeros((T.n, T.n), bool)
        for l in range(k + 1, T.N + 1):
            same |= (S[l][:, None] > 0) & (T.E[l] > 0)
        tot += (S[k][:, None] > 0) & (T.E[k] > 0) & ~same
    bad = max(bad, abs(tot - 1).max())
record("pairs_counted_once", bad, 0.0, bad == 0)
ex = [np.mean([(1 + s[a]) * (1 - s[b]) for s in itertools.product((-1, 1), repeat=2)])
      for a in range(2) for b in range(2)]
record("sign_expectation", max(abs(np.array(ex) - [0, 1, 1, 0])), 0.0, ex == [0, 1, 1, 0])


def sparse_kernel(T, S):
    """Matrix B with form(f, g) = f^T B g = sum_k sum_x m S_k avg f avg g."""
    return sum(T.A(k).T @ np.diag(T.m * S[k]) @ T.A(k) for k in range(T.N + 1))


# 5. Buckley bound for sparse forms at p = 2 with constant 4 Lambda [w]
worst = 0.0
for _ in range(150):
    T = tree()
    S = random_family(T)
    w = np.exp(rng.uniform(0.1, 2) * rng.normal(size=T.n))
    B = sparse_kernel(T, S)
    nrm = np.linalg.norm(B / np.sqrt(T.m * w)[:, None] / np.sqrt(T.m / w)[None, :], 2)
    worst = max(worst, nrm / (4 * carleson(T, S) * T.a2(w, 1 / w)))
record("ratio_buckley_p2", worst, 1.0, worst <= 1 + 1e-9)


# 6. matrix weights: sparse forms with reducing matrices: the bound n Lambda (64 D K + 12) K^{1/2}
# from the proof, which is at most 76 n D Lambda K^{3/2}
def matrix_data(T, n, spread):
    G = rng.normal(size=(T.n, n, n))
    Q = np.linalg.qr(G)[0]
    lam = np.exp(spread * rng.normal(size=(T.n, n)))
    W = np.einsum("xij,xj,xkj->xik", Q, lam, Q)
    return W, np.linalg.inv(W)


def mavg(T, k, W):
    return np.einsum("xy,yij->xij", T.A(k), W)


worst = 0.0
for _ in range(80):
    T = tree()
    n = int(rng.integers(2, 4))
    W, V = matrix_data(T, n, rng.uniform(0.2, 1.5))
    S = random_family(T)
    K = 0.0
    fr = []
    for k in range(T.N + 1):
        a, b = mavg(T, k, W), mavg(T, k, V)
        K = max(K, max(np.linalg.eigvals(a[x] @ b[x]).real.max() for x in range(T.n)))
        fr.append(np.linalg.cholesky(b))
    f = np.einsum("xij,xj->xi", V, rng.normal(size=(T.n, n)) * np.exp(rng.normal(size=T.n))[:, None])
    g = np.einsum("xij,xj->xi", W, rng.normal(size=(T.n, n)) * np.exp(rng.normal(size=T.n))[:, None])
    tot = 0.0
    for k in range(T.N + 1):
        Ri = np.linalg.inv(fr[k])
        F = np.linalg.norm(np.einsum("xij,yj->xyi", Ri, f), axis=2)
        Gg = np.linalg.norm(np.einsum("xji,yj->xyi", fr[k], g), axis=2)
        tot += (T.m * S[k] * (T.A(k) * F).sum(1) * (T.A(k) * Gg).sum(1)).sum()
    nf = math.sqrt((T.m * np.einsum("xi,xij,xj->x", f, W, f)).sum())
    ng = math.sqrt((T.m * np.einsum("xi,xij,xj->x", g, V, g)).sum())
    worst = max(worst, tot / (nf * ng * n * carleson(T, S) * (64 * T.D * K + 12) * math.sqrt(K)))
record("ratio_matrix_sparse_form", worst, 1.0, worst <= 1 + 1e-9)

# 7. homogeneity of the two-weight commutator bound: mu -> c mu
T = Tree(4, 0.5)
S = random_family(T, 0.8)
B0 = sparse_kernel(T, S)
mu, la = np.exp(rng.normal(size=T.n)), np.exp(rng.normal(size=T.n))
b = np.cumsum(rng.normal(size=T.n))


def quotient(c, m, corrected):
    u = c * mu
    nu = np.sqrt(u / la)
    eta = nu ** (1 / m) if corrected else nu
    osc = max(((T.A(k) * abs(b[None, :] - T.avg(k, b)[:, None])).sum(1) / T.avg(k, eta)).max()
              for k in range(T.N + 1))
    C = B0 * (b[None, :] - b[:, None]) ** m
    nrm = np.linalg.norm(C / np.sqrt(T.m * u)[:, None] / np.sqrt(T.m / la)[None, :], 2)
    return nrm / osc**m


tab = {}
for m in (1, 2, 3):
    for corr in (False, True):
        q = [quotient(c, m, corr) for c in (1.0, 1e4)]
        tab[f"m={m},{'nu^(1/m)' if corr else 'nu'}"] = q[1] / q[0]
ok = all(abs(v - 1) < 1e-6 for k, v in tab.items() if "1/m" in k) and tab["m=2,nu"] > 50
record("homogeneity_of_bloom_bound", abs(tab["m=2,nu"] - 100), 1e-6, ok, growth_under_mu_to_1e4_mu=tab)

# 8. trace formula for the triangular block weight, W = S* diag(mu, la) S
worst = 0.0
for _ in range(100):
    T = tree()
    mu, la = np.exp(rng.normal(size=T.n)), np.exp(rng.normal(size=T.n))
    b = rng.normal(size=T.n)
    W = np.array([[mu + b * b * la, b * la], [b * la, la]]).transpose(2, 0, 1)
    V = np.linalg.inv(W)
    for k in range(T.N + 1):
        tr = np.einsum("xij,xji->x", mavg(T, k, W), mavg(T, k, V))
        A = T.A(k)
        d2 = (b[None, :, None] - b[None, None, :]) ** 2
        ex = T.avg(k, mu) * T.avg(k, 1 / mu) + T.avg(k, la) * T.avg(k, 1 / la) + np.einsum(
            "xy,xz,xyz->x", A * la[None, :], A / mu[None, :], np.broadcast_to(d2, (T.n,) * 3))
        worst = max(worst, abs(tr - ex).max() / ex.max())
record("block_weight_trace_formula", worst, 1e-8, worst < 1e-8)

# 9. averaging of the commutators with indicators over all subsets
worst = 0.0
n = 7
for _ in range(5):
    L, f, g = rng.normal(size=(n, n)), rng.normal(size=n), rng.normal(size=n)
    for m in (1, 2):
        s = 0.0
        for e in itertools.product((0, 1), repeat=n):
            e = np.array(e, float)
            s += (1 - e) * f @ L @ (e * g)
        off = f @ (L - np.diag(np.diag(L))) @ g
        worst = max(worst, abs(4 * s / 2**n - off))
record("averaging_over_subsets", worst, 1e-9, worst < 1e-9)

# 10. the example with w = sigma: [w] <= 4M, oscillation of b(j) = j at most 2, ratio >= M^{m+1} / 2
tab, ok = {}, True
for m in range(0, 5):
    for M in (1, 2, 4, 8, 16):
        N = 3 * M
        j = np.arange(N + 1.0)
        mass = np.array([2.0 ** -(k + 1) for k in range(N)] + [2.0**-N])
        tail = np.array([2.0**-k for k in range(N + 1)])
        w = mass
        A = [(j >= k) * mass / tail[k] for k in range(N + 1)]
        a2 = max(1.0, max((a @ w) * (a @ (1 / w)) for a in A))
        osc = max(a @ abs(j - a @ j) for a in A)
        L = sum(tail[k] * np.outer(A[k], A[k]) for k in range(N + 1))
        f, g = (j >= 2 * M) / w, (j <= M) * 1.0
        val = abs(f @ (L * (j[None, :] - j[:, None]) ** m) @ g)
        q = val / math.sqrt((mass * w * f**2).sum() * (mass / w * g**2).sum())
        tab[f"m={m},M={M}"] = dict(a2=a2, oscillation=osc, ratio_over_half_M_power=2 * q / M ** (m + 1))
        ok &= a2 <= 4 * M and osc <= 2 and q >= M ** (m + 1) / 2
record("sharpness_example", 0.0, 0.0, ok, table=tab)

# 11. truncated Hilbert kernels: bounded on L^2, dyadic A_2 constant of w at most 4, unbounded on L^2(w)
tab, ok = {}, True
for N in range(1, 10):
    n = 2**N
    x = np.arange(n)
    d = x[:, None] - x[None, :]
    H = np.where(d == 0, 0.0, 1.0 / np.where(d == 0, 1, d))
    s = (x + 0.5) / n - 0.5
    w = np.where(s > 0, abs(s) ** 0.5, abs(s) ** -0.5)
    a2 = max(float((w.reshape(2**k, -1).mean(1) * (1 / w).reshape(2**k, -1).mean(1)).max())
             for k in range(N + 1))
    plain = np.linalg.norm(H, 2)
    weighted = np.linalg.norm(H / np.sqrt(w)[:, None] * np.sqrt(w)[None, :], 2)
    tab[f"N={N}"] = dict(dyadic_a2=a2, norm=plain, weighted_norm=weighted, lower_bound=2 ** ((N + 1) / 2))
    ok &= a2 <= 4 and plain <= math.pi and weighted >= 2 ** ((N + 1) / 2) * (1 - 1e-12)
record("hilbert_kernel_not_adapted", 0.0, 0.0, ok, table=tab)

OUT["all_ok"] = all(v["ok"] for v in OUT.values())
print("all_ok", OUT["all_ok"])
json.dump(OUT, open(sys.argv[1] if len(sys.argv) > 1 else
                    "sparse_matrix_bloom_verification.json", "w"), indent=1)
