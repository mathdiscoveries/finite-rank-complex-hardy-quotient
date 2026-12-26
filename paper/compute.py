"""Finite-grid numerical diagnostics for the Hardy-quotient paper (Draft 3).

Checks the explicit inequalities and closed-form envelope sharpness of Theorem 5,
the norm and distance profile of Propositions 6 and 11, the l_p^2(C) family
extension (1 < p < infty) in Section 4, and the two boundary-scope examples in
Section 6 (real-linear rank-two attainment into l_2^2(R) and complex l_1^2(C)
half-disc attainment) on a uniform circle grid of N_GRID points using
pure-Python radix-2 FFT. These checks illustrate and audit the explicit
constructions; they do not replace the mathematical proofs or Lean 4.
"""

# Standard Library
import cmath
import math

# First Party
from ouropen_emit import Emitter


N_GRID = 8192
ETA_SAMPLES = 50
ETA_MAX = 0.05
THETA_SAMPLES = 361
LP_GRID = 1001
LP_FAMILY = [
    (r'4/3', 4.0 / 3.0),
    (r'3/2', 1.5),
    (r'2', 2.0),
    (r'3', 3.0),
    (r'4', 4.0),
    (r'8', 8.0),
]


def _fft(buf: list[complex], inverse: bool = False) -> list[complex]:
    """Iterative radix-2 Cooley-Tukey FFT on a power-of-two list."""
    n = len(buf)
    a = list(buf)
    j = 0
    for i in range(1, n):
        bit = n >> 1
        while j & bit:
            j ^= bit
            bit >>= 1
        j ^= bit
        if i < j:
            a[i], a[j] = a[j], a[i]
    sign = 2.0 * math.pi if inverse else -2.0 * math.pi
    length = 2
    while length <= n:
        half = length >> 1
        ang = sign / length
        wlen = complex(math.cos(ang), math.sin(ang))
        for start in range(0, n, length):
            w = 1.0 + 0.0j
            for k in range(half):
                u = a[start + k]
                v = a[start + k + half] * w
                a[start + k] = u + v
                a[start + k + half] = u - v
                w *= wlen
        length <<= 1
    if inverse:
        inv_n = 1.0 / n
        return [x * inv_n for x in a]
    return a


def outer_from_modulus(mod: list[float]) -> list[complex]:
    """Boundary values of the outer function with modulus `mod` via FFT."""
    n = len(mod)
    coeffs = _fft([complex(math.log(m), 0.0) for m in mod], inverse=False)
    for k in range(1, n // 2):
        coeffs[k] *= 2.0
    for k in range(n // 2 + 1, n):
        coeffs[k] = 0.0j
    log_outer = _fft(coeffs, inverse=True)
    return [cmath.exp(val) for val in log_outer]


def check_theorem3(n_grid: int) -> dict[str, float]:
    """Minimum slack across Theorem 5 inequalities for eta in (0, 1/20]."""
    step = 1.0 / (n_grid - 1)
    slacks = {
        'sup_le_1_plus_2eta2': math.inf,
        'far_le_1_minus_6eta2': math.inf,
        'arc_identity_err': math.inf,
        'near_le_8eta': math.inf,
        'all_le_2': math.inf,
        'contraction_slack': math.inf,
    }
    for idx in range(ETA_SAMPLES):
        eta = 1e-3 + (ETA_MAX - 1e-3) * idx / (ETA_SAMPLES - 1)
        slacks['contraction_slack'] = min(
            slacks['contraction_slack'], eta - 2.0 * eta * eta
        )
        for k in range(n_grid):
            s = k * step
            c = math.sqrt(max(0.0, 1.0 - s * s))
            env = c + 2.0 * eta * s
            slacks['sup_le_1_plus_2eta2'] = min(
                slacks['sup_le_1_plus_2eta2'], 1.0 + 2.0 * eta * eta - env
            )
            if s >= 6.0 * eta:
                slacks['far_le_1_minus_6eta2'] = min(
                    slacks['far_le_1_minus_6eta2'],
                    1.0 - 6.0 * eta * eta - env,
                )
            else:
                slacks['near_le_8eta'] = min(
                    slacks['near_le_8eta'], 8.0 * eta - (s + 2.0 * eta * s)
                )
            err = abs(complex(c * c - 1.0, c * s))
            slacks['arc_identity_err'] = min(
                slacks['arc_identity_err'], -abs(err - s)
            )
            slacks['all_le_2'] = min(
                slacks['all_le_2'], 2.0 - (s + 2.0 * eta * s)
            )
    return slacks


def check_theorem3_control(n_grid: int) -> float:
    """Negative control: replacing 6*eta^2 by 20*eta^2 must fail on s >= 6*eta."""
    eta = ETA_MAX
    step = 1.0 / (n_grid - 1)
    min_slack = math.inf
    for k in range(n_grid):
        s = k * step
        if s >= 6.0 * eta:
            env = math.sqrt(max(0.0, 1.0 - s * s)) + 2.0 * eta * s
            min_slack = min(min_slack, 1.0 - 20.0 * eta * eta - env)
    return min_slack


def check_envelope_closed_forms(n_grid: int) -> dict[str, float]:
    """Check closed-form Theorem 5 envelope peaks and Section 6 midpoint formula."""
    eta = ETA_MAX
    exact_peak = math.sqrt(1.0 + 4.0 * eta * eta)
    quad_peak = 1.0 + 2.0 * eta * eta
    far_exact = math.sqrt(1.0 - 36.0 * eta * eta) + 12.0 * eta * eta
    far_cap = 1.0 - 6.0 * eta * eta
    midpoint_cplx = math.sqrt(2.0 / (1.0 + math.sin(math.pi / n_grid)))
    return {
        'exact_peak': exact_peak,
        'quad_peak': quad_peak,
        'peak_gap': quad_peak - exact_peak,
        'far_exact': far_exact,
        'far_cap': far_cap,
        'far_gap': far_cap - far_exact,
        'midpoint_cplx': midpoint_cplx,
    }


def check_prop4(n_theta: int) -> dict[str, float]:
    """Grid check of u -> ||u_1 + u_2 z||_infty = |u_1| + |u_2| on S_{l_2^2}."""
    vals = [
        math.cos(0.5 * math.pi * k / (n_theta - 1))
        + math.sin(0.5 * math.pi * k / (n_theta - 1))
        for k in range(n_theta)
    ]
    return {
        't0_norm_grid': max(vals),
        't0_dist_lb_grid': min(vals),
    }


def check_lp_family(n_pts: int) -> list[dict[str, float | str]]:
    """Audit u -> |u_1| + |u_2| on S_{l_q^2} across p in (1, infty)."""
    rows: list[dict[str, float | str]] = []
    for label, p in LP_FAMILY:
        q = p / (p - 1.0)
        inv_q = 1.0 / q
        vals = [
            (k / (n_pts - 1)) ** inv_q + (1.0 - k / (n_pts - 1)) ** inv_q
            for k in range(n_pts)
        ]
        exact_norm = 2.0 ** (1.0 / p)
        rel_gap = 2.0 ** (-1.0 / p)
        rows.append({
            'p_label': label,
            'p': p,
            'q': q,
            'exact_norm': exact_norm,
            'grid_norm': max(vals),
            'grid_lb': min(vals),
            'rel_gap': rel_gap,
            'norm_err': abs(max(vals) - exact_norm),
            'lb_err': abs(min(vals) - 1.0),
        })
    return rows


def check_real_linear_example(n_grid: int) -> dict[str, float]:
    """Section 6 boundary example 1: real-linear rank-two attainment on X."""
    zs = [
        cmath.exp(2j * math.pi * (k + 0.5) / n_grid) for k in range(n_grid)
    ]
    mod = [1.0 / max(abs(1.0 - z), abs(1.0 + z)) for z in zs]
    u = outer_from_modulus(mod)
    f1 = [(1.0 - z) * uk for z, uk in zip(zs, u)]
    f2 = [(1.0 + z) * uk for z, uk in zip(zs, u)]
    real_norm = 0.0
    for k in range(THETA_SAMPLES):
        t = math.pi * k / (THETA_SAMPLES - 1)
        ct, st = math.cos(t), math.sin(t)
        m = max(abs(ct * a + st * b) for a, b in zip(f1, f2))
        if m > real_norm:
            real_norm = m
    g = [
        2.0 * a.conjugate() if z.real <= 0.0 else 0.0j
        for z, a in zip(zs, f1)
    ]
    val1 = sum(a * gk for a, gk in zip(f1, g)) / n_grid
    val2 = sum(b * gk for b, gk in zip(f2, g)) / n_grid
    norm_g = sum(abs(gk) for gk in g) / n_grid
    cplx_norm = max(
        math.sqrt(abs(a) ** 2 + abs(b) ** 2) for a, b in zip(f1, f2)
    )
    fft1 = _fft(f1, inverse=False)
    fft2 = _fft(f2, inverse=False)
    neg_tail = max(
        max(abs(c) for c in fft1[n_grid // 2 + 1 :]) / n_grid,
        max(abs(c) for c in fft2[n_grid // 2 + 1 :]) / n_grid,
    )
    return {
        'real_norm': real_norm,
        'norm_g': norm_g,
        're_val1': val1.real,
        're_val2': val2.real,
        'cplx_norm': cplx_norm,
        'neg_tail': neg_tail,
    }


def check_l1_half_disc_example(n_grid: int) -> dict[str, float]:
    """Section 6 boundary example 2: complex l_1^2 rank-two attainment."""
    zs = [
        cmath.exp(2j * math.pi * (k + 0.5) / n_grid) for k in range(n_grid)
    ]
    sigmas: list[complex] = []
    arc_e: list[bool] = []
    for z in zs:
        h = 1j * (1.0 + z) / (1.0 - z)
        root = cmath.sqrt(complex(h.real, 0.0))
        sig = 0.5 * (root - 1.0) / (root + 1.0)
        sigmas.append(sig)
        arc_e.append(abs(sig.imag) < 1e-9)
    mod = [1.0 / (abs(1.0 + s) + abs(1.0 - s)) for s in sigmas]
    w = outer_from_modulus(mod)
    f1 = [(1.0 + s) * wk for s, wk in zip(sigmas, w)]
    f2 = [(1.0 - s) * wk for s, wk in zip(sigmas, w)]
    g_raw = [wk.conjugate() if flag else 0.0j for wk, flag in zip(w, arc_e)]
    mean_g = sum(abs(gk) for gk in g_raw) / n_grid
    g = [gk / mean_g for gk in g_raw]
    v1 = sum(a * gk for a, gk in zip(f1, g)) / n_grid
    v2 = sum(b * gk for b, gk in zip(f2, g)) / n_grid
    l1_val = abs(v1) + abs(v2)
    fft_sig = _fft(sigmas, inverse=False)
    neg_tail = max(abs(c) for c in fft_sig[n_grid // 2 + 1 :]) / n_grid
    return {
        'measure_e': sum(1 for flag in arc_e if flag) / n_grid,
        'sup_sigma': max(abs(s) for s in sigmas),
        'sup_l1': max(abs(a) + abs(b) for a, b in zip(f1, f2)),
        'l1_val': l1_val,
        'neg_tail': neg_tail,
    }


def verify_box1_snippet() -> None:
    """Verbatim Box 1 numerical check of Propositions 6 and 11 and Theorem 5 constants."""
    import math as _m
    vals = [_m.cos(k * _m.pi / 2000)
            + _m.sin(k * _m.pi / 2000)
            for k in range(1001)]
    assert abs(max(vals) - _m.sqrt(2)) < 1e-6
    assert abs(min(vals) - 1) < 1e-12
    eta = 1 / 20
    xs = [k / 4000 for k in range(4001)]
    env = [_m.sqrt(1 - s * s) + 2 * eta * s for s in xs]
    assert max(env) <= 1 + 2 * eta * eta + 1e-12
    far = [e for s, e in zip(xs, env) if s >= 6 * eta]
    assert max(far) <= 1 - 6 * eta * eta + 1e-12


def main() -> None:
    verify_box1_snippet()
    e = Emitter()

    t3 = check_theorem3(N_GRID)
    t3_ctrl = check_theorem3_control(N_GRID)
    env_cf = check_envelope_closed_forms(N_GRID)
    p4 = check_prop4(THETA_SAMPLES)
    lp_rows = check_lp_family(LP_GRID)
    rl = check_real_linear_example(N_GRID)
    hd = check_l1_half_disc_example(N_GRID)

    e.check('theorem3_all_slacks_nonneg', all(v >= -1e-12 for v in t3.values()))
    e.check('theorem3_tightened_control_fails', t3_ctrl < -0.02)
    e.check(
        'envelope_and_midpoint_closed_forms',
        env_cf['peak_gap'] > 0.0
        and env_cf['peak_gap'] < 2e-5
        and env_cf['far_gap'] > 0.0
        and env_cf['far_gap'] < 2e-3
        and abs(rl['cplx_norm'] - env_cf['midpoint_cplx']) < 1e-6,
    )
    e.check(
        'prop4_norm_and_distance',
        abs(p4['t0_norm_grid'] - math.sqrt(2.0)) < 1e-5
        and abs(p4['t0_dist_lb_grid'] - 1.0) < 1e-12,
    )
    e.check(
        'lp_family_norm_and_distance',
        all(r['norm_err'] < 1e-6 and r['lb_err'] < 1e-12 for r in lp_rows),
    )
    e.check(
        'real_linear_rank2_attainment',
        abs(rl['real_norm'] - 1.0) < 1e-3
        and abs(rl['norm_g'] - 1.0) < 1e-3
        and abs(rl['re_val1'] - 1.0) < 1e-3
        and abs(rl['re_val2']) < 1e-3
        and abs(rl['cplx_norm'] - math.sqrt(2.0)) < 1e-3
        and rl['neg_tail'] < 1e-3,
    )
    e.check(
        'l1_complex_rank2_attainment',
        abs(hd['measure_e'] - 0.5) < 1e-3
        and abs(hd['sup_sigma'] - 0.5) < 1e-3
        and abs(hd['sup_l1'] - 1.0) < 1e-3
        and abs(hd['l1_val'] - 1.0) < 1e-3
        and hd['neg_tail'] < 1e-3,
    )

    e.emit('n_grid', N_GRID, note='input_param: uniform circle grid size for FFT diagnostics')
    e.emit('eta_samples', ETA_SAMPLES, note='input_param: number of eta samples checked in (0, 1/20]')
    e.emit('t3_ctrl_slack', round(t3_ctrl, 4), fmt='.4f',
           note='minimum slack of the false tightened control 1 - 20*eta^2 at eta = 1/20')
    e.emit('t3_exact_peak', round(env_cf['exact_peak'], 6), fmt='.6f',
           note='exact closed-form peak sqrt(1 + 4*eta^2) at eta = 1/20')
    e.emit('t3_quad_peak', round(env_cf['quad_peak'], 4), fmt='.4f',
           note='quadratic upper cap 1 + 2*eta^2 at eta = 1/20')
    e.emit('t3_far_exact', round(env_cf['far_exact'], 6), fmt='.6f',
           note='exact closed-form far-arc peak sqrt(1 - 36*eta^2) + 12*eta^2 at eta = 1/20')
    e.emit('t3_far_cap', round(env_cf['far_cap'], 4), fmt='.4f',
           note='quadratic far-arc cap 1 - 6*eta^2 at eta = 1/20')
    e.emit('rl_real_norm', round(rl['real_norm'], 4), fmt='.4f',
           note='grid real-linear operator norm in Section 6 example 1')
    e.emit('rl_cplx_norm', round(rl['cplx_norm'], 4), fmt='.4f',
           note='grid complex-linear operator norm of the same pair (sqrt 2)')
    e.emit('rl_midpoint_exact', round(env_cf['midpoint_cplx'], 4), fmt='.4f',
           note='closed-form midpoint-grid complex norm sqrt(2/(1+sin(pi/N))) at N=8192')
    e.emit('rl_val1', round(rl['re_val1'], 4), fmt='.4f',
           note='first real coordinate at witness g in Section 6 example 1')
    e.emit('hd_l1_norm', round(hd['sup_l1'], 4), fmt='.4f',
           note='grid sup(|f_1| + |f_2|) in Section 6 l_1^2 example')
    e.emit('hd_val_l1', round(hd['l1_val'], 4), fmt='.4f',
           note='grid ||T(Q g)||_1 at witness g in Section 6 l_1^2 example')
    e.emit('hd_meas_e', round(hd['measure_e'], 4), fmt='.4f',
           note='grid measure of the phase-aligned arc E in Section 6 l_1^2 example')
    e.emit('lp_p8_norm', round(lp_rows[-1]['exact_norm'], 4), fmt='.4f',
           note='exact operator norm 2^(1/8) of T_0 into l_8^2(C)')
    e.emit('lp_p8_rel_gap', round(lp_rows[-1]['rel_gap'], 4), fmt='.4f',
           note='exact relative distance 2^(-1/8) of T_0 to NA(X, l_8^2(C))')

    lp_table_rows = [
        f'${r["p_label"]}$ & ${r["q"]:.4f}$ & ${r["exact_norm"]:.4f}$ '
        f'& ${r["rel_gap"]:.4f}$ \\\\'
        for r in lp_rows
    ]
    e.emit_table('lp_family', '\n'.join(lp_table_rows))

    rows = [
        f'Props.~\\ref{{prop:T0-dist}},~\\ref{{prop:T0-norm}} ($T_0 : X \\to \\ell_2^2(\\mathbb{{C}})$) & '
        f'$\\sqrt{{2}} \\approx {p4["t0_norm_grid"]:.4f}$ & $1$ (exact) & Rank-2 excluded \\\\',
        f'Sec.~\\ref{{sec:limits}} (real-linear $\\to \\ell_2^2(\\mathbb{{R}})$) & '
        f'${rl["real_norm"]:.4f}$ (complex: ${rl["cplx_norm"]:.4f}$) & '
        f'${rl["re_val1"]:.4f}$ at $Q g$ & Rank-2 attains \\\\',
        f'Sec.~\\ref{{sec:limits}} (complex $\\to \\ell_1^2(\\mathbb{{C}})$) & '
        f'${hd["sup_l1"]:.4f}$ & ${hd["l1_val"]:.4f}$ at $Q g$ & Rank-2 attains \\\\',
    ]
    e.emit_table('diagnostics', '\n'.join(rows))
    e.save()


if __name__ == '__main__':
    main()
