"""Generate publication-grade figures for the complex Hardy-quotient paper (Draft 3).

Produces three distinct figures:
  1. hero_complex_hardy_quotient.png  (Page-1 graphical abstract, 3 panels)
  2. lp_family_gap.png                (Section 4 l_p^2(C) norm/distance family, 2 panels)
  3. theorem3_localization.png        (Section 5-6 Thm 5 & l_1^2 boundary, 2 panels)
"""

# Standard Library
import math
from pathlib import Path

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import matplotlib.patches as patches
import numpy as np


OUT_DIR = Path(__file__).resolve().parent

NAVY = '#1B365D'
TEAL = '#1E7E74'
AMBER = '#C86D1F'
CRIMSON = '#A83232'
SLATE = '#4A5568'
LIGHT_BG = '#F7F9FC'
GRID_COL = '#D8E0EA'

plt.rcParams.update({
    'font.family': 'DejaVu Sans',
    'font.size': 8.5,
    'axes.titlesize': 9.2,
    'axes.labelsize': 8.5,
    'xtick.labelsize': 7.8,
    'ytick.labelsize': 7.8,
    'legend.fontsize': 7.5,
    'axes.edgecolor': '#8A99AD',
    'axes.linewidth': 0.8,
})


def outer_from_modulus(mod: np.ndarray) -> np.ndarray:
    n = len(mod)
    coeffs = np.fft.fft(np.log(mod)) / n
    coeffs[1 : n // 2] *= 2.0
    coeffs[n // 2 + 1 :] = 0.0
    return np.exp(np.fft.ifft(coeffs * n))


def make_hero() -> None:
    fig, axes = plt.subplots(
        1, 3, figsize=(10.4, 3.05), dpi=300,
        gridspec_kw={'width_ratios': [1.05, 1.0, 1.08], 'wspace': 0.30},
    )
    fig.patch.set_facecolor('white')

    # --- Panel A: Extreme-point rank-1 collapse schematic ---
    ax = axes[0]
    ax.set_xlim(-1.42, 1.42)
    ax.set_ylim(-1.28, 1.32)
    ax.set_aspect('equal')
    ax.axis('off')
    ax.set_title('A   Extreme-point collapse (Thm. 1)', loc='left',
                 fontweight='bold', color=NAVY, pad=6)

    # Unit ball B_F
    circle = patches.Circle((0, 0), 0.94, facecolor=LIGHT_BG,
                            edgecolor=NAVY, linewidth=1.6)
    ax.add_patch(circle)
    ax.text(-0.46, -0.52, r'$B_F$', color=NAVY, fontsize=9, fontweight='bold')

    # Extreme point y = Tx on S_F
    ang = math.radians(38)
    yx, yy = 0.94 * math.cos(ang), 0.94 * math.sin(ang)
    # Line C y through origin and y
    ax.plot([-1.14 * math.cos(ang), 1.16 * math.cos(ang)],
            [-1.14 * math.sin(ang), 1.16 * math.sin(ang)],
            color=TEAL, linewidth=1.3, linestyle='--', zorder=2)
    ax.text(-0.08, 1.08, r'$\mathbb{C}y = \mathrm{ran}\,T$', color=TEAL,
            fontsize=8.0, fontweight='bold', ha='center')

    # Supporting hyperplane / tangent at y
    tx, ty = -math.sin(ang), math.cos(ang)
    ax.plot([yx - 0.50 * tx, yx + 0.50 * tx],
            [yy - 0.50 * ty, yy + 0.50 * ty],
            color=AMBER, linewidth=1.2, linestyle=':', zorder=2)

    # Convex combination points collapsing to y
    ax.scatter([yx], [yy], color=CRIMSON, s=48, zorder=5)
    ax.text(yx + 0.10, yy - 0.04, r'$y = Tx$', color=CRIMSON,
            fontsize=8.2, fontweight='bold', ha='left', va='center')
    ax.scatter([0], [0], color=NAVY, s=16, zorder=4)

    # Compact explanatory callout below
    ax.text(0.0, -1.16,
            r'$S(g1_A) = \|g1_A\|_1 y \;\Rightarrow\; T^*(y^\perp)|_E = 0 \;\Rightarrow\; \mathrm{rank}_{\mathbb{C}}T = 1$',
            ha='center', va='center', fontsize=7.2, color=SLATE,
            bbox=dict(boxstyle='round,pad=0.25', facecolor='white',
                      edgecolor=GRID_COL, lw=0.8))

    # --- Panel B: Proposition 4 norm & exact distance gap ---
    ax = axes[1]
    ax.set_facecolor(LIGHT_BG)
    theta = np.linspace(0.0, 0.5 * math.pi, 400)
    vals = np.cos(theta) + np.sin(theta)
    ax.plot(theta, vals, color=NAVY, lw=2.0, label=r'$\|u_1 + u_2 z\|_\infty$')
    ax.axhline(math.sqrt(2.0), color=CRIMSON, ls='--', lw=1.0)
    ax.axhline(1.0, color=TEAL, ls='--', lw=1.0)
    ax.fill_between(theta, 1.0, vals, color=NAVY, alpha=0.09)

    ax.scatter([0.25 * math.pi], [math.sqrt(2.0)], color=CRIMSON, s=36, zorder=5)
    ax.scatter([0.0, 0.5 * math.pi], [1.0, 1.0], color=TEAL, s=36, zorder=5)

    ax.annotate(r'$\|T_0\| = \sqrt{2}$',
                xy=(0.25 * math.pi, math.sqrt(2.0)),
                xytext=(0.25 * math.pi, 1.49),
                ha='center', fontsize=8.0, fontweight='bold', color=CRIMSON)
    ax.annotate(r'$\mathrm{dist}(T_0,\mathrm{NA}) = 1$',
                xy=(0.5 * math.pi, 1.0),
                xytext=(0.25 * math.pi, 0.87),
                ha='center', fontsize=8.0, fontweight='bold', color=TEAL)

    ax.set_xlim(-0.06, 0.5 * math.pi + 0.06)
    ax.set_ylim(0.78, 1.62)
    ax.set_xticks([0, 0.25 * math.pi, 0.5 * math.pi])
    ax.set_xticklabels([r'$0$', r'$\pi/4$', r'$\pi/2$'])
    ax.set_xlabel(r'angle $\theta$ ($|u_1|=\cos\theta,\ |u_2|=\sin\theta$)')
    ax.set_ylabel(r'dual norm $|u_1|+|u_2|$')
    ax.grid(True, color=GRID_COL, lw=0.6)
    ax.set_title(r'B   Exact gap for $T_0$ (Props. 6 & 11)', loc='left',
                 fontweight='bold', color=NAVY, pad=6)

    # --- Panel C: Real-linear vs complex-linear modulus contrast (Sec. 6) ---
    ax = axes[2]
    ax.set_facecolor(LIGHT_BG)
    n_pts = 4096
    t = np.linspace(-math.pi, math.pi, n_pts, endpoint=False)
    z = np.exp(1j * t)
    u = outer_from_modulus(1.0 / np.maximum(np.abs(1.0 - z), np.abs(1.0 + z)))
    f1, f2 = (1.0 - z) * u, (1.0 + z) * u
    cplx_mod = np.sqrt(np.abs(f1) ** 2 + np.abs(f2) ** 2)

    ax.plot(t, cplx_mod, color=CRIMSON, lw=1.7,
            label=r'$\sqrt{|f_1|^2+|f_2|^2}$ (complex)')
    ax.plot(t, np.abs(f1), color=NAVY, lw=1.4, label=r'$|f_1|$ (real witness on $E$)')
    ax.axhline(1.0, color=TEAL, ls='--', lw=1.0, label=r'real norm $= 1$')
    ax.axvspan(-math.pi, -0.5 * math.pi, color=TEAL, alpha=0.10)
    ax.axvspan(0.5 * math.pi, math.pi, color=TEAL, alpha=0.10)

    ax.text(-0.76 * math.pi, 0.28, r'$E$', color=TEAL, fontsize=8.2,
            fontweight='bold', ha='center')
    ax.text(0.76 * math.pi, 0.28, r'$E$', color=TEAL, fontsize=8.2,
            fontweight='bold', ha='center')
    ax.text(0.0, 1.32, r'peaks at $\sqrt{2}$',
            color=CRIMSON, fontsize=7.5, ha='center', fontweight='bold')

    ax.set_xlim(-math.pi, math.pi)
    ax.set_ylim(-0.04, 2.04)
    ax.set_yticks([0.0, 0.4, 0.8, 1.0, 1.4])
    ax.set_xticks([-math.pi, -0.5 * math.pi, 0, 0.5 * math.pi, math.pi])
    ax.set_xticklabels([r'$-\pi$', r'$-\pi/2$', r'$0$', r'$\pi/2$', r'$\pi$'])
    ax.set_xlabel(r'circle coordinate $t$ ($z = e^{it}$)')
    ax.set_ylabel('modulus')
    ax.grid(True, color=GRID_COL, lw=0.6)
    ax.legend(loc='upper center', frameon=True,
              facecolor='white', edgecolor=GRID_COL, framealpha=0.95, ncol=1,
              borderpad=0.28, handlelength=1.4, fontsize=7.1)
    ax.set_title(r'C   Real vs. complex scalars (Sec. 6)', loc='left',
                 fontweight='bold', color=NAVY, pad=6)

    fig.subplots_adjust(left=0.02, right=0.99, top=0.88, bottom=0.17)
    fig.savefig(OUT_DIR / 'hero_complex_hardy_quotient.png', dpi=300)
    plt.close(fig)


def make_body_figure() -> None:
    fig, axes = plt.subplots(
        1, 2, figsize=(8.8, 2.70), dpi=300,
        gridspec_kw={'wspace': 0.28},
    )
    fig.patch.set_facecolor('white')

    # --- Panel A: Theorem 3 localization envelope ---
    ax = axes[0]
    ax.set_facecolor(LIGHT_BG)
    eta = 0.05
    s = np.linspace(0.0, 0.62, 2000)
    exact_env = np.sqrt(1.0 - s * s) + 2.0 * eta * s
    quad_env = 1.0 - 0.5 * s * s + 2.0 * eta * s

    ax.axvspan(0.0, 6.0 * eta, color=TEAL, alpha=0.11)
    ax.axvline(6.0 * eta, color=TEAL, ls=':', lw=1.2)
    ax.axhline(1.0 + 2.0 * eta * eta, color=CRIMSON, ls='--', lw=1.0)
    ax.axhline(1.0 - 6.0 * eta * eta, color=AMBER, ls='--', lw=1.0)

    ax.plot(s, quad_env, color=SLATE, ls='-.', lw=1.25,
            label=r'$1 - s^2/2 + 2\eta s$')
    ax.plot(s, exact_env, color=NAVY, lw=2.0,
            label=r'$\sqrt{1-s^2} + 2\eta s$')

    ax.text(0.15, 0.942, 'near arc\n' + r'$s < 6\eta$',
            color=TEAL, fontsize=7.8, fontweight='bold', ha='center')
    ax.annotate(r'$1 - 6\eta^2$ far-arc cap',
                xy=(0.50, 1.0 - 6.0 * eta * eta),
                xytext=(0.51, 0.958),
                ha='center', fontsize=7.6, fontweight='bold', color=AMBER,
                arrowprops=dict(arrowstyle='->', color=AMBER, lw=0.9))
    ax.text(0.42, 1.012, r'peak $\leq 1 + 2\eta^2$',
            color=CRIMSON, fontsize=7.6, ha='center', fontweight='bold')

    ax.set_xlim(0.0, 0.62)
    ax.set_ylim(0.84, 1.032)
    ax.set_xlabel(r'$s = |\sin(t/2)|$ ($\eta = 1/20$)')
    ax.set_ylabel(r'upper bound on $\|\varphi(e^{it})\|$')
    ax.grid(True, color=GRID_COL, lw=0.6)
    ax.legend(loc='lower left', frameon=True, facecolor='white',
              edgecolor=GRID_COL, framealpha=0.94)
    ax.set_title(r'A   Arc localization of $\varphi(z)$ (Thm. 5)',
                 loc='left', fontweight='bold', color=NAVY, pad=6)

    # --- Panel B: Complex l_1^2(C) half-disc boundary example ---
    ax = axes[1]
    ax.set_facecolor(LIGHT_BG)
    n_pts = 8192
    t = -math.pi + 2.0 * math.pi * (np.arange(n_pts) + 0.5) / n_pts
    z = np.exp(1j * t)
    h = 1j * (1.0 + z) / (1.0 - z)
    root = np.sqrt(h.real + 0j)
    sigma = 0.5 * (root - 1.0) / (root + 1.0)
    w = outer_from_modulus(1.0 / (np.abs(1.0 + sigma) + np.abs(1.0 - sigma)))
    f1, f2 = (1.0 + sigma) * w, (1.0 - sigma) * w

    # Shade E (where sigma is real: t in (-pi, 0))
    ax.axvspan(-math.pi, 0.0, color=TEAL, alpha=0.10,
               label=r'real arc $E$ ($m(E)=1/2$)')
    ax.plot(t, np.abs(f1) + np.abs(f2), color=CRIMSON, ls='--', lw=1.4,
            label=r'$|f_1| + |f_2| \equiv 1$')
    ax.plot(t, np.abs(f1), color=NAVY, lw=1.7, label=r'$|f_1(e^{it})|$')
    ax.plot(t, np.abs(f2), color=AMBER, lw=1.7, label=r'$|f_2(e^{it})|$')

    ax.set_xlim(-math.pi, math.pi)
    ax.set_ylim(0.0, 1.15)
    ax.set_xticks([-math.pi, -0.5 * math.pi, 0, 0.5 * math.pi, math.pi])
    ax.set_xticklabels([r'$-\pi$', r'$-\pi/2$', r'$0$', r'$\pi/2$', r'$\pi$'])
    ax.set_xlabel(r'circle coordinate $t$ ($z = e^{it}$)')
    ax.set_ylabel('coordinate modulus')
    ax.grid(True, color=GRID_COL, lw=0.6)
    ax.legend(loc='lower center', frameon=True, facecolor='white',
              edgecolor=GRID_COL, framealpha=0.95, ncol=2, borderpad=0.3,
              columnspacing=0.9, handlelength=1.4, fontsize=7.2)
    ax.set_title(r'B   Rank-two attainment into $\ell_1^2(\mathbb{C})$ (Sec. 6)',
                 loc='left', fontweight='bold', color=NAVY, pad=6)

    fig.subplots_adjust(left=0.07, right=0.99, top=0.88, bottom=0.17)
    fig.savefig(OUT_DIR / 'theorem3_localization.png', dpi=300)
    plt.close(fig)


def make_lp_figure() -> None:
    fig, axes = plt.subplots(
        1, 2, figsize=(8.8, 2.70), dpi=300,
        gridspec_kw={'wspace': 0.28},
    )
    fig.patch.set_facecolor('white')

    # --- Panel A: Dual profile |u_1| + |u_2| on S_{l_q^2} for selected p ---
    ax = axes[0]
    ax.set_facecolor(LIGHT_BG)
    s = np.linspace(0.0, 1.0, 1001)
    palette = [
        (4.0 / 3.0, r'$p = 4/3$', CRIMSON, '-'),
        (2.0, r'$p = 2$', NAVY, '-'),
        (4.0, r'$p = 4$', AMBER, '-.'),
        (8.0, r'$p = 8$', SLATE, ':'),
    ]
    for p, lbl, col, ls in palette:
        q = p / (p - 1.0)
        vals = s ** (1.0 / q) + (1.0 - s) ** (1.0 / q)
        ax.plot(s, vals, color=col, ls=ls, lw=1.7, label=lbl)
    ax.axhline(1.0, color=TEAL, ls='--', lw=1.1, label=r'lower bound $= 1$')

    ax.scatter([0.0, 1.0], [1.0, 1.0], color=TEAL, s=28, zorder=5)
    ax.scatter([0.5], [2.0 ** 0.75], color=CRIMSON, s=24, zorder=5)
    ax.scatter([0.5], [math.sqrt(2.0)], color=NAVY, s=24, zorder=5)
    ax.annotate(r'$2^{1/p}$ peak', xy=(0.5, 2.0 ** 0.75), xytext=(0.66, 1.74),
                fontsize=7.6, fontweight='bold', color=CRIMSON,
                arrowprops=dict(arrowstyle='->', color=CRIMSON, lw=0.85))

    ax.set_xlim(-0.03, 1.03)
    ax.set_ylim(0.88, 2.12)
    ax.set_xticks([0.0, 0.25, 0.5, 0.75, 1.0])
    ax.set_xlabel(r'dual mass share $t = |u_1|^q \in [0,1]$')
    ax.set_ylabel(r'$\|u_1 + u_2 z\|_\infty = |u_1| + |u_2|$')
    ax.grid(True, color=GRID_COL, lw=0.6)
    ax.legend(loc='upper center', frameon=True, facecolor='white',
              edgecolor=GRID_COL, framealpha=0.95, ncol=3, borderpad=0.28,
              columnspacing=0.9, handlelength=1.4, fontsize=7.0)
    ax.set_title(r'A   Dual profile on $S_{\ell_q^2}$ ($1<p<\infty$)',
                 loc='left', fontweight='bold', color=NAVY, pad=6)

    # --- Panel B: Norm 2^{1/p}, exact distance 1, and relative gap 2^{-1/p} ---
    ax = axes[1]
    ax.set_facecolor(LIGHT_BG)
    ps = np.linspace(1.04, 12.0, 600)
    norms = 2.0 ** (1.0 / ps)
    rel_gap = 2.0 ** (-1.0 / ps)

    ax.plot(ps, norms, color=NAVY, lw=2.0,
            label=r'$\|T_0\|_{X\to\ell_p^2} = 2^{1/p}$')
    ax.axhline(1.0, color=TEAL, ls='--', lw=1.4,
               label=r'$\mathrm{dist}(T_0,\mathrm{NA}) = 1$ ($1<p<\infty$)')
    ax.plot(ps, rel_gap, color=CRIMSON, ls='-.', lw=1.7,
            label=r'relative gap $\mathrm{dist}/\|T_0\| = 2^{-1/p}$')

    sample_ps = [4.0 / 3.0, 1.5, 2.0, 3.0, 4.0, 8.0]
    ax.scatter(sample_ps, [2.0 ** (1.0 / p) for p in sample_ps],
               color=NAVY, s=24, zorder=5)
    ax.scatter(sample_ps, [2.0 ** (-1.0 / p) for p in sample_ps],
               color=CRIMSON, s=22, zorder=5)

    ax.set_xlim(1.0, 12.2)
    ax.set_ylim(0.46, 2.05)
    ax.set_xticks([1, 2, 4, 6, 8, 10, 12])
    ax.set_xlabel(r'exponent $p \in (1,\infty)$')
    ax.set_ylabel('norm / distance / ratio')
    ax.grid(True, color=GRID_COL, lw=0.6)
    ax.legend(loc='upper right', frameon=True, facecolor='white',
              edgecolor=GRID_COL, framealpha=0.95, borderpad=0.3,
              handlelength=1.5, fontsize=7.0)
    ax.set_title(r'B   Norm and distance across $\ell_p^2(\mathbb{C})$',
                 loc='left', fontweight='bold', color=NAVY, pad=6)

    fig.subplots_adjust(left=0.07, right=0.99, top=0.88, bottom=0.17)
    fig.savefig(OUT_DIR / 'lp_family_gap.png', dpi=300)
    plt.close(fig)


def main() -> None:
    make_hero()
    make_lp_figure()
    make_body_figure()


if __name__ == '__main__':
    main()
