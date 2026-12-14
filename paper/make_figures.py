"""
Generate publication-quality vector PDF figures for paper/main.tex:
  1) paper/figures/fig_phase_diagram.pdf
  2) paper/figures/fig_theta_and_bifurcation.pdf
"""

import os
import numpy as np
import mpmath as mp
from scipy.optimize import brentq
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.labelsize": 11,
    "axes.titlesize": 11,
    "legend.fontsize": 8.5,
    "xtick.labelsize": 9.5,
    "ytick.labelsize": 9.5,
    "text.usetex": False,
    "mathtext.fontset": "cm",
})

OUT_DIR = "/srv/work/lenovo-ym/gem24-classic-r1/repo/paper/figures"
os.makedirs(OUT_DIR, exist_ok=True)


def make_phase_diagram():
    u_frac = np.linspace(0.22, 1.0, 400)
    u = u_frac * np.pi
    t = u / 2.0

    p_loc = 3.0 / np.sin(t) ** 2
    # k = 3 and k = 4 curves
    def pk_curve(k, t_arr):
        num = (k**2 - 1) * (k**2 * np.sin(t_arr)**2 - np.sin(k * t_arr)**2)
        den = (np.sin(k * t_arr) * np.cos(t_arr) - k * np.cos(k * t_arr) * np.sin(t_arr))**2
        return np.where(den > 1e-12, num / np.maximum(den, 1e-12), np.nan)

    p3 = pk_curve(3, t)
    p4 = pk_curve(4, t)

    # Needle threshold p_needle(u)
    p_needle = np.empty_like(u)
    for idx, uv in enumerate(u):
        def f(pv):
            return 2 * ((np.pi - uv) * uv**pv + uv**(pv + 1) / (pv + 1)) - 2 * np.pi * (2 * np.sin(uv / 2))**pv
        hi = 5.0
        while f(hi) < 0:
            hi *= 1.5
        p_needle[idx] = brentq(f, 2.0, hi)

    u_star = 2.071124505579257
    p_star = 3.0 / np.sin(u_star / 2.0) ** 2
    u_tri = 2.0 * np.arcsin(np.sqrt(15.0 / 19.0))
    p_tri = 19.0 / 5.0

    fig, ax = plt.subplots(figsize=(6.6, 4.3))
    # Shaded regions
    ax.axhspan(0, 2.0, color="#d8f3dc", alpha=0.65, label=r"Global circular maximality ($p \leq 2$, EHL 2006)")
    ax.fill_between(u_frac, p_loc, 13.5, color="#ffd6d6", alpha=0.55,
                    label=r"Local instability: $C^1$ stability fails ($p > p_{\mathrm{loc}}(u)$)")
    mask_first = u <= u_star
    ax.fill_between(u_frac[mask_first], p_needle[mask_first], np.minimum(p_loc[mask_first], 13.5),
                    color="#fff3b0", alpha=0.70,
                    label=r"Needle beats circle below $p_{\mathrm{loc}}(u)$ ($u < u_*$)")

    # Curves
    ax.plot(u_frac, p_loc, color="#c1121f", lw=2.2, label=r"$p_{\mathrm{loc}}(u) = p_2(u) = 3/\sin^2(u/2)$")
    ax.plot(u_frac, p_needle, color="#003049", lw=2.0, ls="-.", label=r"Needle threshold $p_{\mathrm{needle}}(u)$")
    ax.plot(u_frac, p3, color="#7f7f7f", lw=1.2, ls="--", label=r"Higher modes $p_3(u), p_4(u) > p_2(u)$")
    ax.plot(u_frac, p4, color="#7f7f7f", lw=1.0, ls=":")

    # Highlighted exact global segment at u = pi up to p = 3!
    ax.plot([1.0, 1.0], [2.0, 3.0], color="#1b4332", lw=4.0, solid_capstyle="butt", zorder=5,
            label=r"Proved global antipodal maximality ($u=\pi, p \leq 3$)")
    ax.scatter([1.0], [3.0], color="#1b4332", s=50, zorder=6)
    ax.annotate(r"$(u=\pi,\, p_{\mathrm{glob}}=p_{\mathrm{loc}}=3)$",
                xy=(1.0, 3.0), xytext=(0.68, 2.25),
                arrowprops=dict(arrowstyle="->", color="#1b4332", lw=1.1),
                fontsize=8.3, color="#1b4332", fontweight="bold")

    # Crossover point (u_*, p_*)
    ax.scatter([u_star / np.pi], [p_star], color="#003049", s=48, zorder=6)
    ax.annotate(r"Needle crossover $(u_*/\pi \approx 0.659,\, p_* \approx 4.055)$",
                xy=(u_star / np.pi, p_star), xytext=(0.35, 8.6),
                arrowprops=dict(arrowstyle="->", color="#003049", lw=1.1),
                fontsize=8.2, color="#003049")

    # Tricritical point (u_tri, p_tri = 3.8)
    ax.scatter([u_tri / np.pi], [p_tri], color="#7b2cbf", s=55, marker="D", zorder=7)
    ax.annotate(r"Tricritical $(u_{\mathrm{tri}}/\pi \approx 0.697,\, p_{\mathrm{tri}}=19/5)$",
                xy=(u_tri / np.pi, p_tri), xytext=(0.45, 6.2),
                arrowprops=dict(arrowstyle="->", color="#7b2cbf", lw=1.1),
                fontsize=8.2, color="#7b2cbf", fontweight="bold")

    ax.set_xlim(0.22, 1.02)
    ax.set_ylim(0.0, 13.0)
    ax.set_xlabel(r"Chord arc-length fraction $u / \pi$")
    ax.set_ylabel(r"Chord exponent $p$")
    ax.grid(True, alpha=0.25, ls=":")
    ax.legend(loc="upper right", framealpha=0.92, fontsize=7.6)
    fig.tight_layout()
    fig.savefig(os.path.join(OUT_DIR, "fig_phase_diagram.pdf"))
    plt.close(fig)
    print("Saved fig_phase_diagram.pdf")


def make_theta_and_bifurcation():
    mp.mp.dps = 30

    def theta_val(alpha, p):
        C = (1 - alpha**(p + 1)) / (1 - alpha)
        lam = alpha * (1 - alpha**p) / (1 - alpha)
        r_star = (C / (p + 1))**(1 / p)
        def fn(phi):
            r = (1 + alpha) / 2 + (1 - alpha) / 2 * mp.sin(phi)
            dr = (1 - alpha) / 2 * mp.cos(phi)
            f = r * (C - r**p)
            d = f - lam
            return mp.mpf(0) if d <= 0 else lam / (r * mp.sqrt(d * (f + lam))) * dr
        pts = [-mp.pi / 2]
        for mult in [2, 5, 20]:
            if mult * alpha < r_star:
                pts.append(mp.asin((2 * mult * alpha - 1 - alpha) / (1 - alpha)))
        pts.append(mp.asin((2 * r_star - 1 - alpha) / (1 - alpha)))
        pts.append(mp.pi / 2)
        return float(mp.quad(fn, pts) - mp.pi / 2)

    alphas = np.concatenate([np.linspace(0.005, 0.08, 16), np.linspace(0.10, 0.99, 45)])
    th_28 = [theta_val(mp.mpf(str(a)), mp.mpf("2.8")) for a in alphas]
    th_30 = [theta_val(mp.mpf(str(a)), mp.mpf("3.0")) for a in alphas]
    th_305 = [theta_val(mp.mpf(str(a)), mp.mpf("3.05")) for a in alphas]
    th_310 = [theta_val(mp.mpf(str(a)), mp.mpf("3.10")) for a in alphas]

    # Panel (b): bifurcation curves (I(Gamma_eps, p, pi) - I0)/I0 vs eps
    def eval_I_rel(eps_arr, p, N=512):
        s = np.linspace(0, 2 * np.pi, N, endpoint=False)
        freqs = np.fft.fftfreq(N, d=1.0 / N)
        nz = freqs != 0
        I0 = 2 * np.pi * (2.0 ** p)
        out = []
        for eps in eps_arr:
            T = 1j * np.exp(1j * (s + eps * np.cos(2 * s)))
            That = np.fft.fft(T)
            Ghat = np.zeros_like(That)
            Ghat[nz] = That[nz] / (1j * freqs[nz])
            G = np.fft.ifft(Ghat)
            D = np.roll(G, -N // 2) - G
            val = np.sum(np.abs(D) ** p) * (2 * np.pi / N)
            out.append((val - I0) / I0)
        return np.array(out)

    eps_grid = np.linspace(0.0, 0.36, 80)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(8.2, 3.6))

    ax1.axhline(0.0, color="black", lw=0.9, ls="--")
    ax1.plot(alphas, th_28, color="#2a9d8f", lw=1.6, ls=":", label=r"$p = 2.80$")
    ax1.plot(alphas, th_30, color="#1b4332", lw=2.3, label=r"$p = 3.00$ ($\mathcal{P}(\alpha, 3) > \pi/2$)")
    ax1.plot(alphas, th_305, color="#e76f51", lw=1.7, ls="-.", label=r"$p = 3.05$ (crosses $0$)")
    ax1.plot(alphas, th_310, color="#c1121f", lw=1.7, ls="--", label=r"$p = 3.10$ (crosses $0$)")
    ax1.set_xlim(0.0, 1.0)
    ax1.set_ylim(-0.025, 0.045)
    ax1.set_xlabel(r"Radius ratio $\alpha = r_{\min}/r_{\max}$")
    ax1.set_ylabel(r"Period deficit $\mathcal{P}(\alpha, p) - \pi/2$")
    ax1.set_title(r"(a) Period function obstruction at $p = 3$")
    ax1.grid(True, alpha=0.25, ls=":")
    ax1.legend(loc="upper right", fontsize=8.0, framealpha=0.92)

    ax2.axhline(0.0, color="black", lw=0.9, ls="--")
    for pval, col, ls, lab in [
        (2.95, "#2a9d8f", ":", r"$p = 2.95$"),
        (3.00, "#1b4332", "-", r"$p = 3.00$ ($-\frac{34}{225}\varepsilon^4$)"),
        (3.05, "#e76f51", "-.", r"$p = 3.05$ (beats circle)"),
        (3.10, "#c1121f", "--", r"$p = 3.10$ (beats circle)"),
    ]:
        y = eval_I_rel(eps_grid, pval)
        ax2.plot(eps_grid, y * 1000.0, color=col, lw=2.0 if pval == 3.0 else 1.7, ls=ls, label=lab)
    ax2.set_xlim(0.0, 0.36)
    ax2.set_ylim(-2.5, 2.2)
    ax2.set_xlabel(r"Perturbation amplitude $\varepsilon$")
    ax2.set_ylabel(r"$10^3 \cdot [I(\Gamma_\varepsilon, p, \pi) - I(S^1, p, \pi)] / I(S^1, p, \pi)$")
    ax2.set_title(r"(b) Supercritical bifurcation along $\Gamma_\varepsilon$")
    ax2.grid(True, alpha=0.25, ls=":")
    ax2.legend(loc="lower left", fontsize=8.0, framealpha=0.92)

    fig.tight_layout()
    fig.savefig(os.path.join(OUT_DIR, "fig_theta_and_bifurcation.pdf"))
    plt.close(fig)
    print("Saved fig_theta_and_bifurcation.pdf")


if __name__ == "__main__":
    make_phase_diagram()
    make_theta_and_bifurcation()
