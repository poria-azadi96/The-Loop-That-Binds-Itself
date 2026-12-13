"""Generate Figure 2: Slow-Fast Phase Topology, Fenichel Separatrix, Bifurcation, and Energetic Landscape."""

from __future__ import annotations

import numpy as np
from scipy.integrate import quad, solve_ivp
import matplotlib.pyplot as plt
from mpl_toolkits.axes_grid1.inset_locator import inset_axes

from plot_style import PALETTE, save_figure, setup_pub_style


# Benchmark model parameters for Section 2.4
KM = 1.0
DX = 1.0
KW = 1.0
GAM = 1.0
ETA = 2.0
S_SUPER = 3.0
EPS = 0.08

# Energetic parameters for Panel D
ALPHA_THETA = 1.0
MU_X = 4.0  # eta_th = (alpha_theta * eta) / mu_x = 0.5 < 1


def x_star(theta: np.ndarray | float, s: float = S_SUPER) -> np.ndarray | float:
    return (s * theta) / ((KM + theta) * (DX + KW * theta))


def dx_star_dtheta(theta: float, s: float = S_SUPER) -> float:
    return s * (DX * KM - KW * theta ** 2) / ((KM + theta) * (DX + KW * theta)) ** 2


def equilibrium_roots(s: float) -> tuple[float, float]:
    disc = (ETA * KW * s - GAM * (DX + KW * KM)) ** 2 - 4.0 * GAM ** 2 * DX * KW * KM
    if disc < 0.0:
        return np.nan, np.nan
    b = ETA * KW * s - GAM * (DX + KW * KM)
    sq = float(np.sqrt(disc))
    return (b - sq) / (2.0 * GAM * KW), (b + sq) / (2.0 * GAM * KW)


def ode_rhs(t: float, y: np.ndarray, s: float = S_SUPER, eps: float = EPS) -> list[float]:
    x, th = float(y[0]), float(y[1])
    dx = s * th / (KM + th) - DX * x - KW * th * x
    dth = eps * (ETA * KW * th * x - GAM * th)
    return [dx, dth]


def compute_exact_stable_manifold(
    x_req: float, th_crit: float, s: float = S_SUPER, eps: float = EPS
) -> tuple[np.ndarray, np.ndarray]:
    """Compute exact 1D stable manifold W^s(P_saddle) via high-accuracy backward integration."""
    a = DX + KW * th_crit
    b = a * dx_star_dtheta(th_crit, s=s)
    c = ETA * KW * th_crit
    lam_minus = (-a - np.sqrt(a ** 2 + 4.0 * eps * b * c)) / 2.0
    vec = np.array([1.0, eps * c / lam_minus], dtype=float)
    vec /= np.linalg.norm(vec)

    def stop_bounds(t: float, y: np.ndarray) -> float:
        x, th = y
        margin = min(x + 0.02, 1.02 - x, th + 0.02, 4.35 - th)
        return float(margin)

    stop_bounds.terminal = True
    stop_bounds.direction = -1

    def rhs_back(t: float, y: np.ndarray) -> list[float]:
        dx, dth = ode_rhs(t, y, s=s, eps=eps)
        return [-dx, -dth]

    p0 = np.array([x_req, th_crit], dtype=float)
    delta = 1e-5

    sol_plus = solve_ivp(
        rhs_back, (0.0, 20.0), p0 + delta * vec, method="DOP853",
        rtol=1e-11, atol=1e-13, events=stop_bounds, max_step=0.02
    )
    sol_minus = solve_ivp(
        rhs_back, (0.0, 20.0), p0 - delta * vec, method="DOP853",
        rtol=1e-11, atol=1e-13, events=stop_bounds, max_step=0.02
    )

    x_ws = np.concatenate([sol_minus.y[0][::-1], [x_req], sol_plus.y[0]])
    th_ws = np.concatenate([sol_minus.y[1][::-1], [th_crit], sol_plus.y[1]])

    # Sort strictly by x and clip to plotting box x in [0, 1]
    order = np.argsort(x_ws)
    x_sorted, th_sorted = x_ws[order], th_ws[order]
    mask = (x_sorted >= -0.005) & (x_sorted <= 1.005)
    return x_sorted[mask], th_sorted[mask]


def v_bio_closed_form(theta: np.ndarray | float, s: float) -> np.ndarray | float:
    """Exact closed-form effective viability potential V_bio(theta; s) on M_0."""
    th = np.asarray(theta, dtype=float)
    if np.isclose(DX, KW * KM):
        integral_part = (1.0 / KW) * (
            th - 2.0 * KM * np.log(1.0 + th / KM) + (KM * th) / (KM + th)
        )
    else:
        diff = DX - KW * KM
        integral_part = (
            th / KW
            + (KM ** 2 / diff) * np.log(1.0 + th / KM)
            - (DX ** 2 / (KW ** 2 * diff)) * np.log(1.0 + KW * th / DX)
        )
    return 0.5 * GAM * th ** 2 - ETA * KW * s * integral_part


def verify_potential_quadrature() -> float:
    """Verify closed-form V_bio against adaptive Gaussian quadrature to machine precision."""
    max_err = 0.0
    for s_val in [1.4, S_SUPER]:
        for th_val in [0.1, 0.268, 1.0, 2.5, 3.732, 4.0]:
            val_quad, _ = quad(
                lambda u: ETA * KW * u * float(x_star(u, s=s_val)),
                0.0, th_val, epsabs=1e-13, epsrel=1e-13
            )
            v_num = 0.5 * GAM * th_val ** 2 - val_quad
            v_ana = float(v_bio_closed_form(th_val, s=s_val))
            max_err = max(max_err, abs(v_num - v_ana))
    assert max_err < 1e-11, f"Quadrature verification failed: max_err={max_err}"
    return max_err


def main() -> None:
    setup_pub_style()
    quad_err = verify_potential_quadrature()
    print(f"[fig2] Closed-form V_bio vs scipy.integrate.quad max_err = {quad_err:.3e}")

    x_req = GAM / (ETA * KW)
    s_crit = x_req * (np.sqrt(DX) + np.sqrt(KW * KM)) ** 2
    th_max = np.sqrt(DX * KM / KW)
    th_crit, th_dks = equilibrium_roots(S_SUPER)

    fig, axes = plt.subplots(2, 2, figsize=(13.5, 10.5))
    plt.subplots_adjust(hspace=0.30, wspace=0.25)
    ax_a, ax_b = axes[0, 0], axes[0, 1]
    ax_c, ax_d = axes[1, 0], axes[1, 1]

    # =========================================================================
    # PANEL A: Full 2D Phase Portrait & Fenichel Separatrix
    # =========================================================================
    th_grid = np.linspace(0.03, 4.25, 220)
    x_grid = np.linspace(0.0, 1.0, 180)
    TH, X = np.meshgrid(th_grid, x_grid)
    U_th = EPS * (ETA * KW * TH * X - GAM * TH)
    V_x = S_SUPER * TH / (KM + TH) - DX * X - KW * TH * X
    ax_a.streamplot(
        th_grid, x_grid, U_th, V_x, color="#9e9e9e", density=1.05,
        linewidth=0.75, arrowsize=0.95, zorder=1
    )

    th_curve = np.linspace(0.0, 4.25, 500)
    x_curve = x_star(th_curve, s=S_SUPER)
    ax_a.plot(th_curve, x_curve, color=PALETTE["green"], lw=2.4,
              label=r"Slow manifold $\mathcal{M}_0: x^*(\theta)$", zorder=4)
    ax_a.axhline(x_req, color=PALETTE["slate"], ls=":", lw=1.4,
                 label=r"Derived setpoint $x_{\mathrm{req}} = \gamma/(\eta k_w)$", zorder=3)

    x_ws, th_ws = compute_exact_stable_manifold(x_req, th_crit, s=S_SUPER, eps=EPS)
    x_lin = np.linspace(0.0, 1.0, 200)
    slope_corr = -EPS * (ETA * KW * th_crit) / (DX + KW * th_crit)
    th_fenichel = th_crit + slope_corr * (x_lin - x_req)

    # Shade extinction vs viable basin using exact W^s boundary
    ax_a.fill_betweenx(x_ws, 0.0, th_ws, color=PALETTE["rose"], alpha=0.24,
                       label=r"Extinction basin $\mathcal{B}_{\mathrm{extinct}}$", zorder=0)
    ax_a.fill_betweenx(x_ws, th_ws, 4.25, color=PALETTE["mint"], alpha=0.18,
                       label=r"Viable kernel $\mathcal{K}_v(s)$", zorder=0)

    ax_a.plot(th_ws, x_ws, color=PALETTE["crimson"], lw=2.3,
              label=r"Exact $W^s(P_{\mathrm{saddle}})$", zorder=5)
    ax_a.plot(th_fenichel, x_lin, color=PALETTE["navy"], ls="--", lw=1.8,
              label=r"First-order Fenichel separatrix", zorder=5)

    # Representative full 2D trajectories
    for (x0, th0), col, lbl in [
        ((0.08, 0.37), PALETTE["teal"], "2D trajectory (viable)"),
        ((0.94, 0.56), PALETTE["teal"], None),
        ((0.88, 0.19), PALETTE["amber"], "2D trajectory (collapse)"),
    ]:
        sol = solve_ivp(
            lambda t, y: ode_rhs(t, y, s=S_SUPER, eps=EPS),
            (0.0, 120.0), [x0, th0], method="DOP853", rtol=1e-9, atol=1e-11, max_step=0.25
        )
        ax_a.plot(sol.y[1], sol.y[0], color=col, lw=1.7, ls="-.", alpha=0.95, label=lbl, zorder=4)
        ax_a.scatter([th0], [x0], color=col, s=26, zorder=6)

    ax_a.scatter([th_crit], [x_req], color="black", s=65, zorder=7)
    ax_a.scatter([th_dks], [x_req], color=PALETTE["green"], edgecolor="black", s=85, zorder=7)
    ax_a.annotate(r"$P_{\mathrm{saddle}}$", xy=(th_crit, x_req),
                  xytext=(th_crit + 0.18, x_req - 0.12),
                  arrowprops=dict(arrowstyle="->", lw=1.0, color="black"),
                  fontsize=9.5, fontweight="bold", zorder=8)
    ax_a.annotate(r"DKS Attractor", xy=(th_dks, x_req),
                  xytext=(th_dks - 1.10, 0.61),
                  arrowprops=dict(arrowstyle="->", lw=1.0, color=PALETTE["green"]),
                  fontsize=9.3, fontweight="bold", color=PALETTE["green"], zorder=8)

    # Zoom inset showing exact W^s vs first-order Fenichel approximation near P_saddle
    ax_ins = inset_axes(
        ax_a, width="100%", height="100%",
        bbox_to_anchor=(0.51, 0.11, 0.44, 0.30), bbox_transform=ax_a.transAxes, loc="center"
    )
    ax_ins.fill_betweenx(x_ws, 0.18, th_ws, color=PALETTE["rose"], alpha=0.24)
    ax_ins.fill_betweenx(x_ws, th_ws, 0.36, color=PALETTE["mint"], alpha=0.18)
    ax_ins.plot(th_ws, x_ws, color=PALETTE["crimson"], lw=2.0)
    ax_ins.plot(th_fenichel, x_lin, color=PALETTE["navy"], ls="--", lw=1.7)
    ax_ins.scatter([th_crit], [x_req], color="black", s=38, zorder=7)
    ax_ins.set_xlim(0.21, 0.34)
    ax_ins.set_ylim(0.0, 1.0)
    ax_ins.set_xticks([0.22, 0.27, 0.32])
    ax_ins.text(0.335, 0.92, r"Zoom near $P_{\mathrm{saddle}}$",
                ha="right", va="top", fontsize=7.8, fontweight="bold",
                bbox=dict(boxstyle="round,pad=0.18", facecolor="white", edgecolor="#cccccc", alpha=0.9))
    ax_ins.tick_params(labelsize=7.3)
    ax_ins.grid(True, alpha=0.45)

    ax_a.set_xlim(0.0, 4.25)
    ax_a.set_ylim(0.0, 1.22)
    ax_a.set_xlabel(r"Catalytic Constraint $\theta$")
    ax_a.set_ylabel(r"Metabolic Precursor $x$")
    ax_a.set_title(r"A: Full 2D Phase Portrait & Fenichel Separatrix ($\varepsilon = 0.08$)", pad=8)
    ax_a.grid(True)
    ax_a.legend(loc="upper right", fontsize=7.5, framealpha=0.94, ncol=1)

    # =========================================================================
    # PANEL B: Saddle-Node Bifurcation Diagram vs. Viability Margin mu_v
    # =========================================================================
    mu_sub = np.linspace(0.0, 1.0, 120)
    mu_sup = np.linspace(1.0, 2.5, 300)
    s_sup = mu_sup * s_crit
    crit_branch = np.array([equilibrium_roots(sv)[0] for sv in s_sup])
    dks_branch = np.array([equilibrium_roots(sv)[1] for sv in s_sup])

    ax_b.axvspan(0.0, 1.0, color=PALETTE["rose"], alpha=0.14)
    ax_b.axvspan(1.0, 2.5, color=PALETTE["mint"], alpha=0.14)
    ax_b.axvline(1.0, color=PALETTE["slate"], ls=":", lw=1.4)

    ax_b.plot(np.linspace(0.0, 2.5, 100), np.zeros(100), color=PALETTE["charcoal"], lw=2.3,
              label=r"Thermodynamic death $\theta_0^* = 0$ (stable)")
    ax_b.plot(mu_sup, dks_branch, color=PALETTE["green"], lw=2.6,
              label=r"Living DKS attractor $\theta_{\mathrm{DKS}}(\mu_v)$ (stable)")
    ax_b.plot(mu_sup, crit_branch, color=PALETTE["crimson"], ls="--", lw=2.2,
              label=r"Viability threshold $\theta_{\mathrm{crit}}(\mu_v)$ (saddle)")
    ax_b.scatter([1.0], [th_max], color=PALETTE["amber"], edgecolor="black", s=75, zorder=7)

    ax_b.annotate(
        f"Saddle-node fold\n" + r"$(\mu_v = 1,\ \theta_{\max} = %.1f)$" % th_max,
        xy=(1.0, th_max), xytext=(1.22, th_max + 0.85),
        arrowprops=dict(arrowstyle="->", lw=1.1, color=PALETTE["charcoal"]),
        fontsize=9.0, fontweight="bold"
    )
    ax_b.text(0.48, 3.55, r"Subcritical ($\mathcal{K}_v = \emptyset$)" + "\n" + r"Global 2D collapse",
              ha="center", fontsize=9.2, color=PALETTE["crimson"], fontweight="bold")
    ax_b.text(1.72, 4.65, r"Supercritical ($\mathcal{K}_v \neq \emptyset$)",
              ha="center", fontsize=9.2, color=PALETTE["green"], fontweight="bold")

    ax_b.set_xlim(0.0, 2.5)
    ax_b.set_ylim(-0.25, 6.4)
    ax_b.set_xlabel(r"Dimensionless Viability Margin $\mu_v(s) = s / s_{\mathrm{crit}}$")
    ax_b.set_ylabel(r"Equilibrium Catalytic Stock $\theta^*$")
    ax_b.set_title(r"B: Saddle-Node Organizational Bifurcation", pad=8)
    ax_b.grid(True)
    ax_b.legend(loc="upper left", fontsize=8.3, framealpha=0.93)

    # =========================================================================
    # PANEL C: Effective Viability Potential V_eff(theta) on Slow Manifold M_0
    # =========================================================================
    th_p = np.linspace(0.0, 4.15, 500)
    r_ext_auto = 1.5
    v_auto_maint = 0.5 * GAM * th_p ** 2 - r_ext_auto * th_p
    v_auto_unmaint = 0.5 * GAM * th_p ** 2
    v_sub = v_bio_closed_form(th_p, s=0.7 * s_crit)
    v_sup = v_bio_closed_form(th_p, s=S_SUPER)

    v_crit_val = float(v_bio_closed_form(th_crit, s=S_SUPER))
    v_dks_val = float(v_bio_closed_form(th_dks, s=S_SUPER))

    ax_c.axhline(0.0, color="#cccccc", lw=0.9, zorder=0)
    ax_c.plot(th_p, v_auto_unmaint, color=PALETTE["slate"], ls=":", lw=1.6,
              label=r"Unmaintained machine ($\eta = 0,\ \mathcal{R}_{\mathrm{ext}} = 0$)")
    ax_c.plot(th_p, v_auto_maint, color=PALETTE["charcoal"], ls="-.", lw=2.1,
              label=r"Maintained machine ($\eta = 0,\ \mathcal{R}_{\mathrm{ext}} = 1.5$)")
    ax_c.plot(th_p, v_sub, color=PALETTE["amber"], ls="--", lw=2.1,
              label=r"Subcritical protocell ($\mu_v = 0.7 < 1$)")
    ax_c.plot(th_p, v_sup, color=PALETTE["green"], lw=2.7,
              label=r"Autonomous protocell ($\mu_v = 1.5 > 1$)")

    ax_c.scatter([0.0], [0.0], color=PALETTE["charcoal"], s=55, zorder=6)
    ax_c.scatter([th_crit], [v_crit_val], color=PALETTE["crimson"], s=65, zorder=6)
    ax_c.scatter([th_dks], [v_dks_val], color=PALETTE["green"], edgecolor="black", s=80, zorder=6)

    ax_c.annotate("Death well\n" + r"$(\theta = 0)$", xy=(0.0, 0.0), xytext=(0.08, -1.35),
                  arrowprops=dict(arrowstyle="->", lw=1.0, color=PALETTE["charcoal"]),
                  fontsize=8.6, fontweight="bold")
    ax_c.annotate("Viability barrier\n" + r"$\theta_{\mathrm{crit}}$",
                  xy=(th_crit, v_crit_val), xytext=(th_crit + 0.35, v_crit_val + 0.72),
                  arrowprops=dict(arrowstyle="->", lw=1.0, color=PALETTE["crimson"]),
                  fontsize=8.6, color=PALETTE["crimson"], fontweight="bold")
    ax_c.annotate("Living DKS well " + r"($\theta_{\mathrm{DKS}}$)",
                  xy=(th_dks, v_dks_val), xytext=(th_dks - 1.35, -2.14),
                  arrowprops=dict(arrowstyle="->", lw=1.0, color=PALETTE["green"]),
                  fontsize=8.6, color=PALETTE["green"], fontweight="bold")

    # Barrier depth double arrow ΔV_life(s) > 0
    x_bar = th_dks - 0.18
    ax_c.plot([th_crit, x_bar + 0.08], [v_crit_val, v_crit_val], color=PALETTE["crimson"], ls=":", lw=1.0)
    ax_c.annotate(
        "", xy=(x_bar, v_dks_val), xytext=(x_bar, v_crit_val),
        arrowprops=dict(arrowstyle="<->", lw=1.6, color=PALETTE["navy"])
    )
    delta_v = v_crit_val - v_dks_val
    ax_c.text(x_bar - 0.08, 0.5 * (v_crit_val + v_dks_val) + 0.05,
              rf"$\Delta V_{{\mathrm{{life}}}}(s) = {delta_v:.2f} > 0$",
              ha="right", va="center", fontsize=8.8, color=PALETTE["navy"], fontweight="bold")

    ax_c.set_xlim(-0.1, 4.15)
    ax_c.set_ylim(-2.38, 2.85)
    ax_c.set_xlabel(r"Catalytic Constraint $\theta$")
    ax_c.set_ylabel(r"Effective Potential $V_{\mathrm{eff}}(\theta)$ on $\mathcal{M}_0$")
    ax_c.set_title(r"C: Effective Lyapunov Landscape (Convex vs. Double-Well)", pad=8)
    ax_c.grid(True)
    ax_c.legend(loc="upper left", fontsize=8.0, framealpha=0.93)

    # =========================================================================
    # PANEL D: Thermodynamic Power Balance & Metabolic Dissipation Floor
    # =========================================================================
    th_d = np.linspace(0.0, 4.2, 500)
    x_d = x_star(th_d, s=S_SUPER)
    p_int = ALPHA_THETA * ETA * KW * th_d * x_d
    p_decay = ALPHA_THETA * GAM * th_d
    p_met = MU_X * KW * th_d * x_d

    ax_d.fill_between(
        th_d, p_int, p_met, color=PALETTE["navy"], alpha=0.10,
        label=r"Entropy dissipation $T\dot{\Sigma}_{\mathrm{work}} = (1{-}\eta_{\mathrm{th}})P_{\mathrm{met}}$"
    )
    mask_surplus = (th_d >= th_crit) & (th_d <= th_dks)
    ax_d.fill_between(
        th_d[mask_surplus], p_decay[mask_surplus], p_int[mask_surplus],
        color=PALETTE["mint"], alpha=0.35,
        label=r"Self-sustaining power surplus ($P_{\mathrm{int}} > P_{\mathrm{decay}}$)"
    )

    ax_d.plot(th_d, p_met, color=PALETTE["navy"], lw=2.3,
              label=r"Total metabolic power $P_{\mathrm{met}}(\theta) = \mu_x k_w \theta x^*(\theta)$")
    ax_d.plot(th_d, p_int, color=PALETTE["green"], lw=2.3,
              label=r"Internal fabrication power $P_{\mathrm{int}} = \eta_{\mathrm{th}} P_{\mathrm{met}}$")
    ax_d.plot(th_d, p_decay, color=PALETTE["crimson"], ls="--", lw=2.0,
              label=r"Constraint decay power $P_{\mathrm{decay}}(\theta) = \alpha_\theta \gamma \theta$")

    p_int_dks = float(ALPHA_THETA * GAM * th_dks)
    p_met_dks = float(MU_X * KW * th_dks * x_req)
    ax_d.plot([th_dks, th_dks], [0.0, p_met_dks], color=PALETTE["slate"], ls=":", lw=1.2)
    ax_d.scatter([th_dks], [p_int_dks], color=PALETTE["green"], edgecolor="black", s=70, zorder=6)
    ax_d.scatter([th_dks], [p_met_dks], color=PALETTE["navy"], edgecolor="black", s=70, zorder=6)

    ax_d.annotate(
        rf"$P_{{\mathrm{{int}}}}^* = P_{{\mathrm{{decay}}}}^* = {p_int_dks:.2f}$",
        xy=(th_dks, p_int_dks), xytext=(2.18, 4.45),
        arrowprops=dict(arrowstyle="->", lw=1.0, color=PALETTE["green"]),
        fontsize=8.6, color=PALETTE["green"], fontweight="bold"
    )
    ax_d.annotate(
        rf"DKS metabolic floor" + "\n" + rf"$P_{{\mathrm{{met}}}}^* = {p_met_dks:.2f}$",
        xy=(th_dks, p_met_dks), xytext=(3.48, 8.85),
        ha="center",
        arrowprops=dict(arrowstyle="->", lw=1.0, color=PALETTE["navy"]),
        fontsize=8.3, color=PALETTE["navy"], fontweight="bold"
    )
    ax_d.text(
        1.52, 0.45,
        r"Automation ($\eta_{\mathrm{th}} = 0$): $P_{\mathrm{int}} \equiv 0$, $P_{\mathrm{ext}} = P_{\mathrm{decay}}$",
        fontsize=7.9, color=PALETTE["charcoal"],
        bbox=dict(boxstyle="round,pad=0.32", facecolor="#f7f7f7", edgecolor="#cccccc")
    )

    ax_d.set_xlim(0.0, 4.2)
    ax_d.set_ylim(0.0, 10.6)
    ax_d.set_xlabel(r"Catalytic Constraint $\theta$")
    ax_d.set_ylabel(r"Thermodynamic Power (free-energy units / time)")
    ax_d.set_title(r"D: Thermodynamic Power Balance ($\eta_{\mathrm{th}} = 0.5 < 1,\ \mu_v = 1.5$)", pad=8)
    ax_d.grid(True)
    ax_d.legend(loc="upper left", fontsize=7.9, framealpha=0.94)

    pdf_path, png_path = save_figure(fig, "fig2_phase_bifurcation_landscape")
    print(f"[fig2] Saved {pdf_path} and {png_path}")


if __name__ == "__main__":
    main()
