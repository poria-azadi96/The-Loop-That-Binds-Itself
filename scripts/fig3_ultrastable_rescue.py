"""Generate Figure 3: Ultrastable Viability Rescue & Scaling Collapse."""

from __future__ import annotations

import numpy as np
import matplotlib.pyplot as plt

from plot_style import PALETTE, save_figure, setup_pub_style


# Section 5.1 / Table 2 exact parameters
KM = 1.0
DX = 1.0
KW = 1.0
GAM = 1.0
ETA0 = 2.0
KAPPA = 1.0  # Curvature of configuration stress sensitivity (kappa in text; alpha in Lean module)

XREQ0 = GAM / (ETA0 * KW)
SMIN = XREQ0 * (np.sqrt(DX) + np.sqrt(KW * KM)) ** 2

# Reference values matching Appendix A.1 (seed=3, N=300, pre-collapse hit & true basin survival)
TABLE2_REF = {
    ("z", 0.01, 0.00): (0.00, 0.00),
    ("z", 0.01, 0.05): (0.16, 0.04),
    ("z", 0.01, 0.10): (0.76, 0.40),
    ("z", 0.01, 0.30): (1.00, 1.00),
    ("z", 0.05, 0.10): (0.28, 0.02),
    ("z", 0.05, 0.30): (0.97, 0.68),
    ("const", 0.01, 0.30): (0.00, 0.00),
    ("const", 0.01, 1.00): (0.00, 0.00),
}


def xreq_z(z: np.ndarray | float) -> np.ndarray | float:
    return XREQ0 * (1.0 + KAPPA * np.asarray(z) ** 2)


def pre_crisis_steady_state(
    s_high: float = 4.0, z0: float = 0.8, dt: float = 0.01
) -> tuple[float, float]:
    """Relax to pre-crisis DKS steady state using closed quadratic roots."""
    eta_init = ETA0 / (1.0 + KAPPA * z0 ** 2)
    b = eta_init * KW * s_high - GAM * (DX + KW * KM)
    disc = b ** 2 - 4.0 * GAM ** 2 * DX * KW * KM
    th_dks = (b + np.sqrt(disc)) / (2.0 * GAM * KW)
    x_dks = float(xreq_z(z0))
    return x_dks, float(th_dks)


def run_monte_carlo(
    sigma: float,
    eps: float,
    gate: str = "z",
    n_runs: int = 300,
    t_final: float = 1200.0,
    dt: float = 0.01,
    z0: float = 0.8,
    s_high: float = 4.0,
    s_crisis: float = 2.6,
    seed: int = 3,
) -> tuple[float, float, float, float, float]:
    """Vectorized Euler-Maruyama solver for the coupled 3D slow-fast SDE with reflection at +-1."""
    rng = np.random.default_rng(seed)

    # Relax identically to Appendix A.2 starting state for exact consistency
    x_val = float(xreq_z(z0))
    th_val = 1.0
    eta_init = ETA0 / (1.0 + KAPPA * z0 ** 2)
    for _ in range(200000):
        dx = s_high * th_val / (KM + th_val) - DX * x_val - KW * th_val * x_val
        dth = 0.02 * (eta_init * KW * th_val * x_val - GAM * th_val)
        x_val += dt * dx
        th_val += dt * dth
    th0_dks = th_val

    x = np.full(n_runs, x_val, dtype=float)
    th = np.full(n_runs, th0_dks, dtype=float)
    z = np.full(n_runs, z0, dtype=float)

    z_viab = float(np.sqrt((s_crisis - SMIN) / (KAPPA * SMIN)))
    disc_opt = (ETA0 * KW * s_crisis - GAM * (DX + KW * KM)) ** 2 - 4.0 * GAM ** 2 * DX * KW * KM
    th_crit_opt = (ETA0 * KW * s_crisis - GAM * (DX + KW * KM) - np.sqrt(disc_opt)) / (2.0 * GAM * KW)
    hit_viable = np.zeros(n_runs, dtype=bool)
    n_steps = int(round(t_final / dt))
    sq_dt = float(np.sqrt(dt))

    for _ in range(n_steps):
        eta_curr = ETA0 / (1.0 + KAPPA * z ** 2)
        threshold = xreq_z(z) if gate == "z" else XREQ0
        stress = np.maximum(0.0, threshold - x)

        if sigma > 0.0:
            z += sigma * stress * sq_dt * rng.standard_normal(n_runs)
            z = np.where(z > 1.0, 2.0 - z, z)
            z = np.where(z < -1.0, -2.0 - z, z)

        dx = s_crisis * th / (KM + th) - DX * x - KW * th * x
        dth = eps * (eta_curr * KW * th * x - GAM * th)
        x += dt * dx
        th += dt * dth
        # Count entry into I_viable only prior to structural collapse
        hit_viable |= (np.abs(z) < z_viab) & (th > th_crit_opt)

    # Exact viability criterion: inside I_viable AND strictly above configuration-dependent saddle
    eta_f = ETA0 / (1.0 + KAPPA * z ** 2)
    disc_f = (eta_f * KW * s_crisis - GAM * (DX + KW * KM)) ** 2 - 4.0 * GAM ** 2 * DX * KW * KM
    th_crit_f = np.where(
        disc_f >= 0.0,
        (eta_f * KW * s_crisis - GAM * (DX + KW * KM) - np.sqrt(np.maximum(disc_f, 0.0))) / (2.0 * GAM * KW),
        np.inf,
    )
    surv_frac = float(np.mean((np.abs(z) < z_viab) & (th > th_crit_f) & (th > 0.2 * th0_dks)))
    hit_frac = float(np.mean(hit_viable))
    se_surv = float(np.sqrt(surv_frac * (1.0 - surv_frac) / n_runs))
    se_hit = float(np.sqrt(hit_frac * (1.0 - hit_frac) / n_runs))
    return surv_frac, se_surv, hit_frac, se_hit, z_viab


def wilson_lower_bound(p_hat: float, n: int, z: float = 1.6448536269514722) -> float:
    """One-sided 95% Wilson score lower confidence bound (matches Appendix A.1)."""
    denom = n + z ** 2
    rad = z * float(np.sqrt(n * p_hat * (1.0 - p_hat) + 0.25 * z ** 2))
    return float((n * p_hat + 0.5 * z ** 2 - rad) / denom)


def verify_table2(n_runs: int = 300) -> None:
    """Replicate Table 2 exactly against Appendix A.1 Monte Carlo verification (N=300, seed=3)."""
    print("[fig3] Verifying Table 2 Monte Carlo entries (N=300, seed=3):")
    for (gate, eps_val, sig_val), (ref_hit, ref_surv) in TABLE2_REF.items():
        surv, se_s, hit, se_h, _ = run_monte_carlo(
            sigma=sig_val, eps=eps_val, gate=gate, n_runs=n_runs, seed=3
        )
        p_lb_hit = wilson_lower_bound(hit, n_runs)
        p_lb_surv = wilson_lower_bound(surv, n_runs)
        print(
            f"  Gate={gate:5s} eps={eps_val:.2f} sig={sig_val:.2f} | "
            f"Hit={hit:.2f}+-{se_h:.2f} (lb={p_lb_hit:.3f}, Table 2: {ref_hit:.2f}) | "
            f"Surv={surv:.2f}+-{se_s:.2f} (lb={p_lb_surv:.3f}, Table 2: {ref_surv:.2f})"
        )
        assert round(hit, 2) == round(ref_hit, 2), f"Hit mismatch: {hit:.4f} vs {ref_hit}"
        assert round(surv, 2) == round(ref_surv, 2), f"Surv mismatch: {surv:.4f} vs {ref_surv}"
        if round(hit, 2) == 1.00:
            assert p_lb_hit > 0.99, f"Expected Hit one-sided 95% Wilson LB > 0.99, got {p_lb_hit:.4f}"
        if round(surv, 2) == 1.00:
            assert p_lb_surv > 0.98, f"Expected Surv one-sided 95% Wilson LB > 0.98, got {p_lb_surv:.4f}"


def simulate_single_trajectory(
    gate: str, sigma: float, eps: float = 0.018, s_crisis: float = 2.6,
    t_final: float = 800.0, dt: float = 0.01, seed: int = 42
) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """Simulate a single trajectory for Panels B & C using reflection at z = +-1."""
    n_steps = int(round(t_final / dt))
    time_vec = np.linspace(0.0, t_final, n_steps)
    sq_dt = float(np.sqrt(dt))
    rng = np.random.default_rng(seed)

    z_arr = np.zeros(n_steps)
    th_arr = np.zeros(n_steps)
    x_arr = np.zeros(n_steps)

    z_arr[0] = 0.85
    th_arr[0] = 1.95
    x_arr[0] = (s_crisis * th_arr[0]) / ((KM + th_arr[0]) * (DX + KW * th_arr[0]))

    for i in range(n_steps - 1):
        curr_eta = ETA0 / (1.0 + KAPPA * z_arr[i] ** 2)
        thresh = XREQ0 * (1.0 + KAPPA * z_arr[i] ** 2) if gate == "z" else XREQ0
        stress = max(0.0, thresh - x_arr[i])

        z_next = z_arr[i] + sigma * stress * sq_dt * rng.standard_normal()
        if z_next > 1.0:
            z_next = 2.0 - z_next
        elif z_next < -1.0:
            z_next = -2.0 - z_next

        dx = s_crisis * th_arr[i] / (KM + th_arr[i]) - DX * x_arr[i] - KW * th_arr[i] * x_arr[i]
        dth = eps * (curr_eta * KW * th_arr[i] * x_arr[i] - GAM * th_arr[i])

        z_arr[i + 1] = z_next
        x_arr[i + 1] = x_arr[i] + dt * dx
        th_arr[i + 1] = th_arr[i] + dt * dth

    return time_vec, z_arr, th_arr, x_arr


def main() -> None:
    setup_pub_style()
    verify_table2()

    s_crisis = 2.6
    z_viab = float(np.sqrt((s_crisis - SMIN) / (KAPPA * SMIN)))
    th_max = float(np.sqrt(DX * KM / KW))

    fig, axes = plt.subplots(2, 2, figsize=(13.6, 9.8))
    plt.subplots_adjust(hspace=0.31, wspace=0.25)
    ax_a, ax_b = axes[0, 0], axes[0, 1]
    ax_c, ax_d = axes[1, 0], axes[1, 1]

    # =========================================================================
    # PANEL A: Viability Kernel Topology in Crisis (s_crisis = 2.6)
    # =========================================================================
    th_arr = np.linspace(0.0, 4.0, 500)
    x_man = (s_crisis * th_arr) / ((KM + th_arr) * (DX + KW * th_arr))
    x_req_init = float(xreq_z(0.85))
    x_req_opt = XREQ0

    disc_opt = (ETA0 * KW * s_crisis - GAM * (DX + KW * KM)) ** 2 - 4.0 * GAM ** 2 * DX * KW * KM
    th_crit_opt = (ETA0 * KW * s_crisis - GAM * (DX + KW * KM) - np.sqrt(disc_opt)) / (2.0 * GAM * KW)
    th_dks_opt = (ETA0 * KW * s_crisis - GAM * (DX + KW * KM) + np.sqrt(disc_opt)) / (2.0 * GAM * KW)

    # Restrict shading strictly to [th_crit_opt, th_dks_opt]
    viable_mask = (th_arr >= th_crit_opt) & (th_arr <= th_dks_opt)
    ax_a.fill_between(
        th_arr[viable_mask], x_req_opt, x_man[viable_mask],
        color=PALETTE["mint"], alpha=0.45, label=r"Viable growth region ($z=0$)"
    )
    ax_a.plot(th_arr, x_man, color=PALETTE["green"], lw=2.5,
              label=r"Slow manifold $\mathcal{M}_0: x^*(\theta)$")
    ax_a.axhline(x_req_init, color=PALETTE["crimson"], ls=":", lw=2.0,
                 label=r"$x_{\mathrm{req}}(z_0=0.85)$ [$\mathcal{K}_v = \emptyset$]")
    ax_a.axhline(x_req_opt, color=PALETTE["crimson"], ls="--", lw=2.0,
                 label=r"$x_{\mathrm{req}}(z=0)$ [$\mathcal{K}_v \neq \emptyset$]")

    ax_a.annotate(
        "", xy=(3.15, x_req_opt + 0.015), xytext=(3.15, x_req_init - 0.015),
        arrowprops=dict(arrowstyle="->", lw=1.7, color=PALETTE["amber"])
    )
    ax_a.text(3.22, 0.5 * (x_req_init + x_req_opt), "Reconfiguration\nlowers threshold",
              fontsize=8.3, color=PALETTE["amber"], fontweight="bold", va="center")

    ax_a.scatter([th_crit_opt], [x_req_opt], color="black", s=60, zorder=6)
    ax_a.scatter([th_dks_opt], [x_req_opt], color=PALETTE["green"], edgecolor="black", s=80, zorder=6)
    ax_a.text(th_crit_opt + 0.04, x_req_opt - 0.08, r"$P_{\mathrm{saddle}}$",
              fontsize=9.5, fontweight="bold")
    ax_a.text(th_dks_opt - 0.25, x_req_opt + 0.055, "DKS Attractor",
              color=PALETTE["green"], fontsize=9.3, fontweight="bold")

    ax_a.set_xlim(0.0, 4.0)
    ax_a.set_ylim(0.0, 1.02)
    ax_a.set_xlabel(r"Catalytic Constraint $\theta$")
    ax_a.set_ylabel(r"Metabolic Precursor $x$")
    ax_a.set_title(r"A: Viability Kernel Topology in Crisis ($s_{\mathrm{crisis}} = 2.6$)", pad=8)
    ax_a.grid(True)
    ax_a.legend(loc="upper left", fontsize=8.0, framealpha=0.93)

    # =========================================================================
    # PANELS B & C: Trajectory Comparison (Gated vs. Naive Const vs. No Exploration)
    # =========================================================================
    t_vec, z_gated, th_gated, _ = simulate_single_trajectory("z", sigma=0.45, seed=42)
    _, z_const, th_const, _ = simulate_single_trajectory("const", sigma=0.45, seed=42)
    _, _, th_zero, _ = simulate_single_trajectory("z", sigma=0.0, seed=42)

    final_z = float(z_gated[-1])
    eta_final = ETA0 / (1.0 + KAPPA * final_z ** 2)
    disc_f = (eta_final * KW * s_crisis - GAM * (DX + KW * KM)) ** 2 - 4.0 * GAM ** 2 * DX * KW * KM
    th_dks_final = (eta_final * KW * s_crisis - GAM * (DX + KW * KM) + np.sqrt(disc_f)) / (2.0 * GAM * KW)

    ax_b.axhspan(-z_viab, z_viab, color=PALETTE["mint"], alpha=0.35,
                 label=r"Viable window $I_{\mathrm{viable}} = (-z_{\mathrm{viab}}, +z_{\mathrm{viab}})$")
    ax_b.axhline(z_viab, color=PALETTE["green"], ls=":", lw=1.2)
    ax_b.axhline(-z_viab, color=PALETTE["green"], ls=":", lw=1.2)
    ax_b.plot(t_vec, z_gated, color=PALETTE["amber"], lw=2.0,
              label=r"Configuration-gated $x_{\mathrm{req}}(z)$")
    ax_b.plot(t_vec, z_const, color=PALETTE["crimson"], ls="--", lw=1.8,
              label=r"Naive constant gate $x_{\mathrm{req},0}$")

    ax_b.set_xlim(0.0, 800.0)
    ax_b.set_ylim(-1.05, 1.05)
    ax_b.set_xlabel(r"Time $t$ (fast units)")
    ax_b.set_ylabel(r"Configuration Parameter $z(t)$")
    ax_b.set_title("B: Configuration Exploration & Premature Shutoff", pad=8)
    ax_b.grid(True)
    ax_b.legend(loc="lower left", fontsize=8.2, framealpha=0.93)

    ax_c.plot(t_vec, th_gated, color=PALETTE["teal"], lw=2.3,
              label=r"Configuration-gated rescue ($x_{\mathrm{req}}(z)$)")
    ax_c.plot(t_vec, th_const, color=PALETTE["crimson"], ls="--", lw=1.9,
              label=r"Naive constant gate ($x_{\mathrm{req},0}$)")
    ax_c.plot(t_vec, th_zero, color=PALETTE["slate"], ls=":", lw=1.8,
              label=r"No exploration ($\sigma_{\mathrm{explore}} = 0$)")
    ax_c.axhline(th_dks_final, color=PALETTE["green"], ls="--", lw=1.4,
                 label=rf"Target $\theta_{{\mathrm{{DKS}}}}(z_{{\mathrm{{final}}}}) = {th_dks_final:.2f}$")
    ax_c.axhline(th_max, color=PALETTE["charcoal"], ls="-.", lw=1.1, alpha=0.75,
                 label=rf"Peak capacity $\theta_{{\max}} = {th_max:.1f}$")

    # Mark rescue reversal point for configuration-gated run cleanly below the trajectory
    rescue_window = int(len(t_vec) * 0.45)
    min_idx = int(np.argmin(th_gated[:rescue_window]))
    t_res, th_res = float(t_vec[min_idx]), float(th_gated[min_idx])
    ax_c.scatter([t_res], [th_res], color=PALETTE["crimson"], s=58, zorder=6)
    ax_c.annotate(
        "Rescue & lock\n" + r"($z \in I_{\mathrm{viable}},\ \theta > \theta_{\mathrm{crit}}$)",
        xy=(t_res, th_res - 0.02), xytext=(t_res + 55.0, 1.24),
        arrowprops=dict(arrowstyle="->", lw=1.3, color=PALETTE["crimson"]),
        fontsize=8.4, color=PALETTE["crimson"], fontweight="bold",
        bbox=dict(boxstyle="round,pad=0.22", facecolor="white", edgecolor="#e0b0b0", alpha=0.92)
    )

    ax_c.set_xlim(0.0, 800.0)
    ax_c.set_ylim(-0.05, 2.55)
    ax_c.set_xlabel(r"Time $t$ (fast units)")
    ax_c.set_ylabel(r"Catalytic Constraint Stock $\theta(t)$")
    ax_c.set_title("C: Persistence vs. Collapse of Constraint Stock", pad=8)
    ax_c.grid(True)
    ax_c.legend(loc="upper right", fontsize=7.9, framealpha=0.93)

    # =========================================================================
    # PANEL D: Monte Carlo Scaling Collapse vs. σ_explore^2 / ε
    # =========================================================================
    ratios = np.array([0.05, 0.1, 0.25, 0.5, 1.0, 2.0, 4.0, 9.0, 18.0, 40.0])
    eps_configs = [
        (0.01, "o", PALETTE["teal"], r"Config-gated ($\varepsilon = 0.01$)"),
        (0.02, "s", PALETTE["green"], r"Config-gated ($\varepsilon = 0.02$)"),
        (0.05, "^", PALETTE["navy"], r"Config-gated ($\varepsilon = 0.05$)"),
    ]

    for eps_val, marker, col, lbl in eps_configs:
        survs, errs = [], []
        for idx, r in enumerate(ratios):
            sig = float(np.sqrt(r * eps_val))
            s_frac, se_s, _, _, _ = run_monte_carlo(
                sigma=sig, eps=eps_val, gate="z", n_runs=300, seed=100 + idx
            )
            survs.append(s_frac)
            errs.append(se_s)
        ax_d.errorbar(
            ratios, survs, yerr=errs, marker=marker, color=col, lw=1.9,
            markersize=5.5, capsize=3, label=lbl
        )

    # Constant gate benchmark across the same ratio sweep
    const_survs, const_errs = [], []
    for idx, r in enumerate(ratios):
        sig = float(np.sqrt(r * 0.01))
        s_frac, se_s, _, _, _ = run_monte_carlo(
            sigma=sig, eps=0.01, gate="const", n_runs=300, seed=200 + idx
        )
        const_survs.append(s_frac)
        const_errs.append(se_s)
    ax_d.errorbar(
        ratios, const_survs, yerr=const_errs, marker="x", color=PALETTE["crimson"],
        ls="--", lw=1.9, markersize=6.0, capsize=3,
        label=r"Constant optimal gate $x_{\mathrm{req},0}$ ($\varepsilon = 0.01$)"
    )

    ax_d.set_xscale("log")
    ax_d.set_xlim(0.04, 52.0)
    ax_d.set_ylim(-0.05, 1.08)
    ax_d.axhline(1.0, color=PALETTE["slate"], ls=":", lw=1.1)
    ax_d.set_xlabel(r"Scaled Exploration Ratio $\sigma_{\mathrm{explore}}^2 / \varepsilon$ (log scale)")
    ax_d.set_ylabel(r"Viable Survival Fraction ($N = 300$)")
    ax_d.set_title(r"D: Universal Scaling Collapse ($\sigma_{\mathrm{explore}}^2 / \varepsilon \to \infty$)", pad=8)
    ax_d.grid(True, which="both")
    ax_d.legend(loc="center right", fontsize=8.0, framealpha=0.93)

    pdf_path, png_path = save_figure(fig, "fig3_ultrastable_rescue")
    print(f"[fig3] Saved {pdf_path} and {png_path}")


if __name__ == "__main__":
    main()
