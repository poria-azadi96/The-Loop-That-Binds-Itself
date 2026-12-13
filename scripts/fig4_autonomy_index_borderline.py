"""Generate Figure 4: Autonomy Index Sensitivity Curves & Biological Demarcation Map."""

from __future__ import annotations

import numpy as np
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch

from plot_style import PALETTE, save_figure, setup_pub_style


def chi_auto_curve(rho: np.ndarray, r_p: float) -> np.ndarray:
    """Balanced-import auxotrophy sensitivity: chi_auto(rho) = 1 - rho * r_P / (1 + r_P), where r_P = P2* / P1*."""
    return 1.0 - (rho * r_p) / (1.0 + r_p)


def main() -> None:
    setup_pub_style()

    fig, (ax_a, ax_b) = plt.subplots(1, 2, figsize=(14.2, 5.8))
    plt.subplots_adjust(wspace=0.23)

    # =========================================================================
    # PANEL A: Analytical Auxotrophy Curves chi_auto(rho)
    # =========================================================================
    rho = np.linspace(0.0, 1.0, 300)
    rp_configs = [
        (1e-3, PALETTE["green"], "-", 2.3, r"$r_P = 10^{-3}$ (trace vitamin cofactor)"),
        (1e-2, PALETTE["teal"], "-", 2.1, r"$r_P = 10^{-2}$ (ascorbate ceiling)"),
        (0.10, PALETTE["navy"], "--", 2.0, r"$r_P = 0.10$"),
        (0.50, PALETTE["purple"], "-.", 2.0, r"$r_P = 0.50$"),
        (2.00, PALETTE["amber"], "-", 2.1, r"$r_P = 2.00$ (heavy biosynthetic deficit)"),
    ]

    for rp, col, ls, lw, lbl in rp_configs:
        ax_a.plot(rho, chi_auto_curve(rho, rp), color=col, ls=ls, lw=lw, label=lbl)

    ax_a.axhline(0.0, color=PALETTE["charcoal"], lw=2.0, ls=":",
                 label=r"Automation / Viruses ($\mathcal{W}_{\mathrm{int}} \equiv 0 \Rightarrow \chi_{\mathrm{auto}} = 0$)")
    ax_a.axhspan(0.99, 1.015, color=PALETTE["mint"], alpha=0.35, zorder=0)

    # Point 1: Human Vitamin C auxotrophy (strictly left of vertical arrow at rho=0.72)
    chi_vitc = float(chi_auto_curve(np.array([1.0]), 5e-3)[0])
    ax_a.scatter([1.0], [chi_vitc], color=PALETTE["green"], edgecolor="black", s=65, zorder=6)
    ax_a.annotate(
        r"Human Vitamin C auxotrophy" + "\n" + r"($\rho = 1,\ r_P < 10^{-2} \Rightarrow \chi_{\mathrm{auto}} > 0.99$)",
        xy=(1.0, chi_vitc), xytext=(0.12, 0.835),
        arrowprops=dict(arrowstyle="->", lw=1.1, color=PALETTE["green"]),
        fontsize=8.0, color=PALETTE["green"], fontweight="bold",
        bbox=dict(boxstyle="round,pad=0.22", facecolor="white", edgecolor="#b8dbb8", alpha=0.94),
        zorder=8
    )

    # Point 2: Buchnera individual -> Holobiont closure
    rho_buch, rp_buch = 0.72, 2.0
    chi_buch = float(chi_auto_curve(np.array([rho_buch]), rp_buch)[0])
    ax_a.scatter([rho_buch], [chi_buch], color=PALETTE["amber"], edgecolor="black", s=65, zorder=6)
    ax_a.scatter([rho_buch], [1.0], color=PALETTE["green"], marker="*", edgecolor="black", s=135, zorder=7)
    ax_a.annotate(
        "", xy=(rho_buch, 0.982), xytext=(rho_buch, chi_buch + 0.022),
        arrowprops=dict(arrowstyle="->", lw=1.6, color=PALETTE["teal"]),
        zorder=5
    )
    ax_a.text(
        rho_buch + 0.03, 0.72,
        "Holobiont closure\n" + r"($\chi_{\mathrm{auto}}^{\mathrm{holo}} \to 1$)",
        fontsize=8.1, color=PALETTE["teal"], fontweight="bold", va="center",
        bbox=dict(boxstyle="round,pad=0.20", facecolor="white", edgecolor="#b0d4e8", alpha=0.92),
        zorder=8
    )
    ax_a.text(
        rho_buch - 0.03, chi_buch - 0.085,
        r"$\mathit{Buchnera}$ (individual)",
        ha="right", fontsize=8.3, color=PALETTE["amber"], fontweight="bold"
    )

    ax_a.text(
        0.48, 0.035,
        r"Automated Hardware & Extracellular Viruses ($\chi_{\mathrm{auto}} = 0$)",
        ha="center", fontsize=8.0, color=PALETTE["charcoal"], fontweight="bold"
    )

    ax_a.set_xlim(-0.02, 1.04)
    ax_a.set_ylim(-0.04, 1.06)
    ax_a.set_xlabel(r"Missing Cofactor Biosynthetic Fraction $\rho \in [0, 1]$")
    ax_a.set_ylabel(r"Free-Energy-Weighted Autonomy Index $\chi_{\mathrm{auto}}$")
    ax_a.set_title("A: Analytical Auxotrophy Sensitivity", pad=8)
    ax_a.grid(True)
    ax_a.legend(loc="lower left", bbox_to_anchor=(0.0, 0.10), fontsize=7.8, framealpha=0.95)

    # =========================================================================
    # PANEL B: Conceptual Phase-Plane Classification Map in (mu_v, chi_auto)
    # =========================================================================
    xmin, xmax = -0.14, 2.42
    ax_b.add_patch(FancyBboxPatch(
        (xmin, -0.05), xmax - xmin, 0.13, boxstyle="round,pad=0.0",
        facecolor=PALETTE["light_gray"], edgecolor="none", alpha=0.85, zorder=0
    ))
    ax_b.add_patch(plt.Rectangle(
        (xmin, 0.08), 1.0 - xmin, 1.00, facecolor=PALETTE["rose"], alpha=0.14, zorder=0
    ))
    ax_b.add_patch(plt.Rectangle(
        (1.0, 0.08), xmax - 1.0, 0.56, facecolor=PALETTE["teal"], alpha=0.09, zorder=0
    ))
    ax_b.add_patch(plt.Rectangle(
        (1.0, 0.64), xmax - 1.0, 0.44, facecolor=PALETTE["mint"], alpha=0.22, zorder=0
    ))

    ax_b.axvline(1.0, color=PALETTE["crimson"], ls="--", lw=1.6, zorder=2)
    ax_b.axvline(0.0, color=PALETTE["slate"], ls=":", lw=0.9, alpha=0.65, zorder=1)
    ax_b.axhline(0.08, color=PALETTE["slate"], ls=":", lw=1.0, zorder=2)
    ax_b.text(
        0.96, 0.44,
        r"Bifurcation threshold $\mu_v = 1\ (s = s_{\mathrm{crit}})$",
        rotation=90, ha="right", va="center", fontsize=8.0,
        color=PALETTE["crimson"], fontweight="bold"
    )

    # Regime headers
    ax_b.text(0.44, 1.04, r"Subcritical / Transient ($\mathcal{K}_v = \emptyset$)",
              ha="center", va="center", fontsize=8.4, color=PALETTE["crimson"], fontweight="bold")
    ax_b.text(1.71, 1.04, r"Autonomous Living Agents ($\mathcal{K}_v \neq \emptyset$)",
              ha="center", va="center", fontsize=8.4, color=PALETTE["green"], fontweight="bold")
    ax_b.text(1.68, 0.022,
              r"Heteronomous & Inert Origin ($\mu_v = 0,\ \chi_{\mathrm{auto}} = 0$)",
              ha="center", va="center", fontsize=7.8, color=PALETTE["charcoal"], fontweight="bold")

    # 1. Exact Origin (mu_v = 0, chi_auto = 0) for all W_int === 0 systems
    #    (eta = 0 => s_crit = infinity => mu_v = 0 and chi_auto = 0)
    ax_b.scatter([0.0], [0.0], marker="o", color=PALETTE["charcoal"], s=92, zorder=6)
    ax_b.scatter([0.0], [0.0], marker="s", color="white", edgecolor=PALETTE["charcoal"], linewidth=1.4, s=42, zorder=7)
    ax_b.scatter([0.0], [0.0], marker="^", color=PALETTE["charcoal"], s=20, zorder=8)

    pts_origin = [
        ("Industrial Robots /\nControlled Devices", (0.43, 0.31), (0.02, 0.02)),
        ("Deep RL, LLMs &\nIn-Silico Active Inference", (0.48, 0.16), (0.025, 0.008)),
        ("Extracellular Viruses\n" + r"($\mathcal{W}_{\mathrm{int}} \equiv 0$, inert)", (1.60, 0.17), (0.03, 0.004)),
    ]
    for txt, (tx, ty), (ax_x, ax_y) in pts_origin:
        ax_b.annotate(
            txt, xy=(ax_x, ax_y), xytext=(tx, ty),
            ha="center", va="center",
            arrowprops=dict(arrowstyle="->", lw=0.95, color=PALETTE["charcoal"], shrinkA=2, shrinkB=2),
            fontsize=7.6, color=PALETTE["charcoal"], fontweight="bold",
            bbox=dict(boxstyle="round,pad=0.18", facecolor="white", edgecolor="#cccccc", alpha=0.88),
            zorder=8
        )

    # 2. Subcritical living / arrested regimes
    # Xenobots in saline buffer: s_ext = 0 => mu_v = 0 exactly, transient yolk-driven chi_auto(t) > 0
    ax_b.scatter([0.0], [0.90], marker="D", color=PALETTE["amber"], edgecolor="black", s=65, zorder=6)
    ax_b.annotate(
        "Xenobots (saline buffer)\n" + r"$\mu_v = 0$, transient $\chi_{\mathrm{auto}}(t) > 0$" + "\n(7–14 d yolk decay)",
        xy=(0.015, 0.885), xytext=(0.06, 0.56),
        ha="left", va="center",
        arrowprops=dict(arrowstyle="->", lw=1.0, color=PALETTE["amber"]),
        fontsize=7.6, color=PALETTE["amber"], fontweight="bold"
    )

    # Cryptobiosis / Spores: open diamond marking vitrified dormancy (active-state chi_auto -> 1)
    ax_b.scatter([0.48], [0.94], marker="D", facecolor="white", edgecolor=PALETTE["purple"], linewidth=1.8, s=68, zorder=6)
    ax_b.annotate(
        "Cryptobiosis / Spores\n" + r"$\tau_{\mathrm{collapse}} \propto (\varepsilon\varepsilon_{\mathrm{glass}}\gamma)^{-1}$" + "\n(arrested; active " + r"$\chi_{\mathrm{auto}} \to 1$)",
        xy=(0.48, 0.92), xytext=(0.46, 0.76),
        ha="center", va="center",
        arrowprops=dict(arrowstyle="->", lw=1.0, color=PALETTE["purple"]),
        fontsize=7.5, color=PALETTE["purple"], fontweight="bold"
    )
    ax_b.annotate(
        "", xy=(1.06, 0.94), xytext=(0.54, 0.94),
        arrowprops=dict(arrowstyle="->", lw=1.2, ls="--", color=PALETTE["purple"])
    )
    ax_b.text(0.80, 0.962, "Rehydration", ha="center", fontsize=7.4, color=PALETTE["purple"])

    # 3. Symbiotic individual -> Holobiont
    ax_b.scatter([1.28], [0.49], marker="o", color=PALETTE["teal"], edgecolor="black", s=68, zorder=6)
    ax_b.scatter([1.28], [0.98], marker="*", color=PALETTE["green"], edgecolor="black", s=140, zorder=7)
    ax_b.annotate(
        "", xy=(1.28, 0.945), xytext=(1.28, 0.53),
        arrowprops=dict(arrowstyle="->", lw=1.6, color=PALETTE["teal"])
    )
    ax_b.text(1.32, 0.43,
              r"$\mathit{Buchnera}$ (individual)" + "\nObligate endosymbiont",
              va="center", fontsize=7.8, color=PALETTE["teal"], fontweight="bold")
    ax_b.text(1.23, 0.74, "Nested\nholobiont\nclosure",
              ha="right", va="center", fontsize=7.6, color=PALETTE["teal"], fontweight="bold")
    ax_b.annotate(
        "Holobiont\n" + r"($\mathit{Aphid{-}Buchnera}$)" + "\n" + r"$\chi_{\mathrm{auto}}^{\mathrm{holo}} \to 1$",
        xy=(1.31, 0.975), xytext=(1.56, 0.84),
        ha="center", va="center",
        arrowprops=dict(arrowstyle="->", lw=0.95, color=PALETTE["green"]),
        fontsize=7.7, color=PALETTE["green"], fontweight="bold"
    )

    # 4. Autonomous free-living & dietary vitamin auxotrophs (exact high chi_auto > 0.9999)
    ax_b.scatter([2.16], [1.00], marker="o", color=PALETTE["green"], edgecolor="black", s=72, zorder=7)
    ax_b.scatter([1.96], [0.995], marker="s", color=PALETTE["navy"], edgecolor="black", s=58, zorder=6)
    ax_b.annotate(
        "Protocells & Free-Living\nBacteria " + r"($\chi_{\mathrm{auto}} = 1$)",
        xy=(2.16, 0.985), xytext=(2.10, 0.78),
        ha="center", va="center",
        arrowprops=dict(arrowstyle="->", lw=1.0, color=PALETTE["green"]),
        fontsize=7.7, color=PALETTE["green"], fontweight="bold"
    )
    ax_b.annotate(
        "Vitamin Auxotrophs\n(Humans, " + r"$\chi_{\mathrm{auto}} > 0.9999$)",
        xy=(1.96, 0.980), xytext=(1.94, 0.56),
        ha="center", va="center",
        arrowprops=dict(arrowstyle="->", lw=1.0, color=PALETTE["navy"]),
        fontsize=7.7, color=PALETTE["navy"], fontweight="bold"
    )

    ax_b.set_xlim(xmin, xmax)
    ax_b.set_ylim(-0.05, 1.08)
    ax_b.set_xlabel(r"Environmental Viability Margin $\mu_v(\mathcal{E}) = s / s_{\mathrm{crit}}$")
    ax_b.set_ylabel(r"Free-Energy-Weighted Autonomy Index $\chi_{\mathrm{auto}}$")
    ax_b.set_title(r"B: Conceptual $(\mu_v, \chi_{\mathrm{auto}})$ Classification Map", pad=8)
    ax_b.grid(True, alpha=0.35)

    pdf_path, png_path = save_figure(fig, "fig4_autonomy_index_borderline")
    print(f"[fig4] Saved {pdf_path} and {png_path}")


if __name__ == "__main__":
    main()
