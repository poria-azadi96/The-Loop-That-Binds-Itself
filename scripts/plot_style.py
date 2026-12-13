"""Shared publication-grade Matplotlib styling and output helpers."""

from pathlib import Path
import matplotlib as mpl
import matplotlib.pyplot as plt

ROOT_DIR = Path(__file__).resolve().parent.parent
FIG_DIR = ROOT_DIR / "figures"

# Colorblind-safe Tol / Nature-inspired palette
PALETTE = {
    "teal": "#0072B2",       # Primary structural / DKS / trajectory
    "green": "#1B7837",      # Viable / autonomous / M_0
    "mint": "#A6DBA0",       # Viable shading
    "crimson": "#B2182B",    # Separatrix / saddle / extinction / barrier
    "rose": "#F4A582",       # Extinction / subcritical shading
    "navy": "#1F3B73",       # Metabolic power / deep blue
    "amber": "#D95F02",      # Configuration z(t) / warning / transient
    "purple": "#7570B3",     # Auxotrophy curve / secondary
    "charcoal": "#2B2B2B",   # Neutral text / automation / reference
    "slate": "#636363",      # Dotted/muted lines
    "light_gray": "#EAEAEA", # In-silico / heteronomous zone
}


def setup_pub_style() -> None:
    """Configure consistent typography and publication-grade axes defaults."""
    mpl.rcParams.update({
        "font.family": "DejaVu Sans",
        "mathtext.fontset": "cm",
        "font.size": 10.0,
        "axes.titlesize": 11.5,
        "axes.titleweight": "bold",
        "axes.labelsize": 10.5,
        "xtick.labelsize": 9.5,
        "ytick.labelsize": 9.5,
        "legend.fontsize": 8.6,
        "axes.linewidth": 1.0,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "grid.linestyle": ":",
        "grid.linewidth": 0.7,
        "grid.alpha": 0.55,
        "savefig.bbox": "tight",
        "savefig.pad_inches": 0.08,
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
    })


def save_figure(fig: plt.Figure, stem: str) -> tuple[Path, Path]:
    """Save figure as both vector PDF and 300 DPI PNG inside figures/."""
    FIG_DIR.mkdir(parents=True, exist_ok=True)
    pdf_path = FIG_DIR / f"{stem}.pdf"
    png_path = FIG_DIR / f"{stem}.png"
    fig.savefig(pdf_path, bbox_inches="tight")
    fig.savefig(png_path, dpi=300, bbox_inches="tight")
    plt.close(fig)
    return pdf_path, png_path
