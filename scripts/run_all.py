"""Run all numerical checks and generate Figures 2, 3, and 4."""

import fig2_phase_bifurcation_landscape
import fig3_ultrastable_rescue
import fig4_autonomy_index_borderline


def main() -> None:
    fig2_phase_bifurcation_landscape.main()
    fig3_ultrastable_rescue.main()
    fig4_autonomy_index_borderline.main()
    print("[run_all] All figures generated and verified successfully.")


if __name__ == "__main__":
    main()
