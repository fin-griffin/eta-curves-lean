import EtaCurves.Curve11
import EtaCurves.Curve14
import EtaCurves.Curve15
import EtaCurves.Curve20
import EtaCurves.Curve24
import EtaCurves.Curve27
import EtaCurves.Curve32
import EtaCurves.Curve36
import EtaCurves.Curve48
import EtaCurves.Curve64
import EtaCurves.Curve80
import EtaCurves.Curve144

/-!
# Main theorem

For each Martin–Ono curve `E` and each prime `p`, `#E(𝔽_p) = p + 1 - a_p`. The proof does not use
the Eichler–Shimura relation or the Hasse bound. For the eight base curves it combines:

* a congruence modulo `p` from the Cartier operator,
* a congruence modulo a torsion order `t` from an Eisenstein congruence,
* the bound `|a_p| < (t - 1) p`.

The other four curves are twists of base curves.
-/

open PowerSeries

namespace EtaCurves

/-- For each Martin–Ono curve `E` and each prime `p`, `#E(𝔽_p) = p + 1 - a_p`, where `a_p` is the
`p`-th coefficient of the eta quotient of `E`. -/
theorem pointCount_eq_coeff_etaQuotient :
    ∀ E ∈ martinOno, ∀ p : ℕ, p.Prime →
      (pointCount E.curve p : ℤ) = p + 1 - coeff p (etaQuotient E.eta) := by
  intro E hE p hp
  have : Fact p.Prime := ⟨hp⟩
  simp only [martinOno, List.mem_cons, List.not_mem_nil, or_false] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [Curve11.pointCount_eq p, Curve14.pointCount_eq p, Curve15.pointCount_eq p,
    Curve20.pointCount_eq p, Curve24.pointCount_eq p, Curve27.pointCount_eq p,
    Curve32.pointCount_eq p, Curve36.pointCount_eq p, Curve48.pointCount_eq p,
    Curve64.pointCount_eq p, Curve80.pointCount_eq p, Curve144.pointCount_eq p]

end EtaCurves
