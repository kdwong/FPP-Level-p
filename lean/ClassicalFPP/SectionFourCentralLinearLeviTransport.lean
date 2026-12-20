import ClassicalFPP.OrdinaryLinearLeviCoordinatesTransport
import ClassicalFPP.SectionFourCentralLinearLeviParameters

/-! The actual central linear-Levi coordinates for a chosen Langlands parabolic. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour
open OrdinaryInduction

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
  (hpos : 0 < s) (mu : Fin n → ℤ) (hmu : Antitone mu)
  (hlen : 2 * s + j + b = n)
  (hform : ∀ i, mu i =
    if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
local notation "G" => centralOriginalCartanGeometry s hs hpos mu hmu hlen hform
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs mu
local notation "Fib" => (fun q : Fin (n - s) ↦ {i : Fin n // centralSplitAxis s hs i = q})
local notation "P" => centralOriginalOrdinaryLeviPair s hs hpos mu hmu hlen hform
local notation "C" => centralLinearLeviCoordinates s hs hpos mu hmu hlen hform

variable
  (J : SRV.InductionGeometry
    (centralOriginalCartanGeometry s hs hpos mu hmu hlen hform)
    (ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs)
    (ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs mu))
  (hpair : centralOriginalOrdinaryLeviPair s hs hpos mu hmu hlen hform = J.leviPair)

/-- The chosen ordinary parabolic uses the same actual Levi coordinates. -/
def centralLinearLeviCoordinatesAlong : LinearLeviCoordinates (Fib) J.leviPair :=
  LinearLeviCoordinates.changePair hpair (C)

theorem centralLinearLeviCoordinatesAlong_matrix (q : Fin (n - s)) :
    (centralLinearLeviCoordinatesAlong s hs hpos mu hmu hlen hform J hpair).matrix q =
      centralOrdinaryRealFiberCoefficient s hs q :=
  LinearLeviCoordinates.changePair_matrix hpair (C) q

theorem centralLinearLeviCoordinatesAlong_plane (q : LinearLeviPlaneIndices (Fib)) :
    LinearLeviCoordinates.plane (Fib) J.leviPair
      (centralLinearLeviCoordinatesAlong s hs hpos mu hmu hlen hform J hpair) q =
    LinearLeviCoordinates.plane (Fib) (P) (C) q :=
  LinearLeviCoordinates.changePair_plane hpair (C) q

theorem centralLinearLeviCoordinatesAlong_compact (q : LinearLeviPlaneIndices (Fib)) :
    (centralLinearLeviCoordinatesAlong s hs hpos mu hmu hlen hform J hpair).compact q =
      (C).compact q :=
  LinearLeviCoordinates.changePair_compact hpair (C) q

theorem centralLinearLeviCoordinatesAlong_parameter (H : (G).cartan) :
    (G).lambda H = ∑ q : LinearLeviPlaneIndices (Fib),
      LinearLeviCoordinates.compactParameter (Fib) J.leviPair
        (centralLinearLeviCoordinatesAlong s hs hpos mu hmu hlen hform J hpair) q
        (LieSubalgebra.inclusion (G).cartan_le_ordinaryLevi H) := by
  simpa only [centralLinearLeviCoordinatesAlong,
    LinearLeviCoordinates.changePair_compactParameter] using
    centralLinearLevi_parameter s hs hpos mu hmu hlen hform H

theorem centralLinearLeviCoordinatesAlong_cartan_diagonal
    (H : (G).cartan) (q : LinearLeviPlaneIndices (Fib)) :
    let X := RealPlane.planeIsotropicLieMatrix
      (LinearLeviCoordinates.plane (Fib) J.leviPair
        (centralLinearLeviCoordinatesAlong s hs hpos mu hmu hlen hform J hpair) q
        (LieSubalgebra.inclusion (G).cartan_le_ordinaryLevi H))
    X 0 1 = 0 ∧ X 1 0 = 0 := by
  simpa only [centralLinearLeviCoordinatesAlong,
    LinearLeviCoordinates.changePair_plane] using
    centralLinearLevi_cartan_diagonal s hs hpos mu hmu hlen hform H q

end ClassicalFPP.SectionFour
