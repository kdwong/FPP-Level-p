import ClassicalFPP.SectionFourCentralOrdinaryPlaneTrace
import ClassicalFPP.SectionFourCentralOrdinaryPlaneFunctional

/-! The lowest discrete-plane functional on the actual compact-Cartan
parabolic of the original ordinary Levi. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

open RealPlane
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (mu : Fin n → ℤ) (hmu : Antitone mu)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "G" => centralOriginalCartanGeometry s hs hpos mu hmu hlen hform
local notation "E" => centralRealOrdinaryLeviFiberLieEquiv s hs
local notation "J" => centralOriginalCartanParabolic s hs hpos mu hmu hlen hform

/-- The actual compact-Cartan parabolic is upper triangular on each
paired plane in the exact isotropic coordinates of the discrete series. -/
theorem centralOriginalCartanParabolic_plane_upper
    (q : Fin (n - s)) (hq : q.val < s) (X : J) :
    planeIsotropicLieMatrix (centralOrdinaryDerivedPlaneProjection s hs q hq
      ((E).symm X.val)) 1 0 = 0 := by
  let F := (E).symm X.val
  let Q := originalContentParabolic n mu hmu
    (central_signedContent_ne_zero s hpos mu hlen hform)
  let x : Q.q := ⟨X.val.val, X.property⟩
  have hzero := centralOriginalParabolic_positivePlane_trace s hs hpos mu hmu hlen hform q hq x
  have ht := centralOrdinaryPositivePlane_trace s hs q hq F
  have hF : ((E) F).val = X.val.val := congrArg Subtype.val ((E).apply_symm_apply X.val)
  rw [hF, hzero] at ht
  exact (mul_eq_zero.mp ht.symm).resolve_left (by norm_num)

/-- The established nonzero lowest functional has the exact Lie
character on every element of the actual compact-Cartan parabolic. -/
theorem centralOriginalCartanParabolic_lowest_functional
    (q : Fin (n - s)) (hq : q.val < s) (k : ℕ) (hk : 0 < k) (X : J) :
    planeDiscreteLowestFunctional.comp
        ((centralOrdinaryDiscretePlaneModule s hs hpos mu hmu hlen hform q hq k hk).action
          ((E).symm X.val)) =
      ((k : ℂ) * planeIsotropicLieMatrix (centralOrdinaryDerivedPlaneProjection s hs q hq
        ((E).symm X.val)) 0 0) • planeDiscreteLowestFunctional :=
  centralOrdinaryDiscretePlaneModule_lowest_functional_lie s hs hpos mu hmu hlen hform
    q hq k hk _ (centralOriginalCartanParabolic_plane_upper s hs hpos mu hmu hlen hform q hq X)

end ClassicalFPP.SectionFour
