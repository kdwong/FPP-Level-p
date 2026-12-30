import ClassicalFPP.SectionEightPlaneTrace
import ClassicalFPP.SectionEightOrdinaryPlane
import ClassicalFPP.ConjugateRadicalTrace

/-! The two coefficients in normalized induction, on every plane. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.DiagonalChamber

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  {n r δ : ℕ} {C : StarCoordinates D n} {x : Fin n → ℝ} (T : DiagonalChamber C x)


open SectionFour

variable {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  [P.pairCoordinates.Presentation] {L : GKCoordinates B l} [L.Presentation]
  (N : OrdinaryInduction.NormalizedData P.pairCoordinates L)
  (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "S" => CategoryTheory.Functor.obj (N.parameterFunctor χ P.preservesBracket) Z
local notation "b" => N.parameterEvaluation P.preservesBracket χ Z

/-- After conjugation to the diagonal Cartan, the positive algebra of
the doubled split grading gives the half-density on every split plane.
The final two-dimensional plane has no contribution from later planes. -/
theorem normalized_plane_evaluation
    (hd : n = 2*r + δ) (hδ : δ ≤ 1) (j : Fin r)
    (U : (𝔤) ≃ₗ⁅ℂ⁆ (𝔤))
    (hrange : LinearMap.range (U.toLinearEquiv.toLinearMap.comp N.parabolicData.radicalEmbedding) =
      (positiveRootSubalgebra T.cartan.h (T.element (splitHeight r))).toSubmodule)
    (u t : ℂ) (s : (S).V) :
    let i := planeFirst hd j
    let k := planeSecond hd j
    let E := C.positivePlane i k
    let F := C.negativePlane i k
    let H := ((C.planeCoroot i k : P.k) : 𝔤)
    let z := u + (2 * ((r:ℂ) - 1 - j.val) + 1/2 + δ)
    U (E+F) = H →
    ∀ ha : E + F ∈ N.parabolicData.parabolic,
    H - (E - F) ∈ N.parabolicData.parabolic →
    Z.action (N.parabolicData.projection ⟨E+F,ha⟩) = 0 →
    χ.differential ⟨E+F,ha⟩ = 2*u →
    (S).action H s = (2*t) • s →
    (b) ((S).action E s) = (z+t) • (b) s ∧
    (b) ((S).action F s) = (z-t) • (b) s := by
  intro i k E F H z he ha hu hp hx hs
  have htr := N.parabolicData.trace_of_conjugate_positive_range T.cartan.h
    (T.element (splitHeight r)) U hrange (T.embed (C.planeCoroot i k)) ⟨E+F,ha⟩ he
  exact ordinary_plane_evaluation N P.preservesBracket χ Z
    (C.plane_sl2 (planeFirst_ne_planeSecond hd j)) ha hu hp hx
    (htr.trans (T.plane_trace hd hδ j)) s hs

end ClassicalFPP.SectionEight.DiagonalChamber
