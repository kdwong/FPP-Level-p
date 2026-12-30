import AlgebraicFPP.HCForms
import ClassicalFPP.SectionSevenEvenRootSpectrum
import ClassicalFPP.SectionSevenCompactParity
import ClassicalFPP.SectionSixOriginalFullRoots
import ClassicalFPP.SectionSevenPairCoroot

/-! A signed sum of the compact coordinates is well-defined
modulo two throughout a fixed irreducible module when both
orthogonal spaces have even dimension. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2800
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven

variable {a b : ℕ}
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 0) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 0) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 0) (Fin b))) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin 0) (Fin a) (Fin 0) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin 0) (Fin a) (Fin 0) (Fin b) P)

local notation "e₀" => signatureChosenCompactDualBasis (Fin 0) (Fin a) (Fin 0) (Fin b) P D hθ hD
local notation "wt" => signatureChosenCompactWeight (Fin 0) (Fin a) (Fin 0) (Fin b) P D hθ hD
local notation "coords" => signatureChosenCompactCartanEquiv (Fin 0) (Fin a) (Fin 0) (Fin b) P D hθ hD
local notation "T₀" => signatureChosenPositiveElement (Fin 0) (Fin 0) P D hθ hD
local notation "𝔤" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 0) (Fin b)
local notation "J" => OrthogonalCompactIndex (Fin 0) (Fin a) (Fin 0) (Fin b)
local notation "color" => orthogonalRowColor (Fin 0) (Fin a) (Fin 0) (Fin b)

variable [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 0) (Fin b))]
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {X : HC.{0} ρP.pair} {μ ν : CompactType A₀}
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)

include C in
theorem even_signature_coset (hX : (ABPTV.inCoordinates ρP X).IsIrreducible)
    (ho : μ.Occurs (ABPTV.inCoordinates ρP X).coaction) (ho' : ν.Occurs (ABPTV.inCoordinates ρP X).coaction)
    {χ ψ : Dual ℂ D.h} (hχ : D.IsHighestWeight μ χ) (hψ : D.IsHighestWeight ν ψ)
    (T : D.h) (hs : ∀ i, e₀ i T = 1 ∨ e₀ i T = -1) :
    ∃ m : ℤ, ψ T = χ T + 2 * (m : ℂ) := by
  apply occurring_highest_coset C.ambientPoints C.ambientConnected hX ho hχ ho' hψ T
  rw [← C.include_eq T]
  refine even_root_spectrum Q.C (signatureOriginalFullCartanDualBasis
      (Fin 0) (Fin a) (Fin 0) (Fin b) P hθ D Q C hD)
    (signature_original_full_root_range P hθ D Q C hD (by decide) (by decide))
    (C.includeCompact T) ?_
  rintro (i | z)
  · have he := LinearMap.congr_fun (signature_full_dualBasis_restrict_plane
      (Fin 0) (Fin a) (Fin 0) (Fin b) P hθ D Q C hD i) T
    exact (hs i).imp (he.trans ·) (he.trans ·)
  exact Fin.elim0 z.1

end ClassicalFPP.SectionSeven
