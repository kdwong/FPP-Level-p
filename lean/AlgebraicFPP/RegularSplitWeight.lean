import AlgebraicFPP.RegularSplitCartan
import AlgebraicFPP.SplitInductionGeometry
import AlgebraicFPP.RealAdjointWeight
import ClassicalFPP.SectionSixLineInducingWeight
import AlgebraicFPP.Symplectic.ChamberAlignment
import AlgebraicFPP.ChamberParameter
import AlgebraicFPP.CompactRealization

/-! The ordinary inducing coefficient and its real parameter follow from
the initial simple constituent for a regular split parabolic. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open Module

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexConjugate
open OrdinaryInduction LieAlgebra
set_option quotPrecheck false
open OrdinaryGrading
variable {A g₀ : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
  {P : CartanPair A g₀} [ρP : P.pairCoordinates.Presentation]
  (H : ℂ ⊗[ℝ] g₀) [(splitLevi P H).Presentation]
  (K : ABPTV.CompactRealization A) [PreconnectedSpace K.K] (hP : P.AdjointDefinedOverReal)
  (hreal : complexificationConjugation g₀ H = H)
  (hp : complexificationLieEquiv P.theta H = -H)
  {ζ : Dual ℂ (ℂ ⊗[ℝ] g₀)}

local notation "N" => splitInduction P H K hP hreal hp
local notation "ray0" => (⟨0,Set.mem_Ici.mpr (le_refl (0 : ℝ))⟩ : Set.Ici (0 : ℝ))


theorem InducingWeight.of_regular_split
    {a₀ : Type} [AddCommGroup a₀] [Module ℂ a₀]
    (Z : Representations.{0} (splitLevi P H))
    (S : OrdinaryInduction.SplitData N a₀) (ν ξ : Dual ℂ a₀)
    (hr : ∀ x, ζ (complexificationConjugation g₀ x) = conj (ζ x))
    (hk : ∀ x : P.k, ζ x.val = 0)
    (hζ : ∀ x : (N).parabolicData.parabolic, ζ x.val = ξ (S.projection x))
    (hZ : finrank ℂ Z.V = 1) (C : PositiveCartan (ℂ ⊗[ℝ] g₀))
    (hc : C.positiveElement.val = H)
    {Y : Representations.{0} P.pairCoordinates} (hY : Y.IsIrreducible)
    (hχ : ∃ C₀ : PositiveCartan (ℂ ⊗[ℝ] g₀), C₀.HasRealInfinitesimalCharacter Y.action)
    (hsub : Representations.IsSubquotient Y (ordinaryRay N Z (splitLine N S ν ξ) ray0)) :
    Nonempty (InducingWeight N Z S ν ξ) := by
  have hh : C.h ≤ (N).parabolicData.parabolic := by
    rw [parabolic,← hc]
    exact C.cartan_le_nonnegativeAdjoint C.positiveElement
  have hn : positiveRootSubalgebra C.h C.positiveElement ≤ (N).parabolicData.parabolic := by
    rw [parabolic]
    exact regular_split_positive P H hreal hp C hc
  refine InducingWeight.of_initial_line N Z K.complexPoints S ν ξ K.separating K.regular hZ
    (split_projection_onto P H K hP hreal hp) (split_induction_sum P H K hP hreal hp)
    C hh hn ?_ hY ?_ hsub
  · have he : ξ.comp (S.projection.comp (LieSubalgebra.inclusion hh).toLinearMap) =
        ζ.comp C.h.incl.toLinearMap := by
      ext x
      exact (hζ (LieSubalgebra.inclusion hh x)).symm
    rw [he]
    exact P.real_restriction_of_compact_zero C (regular_split_stable P H hreal hp C hc) ζ hr hk
  · obtain ⟨C₀,Λ,hΛ⟩ := hχ
    obtain ⟨j⟩ := C₀.chamber_conjugacy C
    exact ⟨j.parameter Λ, by rw [j.character]; exact hΛ⟩

end ClassicalFPP.SectionSix
