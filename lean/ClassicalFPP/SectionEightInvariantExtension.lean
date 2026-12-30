import ClassicalFPP.SectionEightAxisRegular
import ClassicalFPP.SectionEightAxisInvariants
import ClassicalFPP.SectionEightAxisRestriction
import AlgebraicFPP.RegularSection
import AlgebraicFPP.InvariantAdjoin

/-! Extension of compact invariants on the noncompact summand for the star family. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*r + δ)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "A₀" i:arg => C.splitAxis hd i
open ABPTV InnerConjugacy
variable [IsKilling ℂ (ℂ ⊗[ℝ] g)] {z : Fin n → ℝ}
  (T : DiagonalChamber C z) (hδ : δ ≤ 1)
local notation "φ" => C.axisSection hd
local notation "H" => C.splitElement hd
local notation "q" => C.splitParabolic hd

include T hd hδ in
/-- Every homogeneous polynomial on the noncompact summand invariant
under the infinitesimal compact action extends to an invariant homogeneous
polynomial on the complexified Lie algebra of the same degree. -/
theorem invariant_extension : InvariantExtension P.inclusion P.p := by
  intro d f hf
  have hs : (fun x ↦ diagonalValue f ((φ) x)) ∈
      Algebra.adjoin ℂ (restrictedInvariants (φ) : Set ((Fin r → ℂ) → ℂ)) := by
    apply SetLike.le_def.mp (Algebra.adjoin_le ?_) (C.axis_even_power_sums hd f hf)
    rintro _ ⟨m,rfl⟩
    exact C.axis_even_restriction hd m
  obtain ⟨F,hF,hφ⟩ := invariant_of_adjoin (φ) f (Set.Subset.refl _) hs
  refine ⟨F,hF,?_⟩
  exact diagonal_eq_of_regular_section P.inclusion P.p (φ)
    (C.axisSection_mem hd) (cartan_noncompact_stable P) (fun j ↦ (r:ℂ) - j.val)
    (C.axis_regular hd T hδ) f F hf (fun D ↦ hF (P.inclusion D)) hφ

end ClassicalFPP.SectionEight.StarCoordinates
