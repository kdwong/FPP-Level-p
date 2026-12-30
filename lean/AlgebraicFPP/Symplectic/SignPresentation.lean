import AlgebraicFPP.Symplectic.Restriction
import ClassicalFPP.SectionFourZeroSplitPair
import ClassicalFPP.SectionFourGroupAlgebraWeights
import ClassicalFPP.SplitSignRestriction
import ClassicalFPP.SectionTenIntegral
import SharedGK.Modules.Subpairs
import Batteries.Tactic.OpenPrivate

/-! The algebraic pair of the finite sign group and of the minimal parabolic. -/

noncomputable section
open Matrix LieAlgebra TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option maxHeartbeats 800000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (r : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_complexification
local notation "B" => ZeroSignCoordinateAlgebra r
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ
local notation "P₀" => (originalSymplecticCartanPair r).pairCoordinates
local notation "P" => zeroSignAmbientPair r
local notation "S" => zeroSplitParabolic r
local notation "Q" => zeroSplitParabolicPair r
local notation "T" => zeroSignCartanPair r
open ABPTV SectionTen
open private groupAlgebra_comul_component from ClassicalFPP.SectionFourGroupAlgebraWeights
open private ClassicalFPP.SectionTen.conv_translate from ClassicalFPP.SectionTenIntegral

/-- The coefficient of the trivial character is a normalized invariant integral. -/
theorem zeroSign_reductive : IsLinearlyReductive.{0} B := by
  let b := MonoidAlgebra.basis (ZeroSignCharacters r) ℂ
  refine (reductive_iff_integral (zeroSign_algebraicPointsSeparate r)).mpr
    ⟨b.coord 1, ?_, ?_⟩
  · change b.coord 1 (b 1) = 1
    simp
  · intro k a
    rw [← ClassicalFPP.SectionTen.conv_translate]
    unfold b
    rw [groupAlgebra_comul_component, map_one, map_smul, map_one, smul_eq_mul, mul_one]

instance (priority := 100) zeroSignCartanPresentation : (T).Presentation := by
  have hi : Function.Injective (T).inclusion :=
    fun D E _ ↦ (zeroSign_tangent_eq_zero D).trans (zeroSign_tangent_eq_zero E).symm
  have hb : EnvelopingCoaction.PreservesBracket (T).adjoint := by
    intro x y
    rw [Subsingleton.elim x 0]
    simp only [zero_lie, map_zero, TensorProduct.zero_tmul]
  let K := of_pair (T) (zeroSign_reductive r) hi hb
    (fun _ _ ↦ Subsingleton.elim _ _) (fun _ _ ↦ Subsingleton.elim _ _)
  exact present K (T) rfl rfl

instance (priority := 100) zeroSignAmbientPresentation : (P).Presentation :=
  compactRestrictionPresentation («P» := originalSymplecticCartanPair r)
    (coordinatePairRestriction (P₀) (zeroSignRestriction r))
    (zeroSignRestriction_surjective r) (zeroSign_reductive r)

instance (priority := 100) zeroSplitParabolicPresentation : (Q).Presentation :=
  GKCoordinates.Presentation.subalgebra («P» := P) (zeroSignAmbientPresentation r)
    (Q) (zeroSplitParabolicPair_inclusion r) (zeroSplitParabolicPair_adjoint r)

end ClassicalFPP.SectionFour
