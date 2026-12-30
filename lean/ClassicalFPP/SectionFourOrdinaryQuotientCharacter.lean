import ClassicalFPP.OrdinaryInducedInfinitesimalCharacter
import ClassicalFPP.SectionFourConnectedEnvelopingCenter

/-! The infinitesimal character passes to the prescribed ordinary quotient
for the original real symplectic Cartan pair. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false

namespace ClassicalFPP.SectionFour

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp

variable (n : ℕ)

local notation "P" => originalSymplecticCartanPair n
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "A" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n
local notation "Center" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g)

/-- The adjoint coaction of the original compact group fixes every element
of the enveloping centre of the original symplectic Lie algebra. -/
theorem originalSymplectic_envelopingCenter_fixed (z : Center) :
    (EnvelopingCoaction.comodule (P).adjoint (P).preservesBracket).coact z.val =
      z.val ⊗ₜ[ℂ] (1 : A) := by
  apply tensor_eq_of_algebraicPoints (compactCoordinateAlgebraicPointsSeparate n)
  intro p
  simp only [LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply, map_one, one_smul]
  exact originalCompact_envelopingCenter_fixed n (P).adjoint (P).preservesBracket
    (fun D ↦ ⟨(P).inclusion D, (P).adjoint_differential D⟩) z p

/-- A surjective quotient map from the specified ordinary induction
transfers the infinitesimal character to its actual target. -/
theorem originalOrdinaryQuotient_hasInfinitesimalCharacter
    {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
    {L : GKCoordinates B l} [L.Presentation] (N : OrdinaryInduction.NormalizedData (P).pairCoordinates L)
    (τ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L)
    {χ : Center →ₐ[ℂ] ℂ}
    (hχ : HasInfinitesimalCharacter (EnvelopingCoinduction.action N.parabolicData.parabolic
      (pairCharacterTwist τ (N.inflationFunctor.obj Z)).action) χ)
    {X : Representations.{0} (P).pairCoordinates}
    (q : (N.parameterFunctor τ (P).preservesBracket).obj Z ⟶ X)
    (hq : Function.Surjective (Representations.linearMap q)) :
    HasInfinitesimalCharacter X.action χ :=
  N.quotient_hasInfinitesimalCharacter τ (P).preservesBracket
    (originalSymplectic_envelopingCenter_fixed n) Z hχ q hq

end ClassicalFPP.SectionFour
