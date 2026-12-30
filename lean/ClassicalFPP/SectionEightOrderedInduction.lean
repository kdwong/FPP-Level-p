import ClassicalFPP.SectionEightInducingCentralVanishing
import ClassicalFPP.SectionEightParameterRecovery
import ClassicalFPP.SectionEightParameterOrdering
import AlgebraicFPP.Symplectic.DominantParameter

/-! An ordered real parameter for every infinitesimal character occurring with the given compact line. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open RationalComodule Langlands.HarishChandra CategoryTheory DualTraceFamilies
open SectionNine
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*(r+1) + δ)
  {z : Fin n → ℝ} (T : DiagonalChamber C z) (hδ : δ ≤ 1)
  (t : ℂ) (x : Fin (r+1) → ℝ)

local notation "I" => Fin (r+1)
local notation "q" => C.splitParabolic hd
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "H" => C.splitElement hd
local notation "L" => C.defining

open ABPTV
variable [R : P.pairCoordinates.Presentation]
  (M : Subgroup R.K) (η : GroupLike ℂ (ℂ ⊗[ℝ] A))
  (X : (Fin (r+1) → ℝ) → HC.{0} R.pair)
  (F : ∀ y, CharacterCoefficient R (X y))
  (hη : ∀ y k, (F y).character k = R.point k (η:ℂ ⊗[ℝ] A))
  (hF : ∀ y, (F y).InducingEvaluation M (C.splitParabolic hd)
    (fun Z ↦ splitExponent δ y (C.axial hd Z.val) + C.residualTrace hd t Z.val) (X y))
local notation "ζ" => (fun D ↦ tangentFunctional (ℂ ⊗[ℝ] A) D (η:ℂ ⊗[ℝ] A))
local notation "φ" => C.axisSection hd
local notation "B₀" => tracePair C.defining
variable (hK : ∀ a₁ : ℂ ⊗[ℝ] A, a₁ * a₁ = a₁ → a₁ = 0 ∨ a₁ = 1)
  (hred : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A))
local notation "Z₀" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (𝔤))
local notation "χ₀" y:arg => T.ordinaryCartan.centralCharacter (T.ordinaryParameter hd t y)

include hδ hη hF hK hred in
theorem ordered_inducing_parameter {Y : HC.{0} R.pair}
    (v : Y.obj.V) (hv : v ≠ 0)
    (he : ∀ k, Y.obj.compactAction k v = R.point k (η:ℂ ⊗[ℝ] A) • v)
    {J : PositiveCartan (𝔤)} (Λ : J.DominantRealParameter)
    (hχ : HasInfinitesimalCharacter Y.obj.lieAction Λ.centralCharacter) :
    ∃ w : I → ℝ, Antitone w ∧ (∀ i, 0 ≤ w i) ∧
      HasInfinitesimalCharacter Y.obj.lieAction (χ₀ w) := by
  obtain ⟨ν,hν,_⟩ := PositiveCartan.existsUnique_dominantParameter T.ordinaryCartan Λ
  have hc : HasInfinitesimalCharacter Y.obj.lieAction ν.centralCharacter := by
    rw [hν]
    exact hχ
  have hz := C.inducing_central_vanishing hd T hδ t M η X F hη hF hK hred
    (Y := Y) v hv he hc
  obtain ⟨y,hy⟩ := T.ordinary_parameter_of_central_relations hd hδ t ν.val hz
  obtain ⟨w,hw,h₀,h⟩ := T.ordered_parameter hd hδ t y
  refine ⟨w,hw,h₀,?_⟩
  rw [← h,← hy]
  exact hc

end ClassicalFPP.SectionEight.StarCoordinates
