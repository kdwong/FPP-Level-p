import ClassicalFPP.SectionEightInducingCoordinates

/-! A parabolic character with its actual compact value on every component. -/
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

variable {B l ι : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  [P.pairCoordinates.Presentation] {L₀ : GKCoordinates B l} [L₀.Presentation]
  (N : SectionFour.RelativeNormalizedInductionData P.pairCoordinates L₀)
  (hp : N.parabolic = C.splitParabolic hd)
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (hK : ∀ a : ℂ ⊗[ℝ] A, a * a = a → a = 0 ∨ a = 1)
  (p : ι → B →ₐ[ℂ] ℂ) (hs : SeparatingPointFamily p)
  (hfix : ∀ i, atPoint ((p i).comp N.compact.coordinate.toAlgHom) P.adjoint
     (C.splitElement hd) = C.splitElement hd)
open Langlands.LinearAlgebraicGroups
variable (η : GroupLike ℂ (ℂ ⊗[ℝ] A))
  (hη : ∀ D, C.determinantTrace t (P.inclusion D) =
    tangentFunctional (ℂ ⊗[ℝ] A) D (η : ℂ ⊗[ℝ] A))

include hA hK hfix in
theorem differentialOn_invariant (i : ι) (Y : N.parabolic) :
    C.differentialOn hd T hδ t x hp (atPoint (p i) N.parabolicPair.adjoint Y) =
    C.differentialOn hd T hδ t x hp Y := by
  have he : (atPoint (p i) N.parabolicPair.adjoint Y).val =
      atPoint (p i) N.ambientPair.adjoint Y.val :=
    (atPoint_natural (p i) N.parabolic.incl.toLinearMap N.parabolic_adjoint Y).symm
  rw [C.differentialOn_apply,C.differentialOn_apply,he,N.compact.adjoint_at_point]
  exact C.inducing_invariant hd t x hA hK _ (hfix i) Y.val

include hη in
theorem differentialOn_tangent (Z : AlgebraicGroupLieAlgebra ℂ B) :
    C.differentialOn hd T hδ t x hp (N.parabolicPair.inclusion Z) =
      tangentFunctional B Z (N.compact.coordinate (η : ℂ ⊗[ℝ] A)) := by
  have he : (N.parabolicPair.inclusion Z).val = P.inclusion (N.compact.tangent Z) :=
    (DFunLike.congr_fun N.parabolic_inclusion Z).trans
      (DFunLike.congr_fun N.compact.inclusion_eq Z)
  have hk : (N.parabolicPair.inclusion Z).val ∈ P.k := by
    rw [he,← (show P.inclusion.range = P.k from P.range_eq_fixed)]
    exact ⟨_,rfl⟩
  rw [C.differentialOn_compact hd T hδ t x hp _ hk,he,hη]
  exact (LinearMap.congr_fun (N.compact.tangent_eq Z) (η : ℂ ⊗[ℝ] A)).symm

/-- The prescribed compact character is restricted to the full compact
Levi. The half-density is already included in the differential. -/
def parabolicCharacter (T : DiagonalChamber C z) (hδ : δ ≤ 1) (t : ℂ) (x : I → ℝ)
    (hp : N.parabolic = C.splitParabolic hd)
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
    (hK : ∀ a : ℂ ⊗[ℝ] A, a * a = a → a = 0 ∨ a = 1)
    (hs : SeparatingPointFamily p)
    (hfix : ∀ i, atPoint ((p i).comp N.compact.coordinate.toAlgHom) P.adjoint
      (C.splitElement hd) = C.splitElement hd)
    (hη : ∀ D, C.determinantTrace t (P.inclusion D) =
      tangentFunctional (ℂ ⊗[ℝ] A) D (η : ℂ ⊗[ℝ] A)) :
    PairCharacter N.parabolicPair where
  value := ⟨N.compact.coordinate (η : ℂ ⊗[ℝ] A),
    IsGroupLikeElem.map N.compact.coordinate η.isGroupLikeElem_val⟩
  differential := C.differentialOn hd T hδ t x hp
  adjoint Y := by
    let d := C.differentialOn hd T hδ t x hp
    apply tensor_eq_of_separatingPoints p hs
    intro i
    change LinearMap.tensorComponent _ (TensorProduct.map d.toLinearMap LinearMap.id
      (N.parabolicPair.adjoint.coact Y)) = _
    rw [LinearMap.tensorComponent_map,LinearMap.comp_id,LinearMap.tensorComponent_tmul,
      AlgHom.toLinearMap_apply,map_one,one_smul]
    exact C.differentialOn_invariant hd T hδ t x N hp hA hK p hfix i Y
  tangent := C.differentialOn_tangent hd T hδ t x N hp η hη

end ClassicalFPP.SectionEight.StarCoordinates
