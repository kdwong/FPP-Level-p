import ClassicalFPP.SectionEightBlockTransport
import ClassicalFPP.SectionEightExchangeExponent
import ClassicalFPP.SectionEightResidualTrace
import ClassicalFPP.SectionEightAxialTrace
import ClassicalFPP.SectionEightWallStabilizer
import ClassicalFPP.SectionEightIntertwiningProduct
import AlgebraicFPP.CharacterReciprocity

/-! From a block functional to an operator with the specified action on areas. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open RationalComodule Langlands.HarishChandra ABPTV CategoryTheory OrdinaryGrading
open SectionNine Signed Areas
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*(r+1) + δ)
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
  {R : P.pairCoordinates.Presentation}

local notation "I" => Fin (r+1)
local notation "q" => C.splitParabolic hd
local notation "M" => stabilizerGroup P (C.splitElement hd) R
variable (t : ℝ)
  (X : (Fin (r+1) → ℝ) → HC.{0} R.pair)
  (F : ∀ x, CharacterCoefficient R (X x))
  (hχ : ∀ x y, (F x).character = (F y).character)
  (hF : ∀ x y, (F x).InducingEvaluation (stabilizerGroup P (C.splitElement hd) R)
    (C.splitParabolic hd) (fun Z ↦ splitExponent δ x (C.axial hd Z.val) +
      C.residualTrace hd (t:ℂ) Z.val) (X y))
  {V : Type} [AddCommGroup V] [Module ℂ V] {τ : Representation ℂ R.K V}
  (ε : ℝ) (hs : ε = 1 ∨ ε = -1)
  (e : V ≃ₗ[ℂ] alternating (Index (r+1) δ))
  (he : ∀ x k v, C.exteriorDirection hd ε (e (τ k v)) =
    (F x).character k • R.pair.adjoint k (C.exteriorDirection hd ε (e v)))
  (U : ∀ x, (Fin (r+1) → ℂ) ≃ₗ[ℂ] τ.IntertwiningMap (X x).obj.compactAction)
  (hu : ∀ x z v, (F x).value (U x z v) = areaDual δ z (e v))

local notation "s₀" => (fun x ↦ CharacterCoefficient.vector (F x))
local notation "U₀" => (fun x ↦ planeMaps (U x))

include hA hK hχ hF hs he hu in
theorem block_operator (x y d : I → ℝ) (hd₀ : ∀ j, 0 ≤ d j)
    (T : (I → ℝ) → Prop)
    (heq : ∀ f, T f → ∀ i j, d i = d j → f i = f j)
    (hz : ∀ f, T f → ∀ i, d i = 0 → f i = 0)
    (h : (F x).HasBlockFunctional M (q)
      (fun Z ↦ splitExponent δ y (C.axial hd Z.val) + C.residualTrace hd (t:ℂ) Z.val)
      (stabilizerImage P (C.blockElement hd d) R)) :
    fixedOnAreas X s₀ U₀ x y T := by
  obtain ⟨p,hv,hp⟩ := (hF y x).intertwiner (hχ y x) h
  let H := C.blockElement hd d
  exact ⟨p,hv,fun f hf ↦ C.transport_areas hd hA hK (F x) (F y).value
    (hF y x).separates p (stabilizerImage P H R) hp ε hs e (he x) (U x) (U y)
    (hu x) (hu y) d hd₀ (stabilizerImage_mem P H R) f (heq f hf) (hz f hf)⟩

end ClassicalFPP.SectionEight.StarCoordinates
