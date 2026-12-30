import ClassicalFPP.SectionEightFineCartan
import AlgebraicFPP.Symplectic.WeightedTrace

/-! The compact character on each of the two halves of a content block. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open CompactFactor SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P} {n : ℕ}
  (C : StarCoordinates D n) (hD : D.HasKillingNorm)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "σ" => complexificationConjugation g
local notation "opp" => opposite (n := n)
local notation "R" => orthogonalPairingRootVector (opp) opposite_twice
open SectionFour
variable {F : Type} [CommRing F] [HopfAlgebra ℂ F]
  {Q : ProperThetaStableParabolic P F} (V : BottomLayerCartan D Q)
  (S : Sites (Fin n)) (hg : V.compactGrading = C.diagonalElement S.signedContent)
local notation "j₀" => Sites.fineAxis S
local notation "D₀" => Sites.fineEigen S
local notation "S₀" => Sites.fineSign S
local notation "M₀" => Matrix (Fin n) (Fin n) ℂ
local notation "ι₀" => LieSubalgebra.inclusion Q.cartan_le_levi
namespace StarCoordinates
open PolarRestriction
local notation "M₁" => StarCoordinates.fineRealization C V S hg
local notation "a₁" => StarCoordinates.fineBasis C V S
local notation "e₁" => StarCoordinates.fineCompact C S
local notation "s₁" => (fun i ↦ side ((j₀) i))
variable (ξ : Module.Dual ℂ D.h)
local notation "W₁" => (fun i ↦ ξ ((e₁) i))

theorem fine_between_rows (X : Q.l) (hx : X.val ∈ P.k)
    (i k : Fin n) (h : (s₁) i ≠ (s₁) k) :
    (M₁).matrix X i k = 0 :=
  (matrixTheta_eq_self_iff side _).mp (C.compact_fixed ⟨_,hx⟩) _ _ h

theorem fine_unit_compact (i k : Fin n) (h : S.content i = S.content k)
    (hs : (s₁) i = (s₁) k) (Y : Q.l) (hY : (M₁).matrix Y = Matrix.single i k 1) :
    Y.val ∈ P.k := by
  obtain ⟨X,hX,hφ⟩ := C.fine_single V S hg i k h
  have he : Y = X := C.fineMatrix_injective V S hg (hY.trans hX.symm)
  subst Y
  rw [cartan_compact_iff_complexTheta_fixed]
  apply C.phi.injective
  apply Subtype.ext
  change (C.phi (complexificationLieEquiv P.theta X.val)).val = (C.phi X.val).val
  rw [C.theta,hφ,matrixTheta_eq_self_iff]
  intro b d hbd
  by_contra hn
  have ho (x : J) : side (opposite x) = !side x := by cases x <;> rfl
  rcases S.fineLevel.locations i k b d hn with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hbd hs
  change side ((j₀) i) = side ((j₀) k) at hs
  exact hbd (by rw [ho,ho,hs])

def fineCharacter : Q.l →ₗ[ℂ] ℂ :=
  (weightedTrace (W₁)).comp (M₁).matrix.toLinearMap

theorem fineCharacter_lie
    (hw : ∀ i k, S.content i = S.content k → (s₁) i = (s₁) k → (W₁) i = (W₁) k)
    (X Y : Q.l) (hX : X.val ∈ P.k) :
    C.fineCharacter V S hg ξ ⁅X,Y⁆ = 0 := by
  change weightedTrace (W₁) ((M₁).matrix ⁅X,Y⁆) = _
  rw [(M₁).matrix.map_lie]
  apply weightedTrace_bracket
  intro i k hn
  exact hw i k (Classical.byContradiction fun h ↦ hn (C.fineMatrix_entry V S hg X i k h))
    (Classical.byContradiction fun h ↦ hn (C.fine_between_rows V S hg X hX i k h))

theorem fineCharacter_cartan (T : D.h) :
    C.fineCharacter V S hg ξ ((ι₀) (V.includeCompact T)) = ξ T := by
  let f := ((C.fineCharacter V S hg ξ).comp (ι₀).toLinearMap).comp V.includeCompact
  have he : f = ξ := by
    apply (e₁).ext
    intro i
    change weightedTrace (W₁) ((M₁).matrix ((ι₀) ((a₁) i))) = ξ ((e₁) i)
    rw [C.fine_cartan_single V S hg,weightedTrace_single,if_pos rfl]
  exact LinearMap.congr_fun he T

end StarCoordinates

end ClassicalFPP.SectionEight
