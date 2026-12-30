import AlgebraicFPP.OrthogonalCutSummands

/-! Refinement of a paired centralizer on a fixed real summand. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
local notation "B" => ℂ ⊗[ℝ] A
local notation "G" => WithConv (A →ₐ[ℝ] ℝ)

open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {J : Type} [Fintype J] [DecidableEq J] {o : J → J}
  {g : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {F : Type} [CommRing F] [HopfAlgebra ℂ F] {Q : ProperThetaStableParabolic P F}
  {φ : (ℂ ⊗[ℝ] g) ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix o)}
  {s : Set J}
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)
local notation "H" => ((ProperThetaStableParabolic.grading Q) : 𝔤)
local notation "σ" => complexificationConjugation g


variable {F' : Type} [CommRing F'] [HopfAlgebra ℂ F']
  {Q' : ProperThetaStableParabolic P F'}
local notation "L₁" => block φ s Q.grading.val
local notation "L₂" => block φ sᶜ Q.grading.val
local notation "L₃" => block φ s Q'.grading.val
local notation "L₄" => block φ sᶜ Q'.grading.val


structure OrthogonalRefinement (Q : ProperThetaStableParabolic P F)
    (Q' : ProperThetaStableParabolic P F')
    (φ : (ℂ ⊗[ℝ] g) ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix o))
    (s : Set J) where
  cut : OrthogonalCut Q' φ s
  left : block φ s Q'.grading.val ≤ block φ s Q.grading.val
  right : block φ sᶜ Q'.grading.val = block φ sᶜ Q.grading.val

def OrthogonalCut.refineDiagonal (C : OrthogonalCut Q φ s)
    (Q' : ProperThetaStableParabolic P F') (d : J → ℂ)
    (hd : (φ Q'.grading.val).val = Matrix.diagonal d)
    (he : ∀ i j, d i = d j → C.eigenvalue i = C.eigenvalue j)
    (hc : ∀ i j, i ∉ s → C.eigenvalue i = C.eigenvalue j → d i = d j) :
    OrthogonalRefinement Q Q' φ s where
  cut := {
    involutive := C.involutive
    card := C.card
    opposite := C.opposite
    color := C.color
    theta := C.theta
    eigenvalue := d
    diagonal := hd
    separate := fun i j h ↦ C.separate i j (he i j h)
    real_left := C.real_left
    real_right := C.real_right }
  left := by
    intro X h
    refine ⟨h.1,?_⟩
    rw [centralizer_coordinates φ Q.grading.val C.eigenvalue C.diagonal,commute_diagonal_iff]
    have hx := (centralizer_coordinates φ Q'.grading.val d hd X).mp h.2
    exact fun i j hij ↦ he i j ((commute_diagonal_iff _ _).mp hx i j hij)
  right := by
    apply SetLike.ext
    intro X
    change (Supported sᶜ (φ X).val ∧ ⁅X,Q'.grading.val⁆ = 0) ↔
      (Supported sᶜ (φ X).val ∧ ⁅X,Q.grading.val⁆ = 0)
    rw [centralizer_coordinates φ Q'.grading.val d hd,
      centralizer_coordinates φ Q.grading.val C.eigenvalue C.diagonal,
      commute_diagonal_iff,commute_diagonal_iff]
    constructor
    · rintro ⟨hm,hx⟩
      exact ⟨hm,fun i j hij ↦ he i j (hx i j hij)⟩
    rintro ⟨hm,hx⟩
    exact ⟨hm,fun i j hij ↦ hc i j (hm i j hij).1 (hx i j hij)⟩

end ClassicalFPP.CompactFactor
