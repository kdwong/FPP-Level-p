import AlgebraicFPP.OrthogonalCompactSplit
import AlgebraicFPP.OrthogonalBlockSum
import ClassicalFPP.ParabolicConjugation
import ClassicalFPP.ParabolicLeviReductive

/-! Paired eigenspaces of an imaginary compact grading. -/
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

/-- A union of paired eigenspaces of an imaginary compact grading.
Both sides of the decomposition are defined over the original real form. -/
structure OrthogonalCut (Q : ProperThetaStableParabolic P F)
    (φ : (ℂ ⊗[ℝ] g) ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix o))
    (s : Set J) where
  involutive : Function.Involutive o
  card : 2 < Fintype.card J
  opposite : ∀ i, o i ∈ s ↔ i ∈ s
  color : J → Bool
  theta : ∀ X, (φ (complexificationLieEquiv P.theta X)).val = matrixTheta color (φ X).val
  eigenvalue : J → ℂ
  diagonal : (φ Q.grading.val).val = Matrix.diagonal eigenvalue
  separate : ∀ i j, eigenvalue i = eigenvalue j → (i ∈ s ↔ j ∈ s)
  real_left : ∀ X, Supported s (φ X).val →
    Supported s (φ (complexificationConjugation g X)).val
  real_right : ∀ X, Supported sᶜ (φ X).val →
    Supported sᶜ (φ (complexificationConjugation g X)).val

namespace OrthogonalCut
variable (C : OrthogonalCut Q φ s)

def complement : OrthogonalCut Q φ sᶜ where
  involutive := C.involutive
  card := C.card
  opposite i := not_congr (C.opposite i)
  color := C.color
  theta := C.theta
  eigenvalue := C.eigenvalue
  diagonal := C.diagonal
  separate i j h := not_congr (C.separate i j h)
  real_left := C.real_right
  real_right := by simpa only [compl_compl] using C.real_left

theorem grading_compact (Q : ProperThetaStableParabolic P F) : Q.grading.val ∈ P.k := by
  obtain ⟨T,hT⟩ := Q.imaginary_compact
  exact ⟨Complex.I ⊗ₜ[ℝ] T,hT.symm⟩

theorem mem_levi (Q : ProperThetaStableParabolic P F) (X : 𝔤) :
    X ∈ Q.l ↔ ⁅X,Q.grading.val⁆ = 0 := by
  rw [Q.mem_levi_iff_grading_lie_eq_zero,← lie_skew X,neg_eq_zero]

include C in
theorem real_block (X : 𝔤) (h : X ∈ block φ s (H)) :
    σ X ∈ block φ s (H) := by
  refine ⟨C.real_left X h.1,?_⟩
  have he := (σ).map_lie X (H)
  rw [Q.conjugation_grading,h.2,map_zero,lie_neg] at he
  exact neg_eq_zero.mp he.symm

include C in
theorem cartan_block (X : 𝔤) (h : X ∈ block φ s (H)) :
    complexificationLieEquiv P.theta X ∈ block φ s (H) :=
  block_theta φ s (H) C.color C.theta (grading_compact Q) X h

include C in
theorem split_tangent (D : 𝔨) (hD : ⁅P.inclusion D,(H)⁆ = 0) :
    ∃ E : 𝔨, P.inclusion E ∈ block φ s (H) ∧
      ∃ L : 𝔨, P.inclusion L ∈ block φ sᶜ (H) ∧ E + L = D :=
  block_compact_split φ s (H) C.color C.theta (grading_compact Q) C.involutive
    C.opposite C.eigenvalue C.diagonal C.separate D hD

end OrthogonalCut

end ClassicalFPP.CompactFactor
