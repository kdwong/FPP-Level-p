import AlgebraicFPP.MatrixInnerCentrality
import AlgebraicFPP.SphericalMatrixAdjoint

noncomputable section
open scoped Classical TensorProduct
open Langlands.RealCoveringGroups Langlands.HarishChandra WithConv
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine.CompactInduction
open ActiveBlock LieAlgebra ABPTV RationalComodule

attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {T : Type} [Fintype T] [DecidableEq T]
local notation "I" => Fin (n+1)
local notation "J" => Fin (n+1) × T
local notation "Small" => Matrix T T ℂ
local notation "PairMat" => Matrix (T ⊕ T) (T ⊕ T) ℂ
local notation "Full" => Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ


variable {l : Type} [LieRing l] [LieAlgebra ℂ l]
    (L : l ≃ₗ⁅ℂ⁆ (Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ))

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A] [FiniteDimensional ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} [R : P.Presentation]

open InnerConjugacy
local notation "U" => UniversalEnvelopingAlgebra ℂ l
variable [Nonempty T]

/-- The compact action commutes with the centre whenever its adjoint action
is inner. This formulation allows disconnected compact groups. -/
theorem compact_center_commute (X : GK.{0} R.pair)
    (hinner : ∀ k : R.K, ∃ g : (Full)ˣ, ∀ Z,
      matrixAdjoint R L k Z = g.val * Z * (↑g⁻¹ : Full))
    (z : Subalgebra.center ℂ U) (k : R.K) (x : X.V) :
    X.compactAction k (UniversalEnvelopingAlgebra.lift ℂ X.lieAction z.val x) =
      UniversalEnvelopingAlgebra.lift ℂ X.lieAction z.val (X.compactAction k x) := by
  obtain ⟨g,hg⟩ := hinner k
  exact central_covariance R.pair X k
    (FixesCenter.of_conjugate L (pointAdjoint R.pair k)
      (matrix_inner_fixesCenter (matrixAdjoint R L k) g hg)) z x

end ClassicalFPP.SectionNine.CompactInduction
