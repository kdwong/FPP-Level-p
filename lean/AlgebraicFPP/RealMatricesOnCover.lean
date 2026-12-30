import SharedGK.Modules.Basic
import AlgebraicFPP.GraphCompactTorus
import AlgebraicFPP.RealMatrixTorus

noncomputable section
open scoped Classical TensorProduct ComplexConjugate
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open Langlands.LinearAlgebraicGroups TauCeti.Comodule Module WithConv
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 470000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionNine.TypeBD.Matrices
open LieAlgebra ABPTV ABPTV.InvariantDifferentials RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} {D : CompactWeightData P} {n : ℕ} {odd : Bool}
  (C : Matrices D n odd)
local notation "J" => Fin odd.toNat ⊕ Fin n ⊕ Fin n


/-- Inflation leaves the isotropic coordinates and their order unchanged. -/
def onCover (p : Inflation A B) : Matrices (p.weights D) n odd :=
  ⟨C.phi,C.injective,C.units,C.theta,C.q,C.diagonal,C.order,C.nonneg⟩

/-- On a primitive compact axis the two eigenvalues on the corresponding
plane are 1 and −1. The complementary space is fixed. -/
theorem integral_axes :
    ∃ a : Fin n → (Fin odd.toNat ⊕ Fin n ⊕ Fin n) → ℤ,
      ∀ i, C.phi (C.axes i).val.val = Matrix.diagonal (fun j ↦ (a i j : ℂ)) := by
  refine ⟨fun i ↦ Sum.elim (fun _ ↦ 0)
    (Sum.elim (fun j ↦ if i = j then 1 else 0) (fun j ↦ if i = j then -1 else 0)),
    fun i ↦ ?_⟩
  rw [C.diagonal]
  apply congrArg Matrix.diagonal
  funext j
  rcases j with j|j|j <;> simp [entries,C.axes_apply,apply_ite Int.cast] <;>
    by_cases h : i = j <;> simp [h, Pi.single_apply, Ne.symm]

end ClassicalFPP.SectionNine.TypeBD.Matrices
