import SharedGK.Modules.Basic
import AlgebraicFPP.RealMatricesOnCover
import AlgebraicFPP.LinearIntegratingTorus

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


variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [NeZero n]

/-- The linear cover of the real special linear form carries the
defining columns and the primitive compact rotations simultaneously. -/
theorem linear_cover (K : CompactRealization A)
    (hk : ∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1)
    (hP : P.AdjointDefinedOverReal)
    (hr : ∀ X : P.k, C.phi (complexificationConjugation g X.val) = -(C.phi X.val).conjTranspose)
    (R : CompactTorusMap D C.axes 1) :
    ∃ (B' : Type) (_ : CommRing B') (_ : HopfAlgebra ℝ B')
      (_ : Algebra.FiniteType ℂ (ℂ ⊗[ℝ] B')) (_ : CompactRealization B')
      (p : Inflation A B') (d : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] B') (J → ℂ)),
      (∀ x : ℂ ⊗[ℝ] B', x*x = x → x = 0 ∨ x = 1) ∧
      (p.upstairs P).AdjointDefinedOverReal ∧
      Nonempty (CompactTorusMap (p.weights D) (C.onCover p).axes 1) ∧
      letI := d
      ∀ X, (C.phi ((p.upstairs P).inclusion X)).toLin' = lieAction (J → ℂ) X := by
  obtain ⟨a,ha⟩ := C.integral_axes
  let M : MatrixRealization (ℂ ⊗[ℝ] g) (Fin odd.toNat ⊕ Fin n ⊕ Fin n) :=
    ⟨C.phi,C.injective,C.units⟩
  exact exists_linear_torus P K M hk hP hr R a ha

end ClassicalFPP.SectionNine.TypeBD.Matrices
