import SharedGK.Modules.Basic
import AlgebraicFPP.LinearTangentTransport
import AlgebraicFPP.GeneratedGraphCover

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

namespace ClassicalFPP.CompactFactor
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionNine LieAlgebra
open ABPTV


variable {A B W : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [CommRing W] [HopfAlgebra ℝ W]
  {g : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
  [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {J V : Type} [Fintype J] [DecidableEq J] [Nonempty J] [AddCommGroup V]
  [Module ℂ V] [FiniteDimensional ℂ V]
  (P : CartanPair A g) (M : MatrixRealization (ℂ ⊗[ℝ] g) J)
  (d : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] B) V) (b : Basis J ℂ V)
  (i : A →ₐc[ℝ] W) (r : (ℂ ⊗[ℝ] B) →ₐc[ℂ] (ℂ ⊗[ℝ] W))
local notation "𝕎" => ℂ ⊗[ℝ] W
local notation "π₀" => Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) i
variable (U : Submodule ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] W)))
local notation "S" => (U : Set (AlgebraicGroupLieAlgebra ℂ (𝕎)))
local notation "s₀" => restrict (A := W) (S)
local notation "Z" => coordinate (A := W) (S)
local notation "d₀" => corestrictRationalComodule r.toCoalgHom d

/-- Identification of the two graph projections before specialization
to the product of the compact groups. -/
theorem linear_generated_cover
    (he : ∀ D, D ∈ U ↔ tangentMatrix d b (coordinateTangentMap r D) =
        M.φ (P.inclusion (coordinateTangentMap (π₀) D)))
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
    (hc : ∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1)
    (hr : ∀ X ∈ U, (CoordinateConjugation.complexification W).tangent X ∈ U)
    (ht : ∀ E, coordinateTangentMap (s₀) E ∈ U)
    (hu : ∀ t, ∃! D, D ∈ U ∧ coordinateTangentMap (π₀) D = t) :
    ∃ p : Inflation A (Z), p.pullℂ = (s₀).comp (π₀) ∧
      ∀ X, tangentMatrix (corestrictRationalComodule (s₀).toCoalgHom (d₀)) b X =
        M.φ ((p.upstairs P).inclusion X) := by
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) :=
    FiniteDimensional.of_injective P.inclusion.toLinearMap P.injective_inclusion
  exact tangent_matrix_of_linear_cover (W := W) P M d b (π₀) r (S)
    he (T := Z) (s₀) ht (graph_cover i U hA hc hr ht hu)

end ClassicalFPP.CompactFactor
