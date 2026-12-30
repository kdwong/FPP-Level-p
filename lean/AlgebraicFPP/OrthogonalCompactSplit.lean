import AlgebraicFPP.OrthogonalBlockDecomposition
import ClassicalFPP.CartanEigenspaces
import ClassicalFPP.SectionSixNilradical

/-! Complementary compact tangent algebras of the two orthogonal summands. -/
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
  {P : CartanPair A g}
  (φ : (ℂ ⊗[ℝ] g) ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix o))
  (s : Set J) (H : ℂ ⊗[ℝ] g)
local notation "θ" => complexificationLieEquiv (CartanPair.theta P)
local notation "σ" => complexificationConjugation g
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)

variable (c : J → Bool)
  (hθ : ∀ X, (φ (complexificationLieEquiv P.theta X)).val = matrixTheta c (φ X).val)
  (hH : H ∈ P.k)

include hθ hH in
theorem block_theta (X : 𝔤) (h : X ∈ block φ s H) : θ X ∈ block φ s H := by
  refine ⟨?_,?_⟩
  · rw [hθ X]
    intro i j he
    exact h.1 i j (right_ne_zero_of_mul he)
  have he := (θ).map_lie X H
  rw [(cartan_compact_iff_complexTheta_fixed P H).mp hH,h.2,map_zero] at he
  exact he.symm

include hθ hH in
theorem block_compact_split (ho : Function.Involutive o)
    (hs : ∀ i, o i ∈ s ↔ i ∈ s) (d : J → ℂ)
    (hd : (φ H).val = Matrix.diagonal d)
    (he : ∀ i j, d i = d j → (i ∈ s ↔ j ∈ s))
    (D : 𝔨) (hD : ⁅P.inclusion D,H⁆ = 0) :
    ∃ E : 𝔨, P.inclusion E ∈ block φ s H ∧
      ∃ F : 𝔨, P.inclusion F ∈ block φ sᶜ H ∧ E + F = D := by
  obtain ⟨Y,hY,Z,hZ,h⟩ := block_decomposition φ s H ho hs d hd he _ hD
  have hD' : P.inclusion D ∈ P.k := by
    rw [← (show P.inclusion.range = P.k from P.range_eq_fixed)]
    exact ⟨D,rfl⟩
  have hh := congrArg (θ) h
  rw [map_add,(cartan_compact_iff_complexTheta_fixed P _).mp hD'] at hh
  have hu := block_unique φ s H
    (block_theta φ s H c hθ hH Y hY) (block_theta φ sᶜ H c hθ hH Z hZ) hY hZ
    (hh.trans h.symm)
  have lift (X : 𝔤) (hx : θ X = X) : ∃ T, P.inclusion T = X := by
    change X ∈ P.inclusion.range
    rw [show P.inclusion.range = P.k from P.range_eq_fixed]
    exact (cartan_compact_iff_complexTheta_fixed P X).mpr hx
  obtain ⟨E,rfl⟩ := lift Y hu.1
  obtain ⟨F,rfl⟩ := lift Z hu.2
  exact ⟨E,hY,F,hZ,P.injective_inclusion ((map_add _ E F).trans h)⟩

end ClassicalFPP.CompactFactor
