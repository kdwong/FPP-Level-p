import SharedGK.Modules.Basic
import AlgebraicFPP.QuaternionicAngularData
import AlgebraicFPP.ClassicalGoodRange
import AlgebraicFPP.LinearIntegratingCover
import AlgebraicFPP.QuaternionicLinearTheorem

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV
namespace InvariantDifferentials

open LieAlgebra ClassicalLinearRealGroup
variable {G A B : Type} [CommRing G] [HopfAlgebra ℝ G] [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ G)]
  {H : ClassicalLinearRealGroup G}
local notation "𝔤₀" => AlgebraicGroupLieAlgebra ℝ G

open Langlands.LinearAlgebraicGroups TauCeti.Comodule
variable {I : Type} [Fintype I] [DecidableEq I]
local notation "𝔤" => ℂ ⊗[ℝ] (AlgebraicGroupLieAlgebra ℝ G)

open SectionNine
attribute [local instance 100] LieRing.ofAssociativeRing
variable {G' : Type} [CommRing G'] [HopfAlgebra ℝ G']
  [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ G')]

open Matrix CategoryTheory SectionSix SectionSeven SectionEight
open SectionNine.TypeC
variable {g : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
  [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {n : ℕ} [NeZero n]
local notation "s" => SectionEight.opposite (n := n)
local notation "σ₀" => complexificationConjugation g
local notation "J₀" => Fin n ⊕ Fin n


/-- The quaternionic real form of type A. The compact representation on the
defining columns is constructed on a connected cover of the prescribed
maximal compact subgroup. The spectral assertion is used on that cover. -/
theorem theorem11_quaternionic (H' : ClassicalLinearRealGroup G')
    (e : AlgebraicGroupLieAlgebra ℝ G' ≃ₗ⁅ℝ⁆ g)
    (θ : g ≃ₗ⁅ℝ⁆ g) (hθ : IsCartanInvolution θ)
    (M : MatrixRealization (ℂ ⊗[ℝ] g) (Fin n ⊕ Fin n))
    (ht : ∀ X i j, M.φ (complexificationLieEquiv θ X) i j =
      -(TypeC.sign i * TypeC.sign j * M.φ X (s j) (s i)))
    (hr : ∀ X, complexificationLieEquiv θ X = X → M.φ (σ₀ X) = -(M.φ X)ᴴ)
    (hi : ClassicalGoodRange) (hs : QuaternionicAngularData) :
    Theorem11 G' H' := by
  letI := H'.simple
  intro A₁ a₁ a₂ P W
  letI := P.complex_isKilling
  intro C k hW
  obtain ⟨B₁,b₁,b₂,b₃,Q,K,d,hQ,hP,hk,hd⟩ :=
    exists_typeA_pair (H := H') e θ hθ M hr k
  have hr' : ∀ X : Q.k, M.φ (σ₀ X.val) = -(M.φ X.val)ᴴ :=
    fun X ↦ hr _ (by
      rw [← hQ]
      exact (cartan_compact_iff_complexTheta_fixed Q X.val).mp X.property)
  have h := theorem11_quaternionic_linear H' e Q K hP hk M
    (by rw [hQ]; exact ht) hr' d hd (hi Q K hP hk) (by
      intro D C hC hD
      exact hs Q K hP hk D C d (by rw [hC]; exact hd) (by rw [hC]; exact hr') hD)
  exact h A₁ P W C k hW

end InvariantDifferentials
end ABPTV
end ClassicalFPP
