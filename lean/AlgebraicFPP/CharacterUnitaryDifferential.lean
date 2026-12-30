import AlgebraicFPP.CharacterUnitary
import ClassicalFPP.CoordinateTangentConjugation
import ClassicalFPP.RationalTangent

/-! The differential of a compact character is skew with respect to the real structure. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

open RationalComodule
variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} {R : P.Presentation} {M : HC.{0} R.pair}
namespace CharacterCoefficient
variable (F : CharacterCoefficient R M)
open WithConv
open scoped ComplexConjugate
variable (γ : CoordinateConjugation A) (Λ : Module.Dual ℂ A)
  (hr : ∀ k : WithConv (A →ₐ[ℂ] ℂ), ∀ a,
      Λ (atPoint k.ofConv (inferInstance : TauCeti.Comodule ℂ A A) a) = Λ a)
  (hp : ∀ a, a ≠ 0 → 0 < (Λ (γ.equiv a * a)).re)
local notation "φ" => F.coefficient F.vector
local notation "C₀" => γ.equiv (φ) * (φ)
local notation "K₀" => WithConv (A →ₐ[ℂ] ℂ)

theorem skew_differential (η : GroupLike ℂ A) (hu : γ.equiv (η:A) * (η:A) = 1)
    (D : AlgebraicGroupLieAlgebra ℂ A) :
    conj (tangentFunctional A (γ.tangent D) (η:A)) + tangentFunctional A D (η:A) = 0 := by
  have hz : tangentFunctional A D 1 = 0 := by
    change Coalgebra.counit (R := ℂ) (D.val 1) = 0
    rw [D.val.map_one_eq_zero,map_zero]
  have h := congrArg (tangentFunctional A D) hu
  rw [tangentFunctional_mul,γ.counit,η.isGroupLikeElem_val.counit_eq_one,
    map_one,one_mul,mul_one,hz] at h
  rw [← γ.functional_tangent D]
  change conj (conj (tangentFunctional A D (γ.equiv (η:A)))) + _ = _
  rw [Complex.conj_conj]
  exact h

include hr hp in
theorem unitary_differential (η : GroupLike ℂ A) (hη : ∀ k, R.point k (η:A) = F.character k)
    (D : AlgebraicGroupLieAlgebra ℂ A) :
    conj (tangentFunctional A (γ.tangent D) (η:A)) + tangentFunctional A D (η:A) = 0 := by
  have he : (η:A) = (φ) := by
    apply R.separates
    intro p
    obtain ⟨k,rfl⟩ := R.point_surjective p
    rw [hη,F.character_at]
  apply skew_differential γ η _ D
  rw [he,F.unitary_character γ Λ hr hp]

end CharacterCoefficient

end ClassicalFPP.ABPTV
