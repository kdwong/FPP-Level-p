import AlgebraicFPP.CharacterUnitary
import AlgebraicFPP.SphericalEvaluation

/-! Pairing of two sections after removal of their common compact character. -/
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
variable {N : HC.{0} R.pair} (G : CharacterCoefficient R N)
local notation "b₀" => SectionNine.SphericalInduction.CompactPicture.lineForm
local notation "Y" => inCoordinates R N
local notation "X" => inCoordinates R M

theorem coefficient_at (k : K₀) (v : M.obj.V) :
    k.ofConv (F.coefficient v) = F.value (atPoint k.ofConv (X).coaction v) :=
  matrixCoefficient_atPoint (X).coaction k F.value v

theorem mixed_coefficient (v : N.obj.V) (w : M.obj.V) :
    mixedEvaluationCoefficient γ R.separates (Y).coaction (X).coaction
      G.value F.value (b₀) v w = γ.equiv (G.coefficient v) * F.coefficient w := by
  apply R.separates
  intro p
  let k := toConv p
  change k.ofConv _ = k.ofConv _
  rw [mixedEvaluationCoefficient_atPoint,← G.coefficient_at,← F.coefficient_at,map_mul]
  change conj ((γ.point k).ofConv _) * _ = _
  rw [γ.point_apply,Complex.conj_conj]

include hr hp in
theorem normalized_pairing (hχ : G.character = F.character) (v : N.obj.V) (w : M.obj.V) :
    GKCoordinates.algebraicMixedEvaluationForm (Y) (X) γ R.separates G.value F.value (b₀) Λ v w =
      Λ (γ.equiv (G.normalizedCoefficient v) * F.normalizedCoefficient w) := by
  have h : G.coefficient G.vector = F.coefficient F.vector := by
    apply R.separates
    intro p
    obtain ⟨k,rfl⟩ := R.point_surjective p
    rw [G.character_at,F.character_at,hχ]
  rw [GKCoordinates.algebraicMixedEvaluationForm_apply,F.mixed_coefficient γ G]
  apply congrArg Λ
  calc
    _ = (γ.equiv (φ) * (φ)) *
        (γ.equiv (G.normalizedCoefficient v) * F.normalizedCoefficient w) := by
      conv_lhs =>
        rw [← G.scale v,← F.scale w,h,γ.map_mul]
      ring
    _ = _ := by rw [F.unitary_character γ Λ hr hp,one_mul]

end CharacterCoefficient

end ClassicalFPP.ABPTV
