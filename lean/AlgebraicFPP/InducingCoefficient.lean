import AlgebraicFPP.CharacterReciprocity
import AlgebraicFPP.CompactEigenvector
import AlgebraicFPP.CompactCharacterIdeal

/-! The enveloping algebra coefficient of a normalized inducing functional. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

open RationalComodule UniversalEnvelopingAlgebra
variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation]
  {X Y : HC.{0} R.pair}
local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "Z₀" => Subalgebra.center ℂ (U)
local notation "i₀" => UniversalEnvelopingAlgebra.ι ℂ
local notation "ρ" => UniversalEnvelopingAlgebra.lift ℂ X.obj.lieAction
namespace CharacterCoefficient
variable (F : CharacterCoefficient R X)

/-- The coefficient $u\mapsto f(u v)$ of the compact character vector. -/
def envelopingValue : Module.Dual ℂ (U) where
  toFun u := F.value (ρ u F.vector)
  map_add' u v := by rw [map_add,LinearMap.add_apply,map_add]
  map_smul' c u := by rw [map_smul,LinearMap.smul_apply,map_smul,RingHom.id_apply]

theorem envelopingValue_center {χ : (Z₀) →ₐ[ℂ] ℂ}
    (hχ : HasInfinitesimalCharacter X.obj.lieAction χ) (z : Z₀) :
    F.envelopingValue z.val = χ z := by
  change F.value (ρ z.val F.vector) = _
  rw [hχ z F.vector,map_smul,F.normalized,smul_eq_mul,mul_one]

theorem envelopingValue_ideal (η : GroupLike ℂ A)
    (he : ∀ k, F.character k = R.point k (η:A))
    (u : U) (hu : u ∈ compactCharacterIdeal P.inclusion (fun D ↦ tangentFunctional A D (η:A))) :
    F.envelopingValue u = 0 := by
  have h : ∀ k, (inCoordinates R X).compactAction k F.vector = R.point k (η:A) • F.vector := by
    intro k
    change X.obj.compactAction k F.vector = _
    rw [F.eigen,he]
  have hv := compact_eigenvector_differential (inCoordinates R X) F.vector η h
  change F.value (ρ u F.vector) = _
  rw [compactCharacterIdeal_kills P.inclusion _ X.obj.lieAction F.vector hv hu,map_zero]

theorem envelopingValue_powers {M : Subgroup R.K} {q : LieSubalgebra ℂ g} {α : q → ℂ}
    (h : F.InducingEvaluation M q α Y) (Z : q) (n : ℕ) :
    F.envelopingValue ((i₀ Z.val)^n) = α Z ^ n := by
  change F.value (ρ ((i₀ Z.val)^n) F.vector) = _
  induction n with
  | zero => rw [pow_zero,pow_zero,map_one,Module.End.one_apply,F.normalized]
  | succ n ih =>
    rw [pow_succ',map_mul,Module.End.mul_apply,UniversalEnvelopingAlgebra.lift_ι_apply,
      h.differential,ih,pow_succ']

end CharacterCoefficient

end ClassicalFPP.ABPTV
