import AlgebraicFPP.CharacterCoefficient
import ClassicalFPP.CompactAlgebraicCoordinateFunctional

/-! Unitarity of compact characters by invariant integration. -/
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

theorem character_product (p k : K₀) :
    (p*k).ofConv (φ) = p.ofConv (φ) * k.ofConv (φ) := by
  obtain ⟨g,rfl⟩ := R.pointsEquiv.surjective p
  obtain ⟨h,rfl⟩ := R.pointsEquiv.surjective k
  rw [← map_mul]
  change R.point (g*h) (φ) = R.point g (φ) * R.point h (φ)
  rw [F.character_at,F.character_at,F.character_at,map_mul]

theorem norm_product (p k : K₀) :
    (p*k).ofConv (C₀) = p.ofConv (C₀) * k.ofConv (C₀) := by
  have h (l : K₀) : l.ofConv (γ.equiv (φ)) = conj ((γ.point l).ofConv (φ)) := by
    rw [γ.point_apply,Complex.conj_conj]
  rw [map_mul,map_mul,map_mul,h,h,h,γ.point_mul,F.character_product,
    F.character_product,map_mul]
  ring

include hr hp in
theorem unitary_character : (C₀) = 1 := by
  have hn : (φ) ≠ 0 := by
    intro h
    have he := F.character_at 1
    rw [h,map_zero,map_one] at he
    exact zero_ne_one he
  have hu : Λ (C₀) ≠ 0 := fun he ↦ by
    have h := hp _ hn
    rw [he,Complex.zero_re] at h
    exact lt_irrefl _ h
  apply R.separates
  intro p
  let k := toConv p
  have he : atPoint k.ofConv (inferInstance : TauCeti.Comodule ℂ A A) (C₀) =
      k.ofConv (C₀) • (C₀) := by
    apply R.separates
    intro a
    rw [regular_eval_atPoint,map_smul,smul_eq_mul]
    exact (F.norm_product γ (toConv a) k).trans (mul_comm _ _)
  have h := hr k (C₀)
  rw [he,map_smul,smul_eq_mul] at h
  rw [map_one]
  exact mul_right_cancel₀ hu (h.trans (one_mul _).symm)

end CharacterCoefficient

end ClassicalFPP.ABPTV
