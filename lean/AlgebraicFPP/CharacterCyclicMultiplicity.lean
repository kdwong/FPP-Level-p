import AlgebraicFPP.CharacterCyclicQuotient
import AlgebraicFPP.CompactInCoordinates

/-! Multiplicity one and a normalized rational section in the cyclic submodule. -/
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
local notation "Y" => F.cyclicModule
local notation "i₀" => GK.linear F.cyclicInclusion.hom
local notation "w" => F.generator
variable (hs : ∀ v u, (∀ k, F.value (M.obj.compactAction k v) =
      F.value (M.obj.compactAction k u)) → v = u)

include hs in
theorem generator_section {V : Type} [AddCommGroup V] [Module ℂ V]
    (c : TauCeti.Comodule ℂ A V) (b : V ≃ₗ[ℂ] ℂ)
    (hb : ∀ k v, b (R.action c k v) = F.character k * b v) :
    letI := c
    letI := (inCoordinates R (Y)).coaction
    Module.finrank ℂ (TauCeti.Comodule.Hom ℂ A V (Y).obj.V) = 1 ∧
    ∃ j : TauCeti.Comodule.Hom ℂ A V (Y).obj.V, j (b.symm 1) = w := by
  letI := c
  letI := (inCoordinates R (Y)).coaction
  obtain ⟨E,hE⟩ := compact_in_coordinates (inCoordinates R (Y)) c
  let T : (R.action c).IntertwiningMap (Y).obj.compactAction :=
    ⟨b.toLinearMap.smulRight w,fun k ↦ LinearMap.ext fun v ↦ by
      change b (R.action c k v) • w = (Y).obj.compactAction k (b v • w)
      rw [hb,map_smul,F.generator_eigen,mul_smul,smul_comm]⟩
  have hT : T (b.symm 1) = w := by
    change b (b.symm 1) • w = w
    rw [b.apply_symm_apply,one_smul]
  obtain ⟨j,hj⟩ := E.surjective T
  have hj₁ : j (b.symm 1) = w := by rw [← hE,hj,hT]
  refine ⟨?_,j,hj₁⟩
  letI : AddCommGroup (TauCeti.Comodule.Hom ℂ A V (inCoordinates R (Y)).V) :=
    Module.addCommMonoidToAddCommGroup ℂ
  have hj₀ : j ≠ 0 := by
    intro h
    apply F.vector_ne_zero
    rw [← F.inclusion_generator,← hj₁,h]
    exact map_zero (i₀)
  apply (finrank_eq_one_iff_of_nonzero' j hj₀).mpr
  intro q
  let v₀ := b.symm 1
  have he (k : R.K) : (Y).obj.compactAction k (E q v₀) = F.character k • E q v₀ := by
    have h : R.action c k v₀ = F.character k • v₀ := by
      apply b.injective
      rw [hb,map_smul,smul_eq_mul]
    rw [← (E q).isIntertwining _ _,h,map_smul]
  let a := F.value ((i₀) (E q v₀))
  have hq : E q v₀ = a • w := F.generator_line hs _ he
  refine ⟨a,E.injective ?_⟩
  rw [map_smul,hj]
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  change a • (b v • w) = E q v
  have hv : b v • v₀ = v := by
    apply b.injective
    rw [map_smul,smul_eq_mul,show b v₀ = 1 from b.apply_symm_apply _,mul_one]
  exact (smul_comm a (b v) w).trans (by rw [← hq,← map_smul,hv])

end CharacterCoefficient

end ClassicalFPP.ABPTV
