import SharedGK.Modules.Basic
import ClassicalFPP.OrdinaryInductionKernelTrace

/-! The modular character on passage to the equal-exponent blocks. -/
noncomputable section
open CategoryTheory Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open Representations RationalComodule OrdinaryInduction SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A B g m : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
    {P : GKCoordinates A g} [hP : P.Presentation] {M : GKCoordinates B m} [hM : M.Presentation]


namespace ParityTensor
variable {D E x y : Type} [CommRing D] [HopfAlgebra ℂ D] [CommRing E] [HopfAlgebra ℂ E]
    [LieRing x] [LieAlgebra ℂ x] [LieRing y] [LieAlgebra ℂ y]
    {L : GKCoordinates D x} [hL : L.Presentation] {Q : GKCoordinates E y} [hQ : Q.Presentation]
    (N : NormalizedData P M) (F : NormalizedData Q L)

    {l : Type} [LieRing l] [LieAlgebra ℂ l]
local notation "DN" => N.parabolicData
local notation "DF" => F.parabolicData

structure BlockProjection where
  lin : (DF).parabolic →ₗ⁅ℂ⁆ (DN).parabolic
  res : (DF).parabolic →ₗ⁅ℂ⁆ l
  prod : Function.Bijective (lin.prod res)
  factors : x →ₗ⁅ℂ⁆ m × l
  faithful : Function.Injective factors
  projects : ∀ z, factors ((DF).projection z) = ((DN).projection (lin z),res z)

namespace BlockProjection
variable {N F} (B₀ : BlockProjection N F (l := l))


theorem mem (z : (DF).parabolic) :
    (DF).projection z = 0 ↔ (DN).projection (B₀.lin z) = 0 ∧ B₀.res z = 0 := by
  rw [← B₀.faithful.eq_iff,B₀.projects,map_zero]
  exact Prod.ext_iff

def kerMap : (DF).projection.toLinearMap.ker →ₗ[ℂ] (DN).projection.toLinearMap.ker :=
  (B₀.lin.toLinearMap.comp (DF).projection.toLinearMap.ker.subtype).codRestrict _
    (fun z ↦ ((B₀.mem z.val).mp z.property).1)

theorem ker_bijective : Function.Bijective B₀.kerMap := by
  constructor
  · intro v w h
    apply Subtype.ext
    apply B₀.prod.1
    exact Prod.ext (congrArg Subtype.val h)
      (((B₀.mem v.val).mp v.property).2.trans ((B₀.mem w.val).mp w.property).2.symm)
  intro u
  obtain ⟨z,hz⟩ := B₀.prod.2 (u.val,0)
  have hl : B₀.lin z = u.val := congrArg Prod.fst hz
  have hr : B₀.res z = 0 := congrArg Prod.snd hz
  exact ⟨⟨z,(B₀.mem z).mpr ⟨by rw [hl];exact u.property,hr⟩⟩,Subtype.ext hl⟩

theorem density [FiniteDimensional ℂ g] [FiniteDimensional ℂ y] (z : (DF).parabolic) :
    F.halfDensity.differential z = N.halfDensity.differential (B₀.lin z) := by
  let E := LinearEquiv.ofBijective B₀.kerMap B₀.ker_bijective
  have h : E.conj (F.kernelAdjoint z) = N.kernelAdjoint (B₀.lin z) := by
    apply LinearMap.ext
    intro v
    obtain ⟨w,rfl⟩ := E.surjective v
    rw [LinearEquiv.conj_apply_apply,E.symm_apply_apply]
    exact Subtype.ext (LieHom.map_lie B₀.lin z w.val)
  rw [F.halfDensity_eq_kernelTrace,N.halfDensity_eq_kernelTrace,← h,LinearMap.trace_conj']

#print axioms density
end BlockProjection
end ParityTensor
end ClassicalFPP.SectionSeven
