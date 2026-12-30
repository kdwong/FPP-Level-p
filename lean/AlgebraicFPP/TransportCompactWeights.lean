import SharedGK.Modules.Basic
import AlgebraicFPP.CartanRootTransport
import ClassicalFPP.CartanNoncompactCoaction
import ClassicalFPP.RationalFirstLevel

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 360000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing

open LieModule RationalComodule
open scoped Classical

namespace CompactWeightData
variable {A B g h : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  {P : CartanPair A g} {Q : CartanPair B h} (D : CompactWeightData Q)
  {H : LieSubalgebra ℂ P.k} [H.IsCartanSubalgebra] (t : CartanTransport D.h H)

/-- Restriction of a functional on the new Cartan along the original
Cartan isomorphism. -/
abbrev restrictWeight : Module.Dual ℂ H ≃ₗ[ℂ] Module.Dual ℂ D.h :=
  t.e.toLinearEquiv.dualMap

theorem restrictWeight_root (α : D.h.root) :
    restrictWeight D t (t.roots α).val.toLinear = α.val.toLinear := by
  apply LinearMap.ext
  intro T
  exact congrArg α.val (t.e.symm_apply_apply T)

def imageCoroot (β : H.root) : H := t.e (D.coroot (t.roots.symm β))

theorem imageCoroot_root (α : D.h.root) :
    imageCoroot D t (t.roots α) = t.e (D.coroot α) := by
  rw [imageCoroot,Equiv.symm_apply_apply]

theorem imageCoroot_normalized (β : H.root) : β.val (imageCoroot D t β) = 2 := by
  obtain ⟨α,rfl⟩ := t.roots.surjective β
  rw [imageCoroot_root]
  exact (congrArg α.val (t.e.symm_apply_apply _)).trans (D.coroot_normalized α)

theorem imageCoroot_bracket (β : H.root) :
    ∃ (x : rootSpace H (β.val : H → ℂ)) (y : rootSpace H (fun T ↦ -β.val T)),
      ⁅(x : P.k),(y : P.k)⁆ = (imageCoroot D t β : P.k) := by
  obtain ⟨α,rfl⟩ := t.roots.surjective β
  obtain ⟨x,y,he⟩ := D.coroot_bracket α
  refine ⟨⟨t.F x.val,t.rootSpace_map (a := (α.val : D.h → ℂ)) x.property⟩,
    ⟨t.F y.val,t.rootSpace_map (a := fun T : D.h ↦ -α.val T) y.property⟩,?_⟩
  change ⁅t.F x.val,t.F y.val⁆ = _
  rw [← t.F.map_lie,he,imageCoroot_root,t.eq]

theorem imageCoroot_invariant (β : H.root) (μ ν : Module.Dual ℂ H) :
    D.weightForm (restrictWeight D t (μ - μ (imageCoroot D t β) • β.val.toLinear))
      (restrictWeight D t (ν - ν (imageCoroot D t β) • β.val.toLinear)) =
      D.weightForm (restrictWeight D t μ) (restrictWeight D t ν) := by
  obtain ⟨α,rfl⟩ := t.roots.surjective β
  simp only [map_sub (D.restrictWeight t),map_smul (D.restrictWeight t),
    restrictWeight_root,imageCoroot_root]
  exact D.reflection_invariant α (restrictWeight D t μ) (restrictWeight D t ν)

variable [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  (hs : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))

/-- Transport of the compact weight data, retaining the precise norm
and using the adjoint representation on the noncompact summand. -/
def transported : CompactWeightData P where
  h := H
  positiveElement := t.e D.positiveElement
  regular β := by
    obtain ⟨α,rfl⟩ := t.roots.surjective β
    change (α.val (t.e.symm (t.e D.positiveElement))).re ≠ 0
    rw [LieEquiv.symm_apply_apply]
    exact D.regular α
  coroot := D.imageCoroot t
  coroot_normalized := D.imageCoroot_normalized t
  coroot_bracket := D.imageCoroot_bracket t
  weightForm :=
    let r := (D.restrictWeight t).toLinearMap.restrictScalars ℝ
    D.weightForm.compl₁₂ r r
  symmetric := ⟨fun μ ν ↦ D.symmetric.eq _ _⟩
  positive := fun μ hμ ↦ D.positive _ ((map_ne_zero_iff _ (D.restrictWeight t).injective).mpr hμ)
  reflection_invariant := D.imageCoroot_invariant t
  noncompact := P.noncompactAdjointSubcomodule hs
  noncompact_carrier := rfl

end CompactWeightData
end ClassicalFPP
