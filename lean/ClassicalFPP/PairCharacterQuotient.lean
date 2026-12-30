import SharedGK.CharacterTwists.CharacterData
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Descent of a pair character along a quotient of Lie algebras. -/
noncomputable section
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

namespace PairCharacter
variable {B g l : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates B g} {L : GKCoordinates B l}

/-- Subtract a character trivial on the compact group and descend the
difference through a surjective equivariant homomorphism. -/
theorem exists_quotient (π : g →ₗ⁅ℂ⁆ l) (hs : Function.Surjective π)
    (hi : π.comp P.inclusion = L.inclusion)
    (ha : (π.toLinearMap.rTensor B).comp P.adjoint.coact =
      L.adjoint.coact.comp π.toLinearMap)
    (α β : PairCharacter P) (ht : (β.value : B) = 1)
    (hk : ∀ X, π X = 0 → α.differential X = β.differential X) :
    ∃ γ : PairCharacter L, γ.value = α.value ∧
      ∀ X, γ.differential (π X) + β.differential X = α.differential X := by
  let f := α.differential.toLinearMap - β.differential.toLinearMap
  have hf : f ∈ (LinearMap.ker π.toLinearMap).dualAnnihilator :=
    (Submodule.mem_dualAnnihilator _).mpr fun X hX ↦ sub_eq_zero.mpr (hk X hX)
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hf
  obtain ⟨d,hd⟩ := hf
  have hd' (X : g) : d (π X) = α.differential X - β.differential X :=
    LinearMap.congr_fun hd X
  let D : l →ₗ⁅ℂ⁆ ℂ :=
    { toLinearMap := d
      map_lie' := by
        intro y z
        obtain ⟨x,rfl⟩ := hs y
        obtain ⟨w,rfl⟩ := hs z
        change d ⁅π x,π w⁆ = ⁅d (π x),d (π w)⁆
        rw [← LieHom.map_lie,hd',LieHom.map_lie,LieHom.map_lie]
        simp only [Ring.lie_def,mul_comm,sub_self] }
  have had (Y : l) : d.rTensor B (L.adjoint.coact Y) = d Y ⊗ₜ[ℂ] (1:B) := by
    obtain ⟨X,rfl⟩ := hs Y
    have he : (π.toLinearMap.rTensor B) (P.adjoint.coact X) =
        L.adjoint.coact (π X) := LinearMap.congr_fun ha X
    have hc : d.comp π.toLinearMap = f := hd
    rw [← he,← LinearMap.rTensor_comp_apply,hc,hd']
    change (LinearMap.rTensorHom B
      (α.differential.toLinearMap - β.differential.toLinearMap)) (P.adjoint.coact X) = _
    rw [map_sub,LinearMap.sub_apply]
    exact (congrArg₂ (· - ·) (α.adjoint X) (β.adjoint X)).trans
      (TensorProduct.sub_tmul _ _ _).symm
  have htan (Z : AlgebraicGroupLieAlgebra ℂ B) :
      d (L.inclusion Z) = tangentFunctional B Z (α.value : B) := by
    have he : π (P.inclusion Z) = L.inclusion Z := DFunLike.congr_fun hi Z
    rw [← he,hd',α.tangent,β.tangent,ht]
    have hz : tangentFunctional B Z 1 = 0 := by
      change Coalgebra.counit (R := ℂ) (Z.val 1) = 0
      rw [Z.val.map_one_eq_zero,map_zero]
    rw [hz,sub_zero]
  exact ⟨⟨α.value,D,had,htan⟩,rfl,fun X ↦ eq_sub_iff_add_eq.mp (hd' X)⟩

end PairCharacter
end ClassicalFPP
