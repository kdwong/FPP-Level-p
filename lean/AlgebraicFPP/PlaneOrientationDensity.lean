import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneOrientationAlgebra
import ClassicalFPP.FiniteSubspaceDensity

/-! Density on the two determinant sectors simultaneously. This permits
a remaining tempered representation of arbitrary dimension. -/
noncomputable section
open Module Representation Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false

namespace ClassicalFPP.SectionSeven
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K g V : Type} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ K V}
  {χ : K →* ℤˣ} {r : K} {π : g →ₗ⁅ℂ⁆ End ℂ V}

theorem JointlyIrreducible.dense (h : JointlyIrreducible ρ π)
    (hs : ScalarEndomorphisms ρ π) (a : End ℂ V) (s : Finset V) :
    ∃ b ∈ jointActionAlgebra ρ π, ∀ v ∈ s, a v = b v := by
  let J := jointActionAlgebra ρ π
  let _ : Nontrivial V := h.1
  let _ : IsSimpleModule J V := by
    apply (isSimpleModule_jointActionModule_iff ρ π).mpr
    intro S hK hL
    let U : Subrepresentation ρ := ⟨S,hK⟩
    exact (h.2 U hL).imp (congrArg Subrepresentation.toSubmodule)
      (congrArg Subrepresentation.toSubmodule)
  have scalar (f : End J V) : ∃ z : ℂ, ∀ v, f v = z • v :=
    hs (f.restrictScalars ℂ) (fun k v ↦ f.map_smul (jointActionCompactHom ρ π k) v)
      (fun X v ↦ f.map_smul (jointActionLieHom ρ π X) v)
  let F : End (End J V) V :=
    { toFun := a
      map_add' := a.map_add
      map_smul' := by
        intro f v
        obtain ⟨z,hz⟩ := scalar f
        change a (f v) = f (a v)
        rw [hz,hz,map_smul] }
  obtain ⟨b,hb⟩ := jacobson_density F s
  exact ⟨b.val,b.property,fun v hv ↦ hb v hv⟩

/-- On any prescribed finite set the joint action of the group of
positive product determinant realizes every operator preserving the
two orientation spaces. This includes projection to either orientation. -/
theorem Orientation.even_dense (T : Orientation χ ρ) (R : Reflection χ r)
    (h : JointlyIrreducible ρ π) (hs : ScalarEndomorphisms ρ π)
    (cov : ∀ X, ∃ Y, ∀ v, π X (ρ r v) = ρ r (π Y v))
    (hT : ∀ X v, T.op (π X v) = π X (T.op v))
    (a : End ℂ V) (ha : ∀ v, T.op (a v) = a (T.op v)) (s : Finset V) :
    ∃ b ∈ jointActionAlgebra (ρ.comp χ.ker.subtype) π, ∀ v ∈ s, a v = b v := by
  obtain ⟨u,hu,he⟩ := h.dense hs a (s ∪ s.image T.op)
  obtain ⟨b,hb,c,hc,rfl⟩ := R.even_odd cov hu
  refine ⟨b,hb,?_⟩
  intro v hv
  have h₁ := he v (Finset.mem_union_left _ hv)
  have h₂ := he (T.op v) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv))
  have e := congrArg T.op h₁
  rw [ha,h₂,LinearMap.add_apply,End.mul_apply,LinearMap.add_apply,map_add,End.mul_apply,
    T.commutes_joint hT hb,T.commutes_joint hT hc,T.twist,R.sign,signValue_neg,neg_one_smul,
    map_neg] at e
  have e₀ := add_left_cancel e
  have ez : c (ρ r (T.op v)) = 0 := by
    apply (smul_eq_zero.mp (show (2 : ℂ) • c (ρ r (T.op v)) = 0 from ?_)).resolve_left
      (by norm_num)
    rw [two_smul,← neg_eq_iff_add_eq_zero]
    exact e₀.symm
  have h' := congrArg T.op ez
  have hsq : T.op (T.op v) = v := LinearMap.congr_fun T.square v
  rw [T.commutes_joint hT hc,T.twist,R.sign,signValue_neg,neg_one_smul,hsq,map_neg,
    map_zero,neg_eq_zero] at h'
  rwa [LinearMap.add_apply,End.mul_apply,h',add_zero] at h₁

#print axioms Orientation.even_dense
end ClassicalFPP.SectionSeven
