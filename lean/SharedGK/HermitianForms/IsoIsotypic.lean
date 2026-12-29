import SharedGK.Modules.Basic
import SharedGK.HermitianForms.Inertia
import ClassicalFPP.FirstLevel

/-! Isotypic subspaces and the two indices of a form under an isomorphism. -/

noncomputable section
open CategoryTheory Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
namespace ClassicalFPP.ABPTV

variable {K g T : Type} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} {X Y : GK.{0} P} [AddCommGroup T] [Module ℂ T]
  (τ : Representation ℂ K T)

/-- Restriction of a simultaneous intertwiner to the full isotypic subspace. -/
def isotypicMap (f : X ⟶ Y) :
    isotypic τ X.compactAction →ₗ[ℂ] isotypic τ Y.compactAction := by
  refine (GK.linear f).restrict ?_
  rintro _ ⟨z, rfl⟩
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, Submodule.zero_mem]
  | add z w hz hw => simpa only [map_add] using (isotypic τ Y.compactAction).add_mem hz hw
  | tmul a t =>
    let u : X.compactAction.IntertwiningMap Y.compactAction :=
      ⟨GK.linear f, fun k ↦ LinearMap.ext (GK.group f k)⟩
    exact ⟨(u.comp a) ⊗ₜ[ℂ] t, rfl⟩

/-- The induced equivalence on isotypic subspaces. -/
def isotypicEquiv (e : X ≅ Y) :
    isotypic τ X.compactAction ≃ₗ[ℂ] isotypic τ Y.compactAction :=
  LinearEquiv.ofLinearMap (isotypicMap τ e.hom) (isotypicMap τ e.inv)
    (LinearMap.ext fun v ↦ Subtype.ext
      (congrArg (fun f : Y ⟶ Y ↦ GK.linear f (v : Y.V)) e.inv_hom_id))
    (LinearMap.ext fun v ↦ Subtype.ext
      (congrArg (fun f : X ⟶ X ↦ GK.linear f (v : X.V)) e.hom_inv_id))

/-- An isomorphism carries each full isotypic subspace onto the corresponding
subspace of the target representation. -/
theorem map_isotypic_eq (e : X ≅ Y) :
    (isotypic τ X.compactAction).map (GK.linear e.hom) = isotypic τ Y.compactAction := by
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (isotypicMap τ e.hom ⟨x, hx⟩).property
  · intro hv
    obtain ⟨u, hu⟩ := (isotypicEquiv τ e).surjective ⟨v, hv⟩
    exact ⟨u, u.property, congrArg Subtype.val hu⟩

/-- Pulling the form back to an isomorphic module preserves both indices,
including when the restriction to the given type is degenerate. -/
theorem isotypic_inertia (e : X ≅ Y) (b : Y.V →ₗ⋆[ℂ] Y.V →ₗ[ℂ] ℂ) :
    inertia ((b.comp (GK.linear e.hom)).compl₂ (GK.linear e.hom))
      (isotypic τ X.compactAction) = inertia b (isotypic τ Y.compactAction) := by
  let i := isotypicEquiv τ e
  have h (s : ℝ) :
      definiteDimensions ((b.comp (GK.linear e.hom)).compl₂ (GK.linear e.hom))
        (isotypic τ X.compactAction) s = definiteDimensions b (isotypic τ Y.compactAction) s := by
    ext n
    constructor
    · rintro ⟨u, hu, hp⟩
      exact ⟨i.toLinearMap.comp u, i.injective.comp hu, hp⟩
    · rintro ⟨u, hu, hp⟩
      refine ⟨i.symm.toLinearMap.comp u, i.symm.injective.comp hu, fun v hv ↦ ?_⟩
      change 0 < s * (b (i (i.symm (u v)) : Y.V) (i (i.symm (u v)) : Y.V)).re
      rw [LinearEquiv.apply_symm_apply]
      exact hp v hv
  exact Prod.ext (congrArg sSup (h 1)) (congrArg sSup (h (-1)))

end ClassicalFPP.ABPTV
