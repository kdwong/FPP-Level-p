import ClassicalFPP.LieRestrictionCoinduction

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP.Representations

universe u

variable {B g h k : Type u} [CommRing B] [Bialgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  [LieRing k] [LieAlgebra ℂ k]
  {P : GKCoordinates B g} [P.Presentation] {Q : GKCoordinates B h} [Q.Presentation] {R : GKCoordinates B k} [R.Presentation]

private theorem intertwinesRestriction_comp_sameCompact
    {j : h →ₗ⁅ℂ⁆ g} {l : k →ₗ⁅ℂ⁆ h}
    {X : Representations.{u} P} {Y : Representations.{u} Q} {Z : Representations.{u} R}
    {f : X.V →ₗ[ℂ] Y.V} {a : Y.V →ₗ[ℂ] Z.V}
    (hf : IntertwinesRestriction j LinearMap.id X Y f)
    (ha : IntertwinesRestriction l LinearMap.id Y Z a) :
    IntertwinesRestriction (j.comp l) LinearMap.id X Z (a.comp f) := by
  refine ⟨fun x v ↦ (congrArg a (hf.1 (l x) v)).trans (ha.1 x (f v)), ?_⟩
  rw [← LinearMap.comp_assoc, ha.2, LinearMap.comp_assoc, hf.2,
    ← LinearMap.comp_assoc, ← TensorProduct.map_comp, LinearMap.id_comp]

/-- Algebraic coinduction at a fixed compact group is transitive. The
counit of the composite is the composite of the two specified counits. -/
theorem IsCoinduced.stages
    (j : h →ₗ⁅ℂ⁆ g) (hj : j.comp Q.inclusion = P.inclusion)
    (ha : (j.toLinearMap.rTensor B).comp Q.adjoint.coact =
      P.adjoint.coact.comp j.toLinearMap) (l : k →ₗ⁅ℂ⁆ h)
    {M : Representations.{u} P} {N : Representations.{u} Q} {Z : Representations.{u} R}
    (hM : IsCoinduced j N M) (hN : IsCoinduced l Z N) :
    IsCoinduced (j.comp l) Z M := by
  obtain ⟨e, he, hU⟩ := hM
  obtain ⟨a, ha', hV⟩ := hN
  refine ⟨a.comp e, intertwinesRestriction_comp_sameCompact he ha', ?_⟩
  intro Y f hf
  let Yr := (restrictLieFunctor j hj ha).obj Y
  have hf' : IntertwinesRestriction l LinearMap.id Yr Z f :=
    ⟨hf.1, by
      unfold Yr
      rw [restrictLieFunctor_coact]
      exact hf.2⟩
  obtain ⟨b, hb, ub⟩ := hV Yr f hf'
  have hb' : IntertwinesRestriction j LinearMap.id Y N b :=
    (restrictLieFunctor_intertwines j hj ha Y N b).mp hb.1
  obtain ⟨F, hF, uF⟩ := hU Y b hb'
  refine ⟨F, ⟨hF.1, ?_⟩, ?_⟩
  · apply LinearMap.ext
    intro v
    exact (congrArg a (LinearMap.congr_fun hF.2 v)).trans (LinearMap.congr_fun hb.2 v)
  · intro G hG
    have hGe : Yr.Intertwines N (e.comp G) := by
      have hh := intertwinesRestriction_comp_sameCompact hG.1 he
      exact (restrictLieFunctor_intertwines j hj ha Y N (e.comp G)).mpr hh
    have hGeb : e.comp G = b := ub _ ⟨hGe, hG.2⟩
    exact uF G ⟨hG.1, hGeb⟩

end ClassicalFPP.Representations
