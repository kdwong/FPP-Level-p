import SharedGK.Modules.Basic
import AlgebraicFPP.PlanePositiveStages
import AlgebraicFPP.PlaneConstituent

/-! Identification of the constituent of the moving family at the
initial parameter. The initial ordered and moving-first modules
can be different at a reducibility point. -/
noncomputable section
open CategoryTheory Representation Langlands.HarishChandra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule LieAlgebra Module
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 825000
set_option maxRecDepth 2600
set_option Elab.async false

namespace ClassicalFPP.SectionSeven
open SectionSix SectionFour SectionFive Representations OrdinaryInduction

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [ρ : P.pairCoordinates.Presentation]
  {E : Type} [AddCommGroup E] [Module ℂ E]
  {μ τ : CompactType A} {D : CompactWeightData P}


open SignedOrder
namespace TemperedStage.OtherOrder
variable {r : ℕ} {M : Ray → Grade r → Representations.{0} P.pairCoordinates}
    {a d u : Grade r} {t : Ray}
    {ev : ∀ s, (M s a).V →ₗ[ℂ] E}
    {N : TemperedStage (P := P) (fun s ↦ M s a) ev}
    (L : N.OtherOrder (M t d))
    {J : Representations.{0} P.pairCoordinates}
    {U : Representations.{0} N.M}
    (i : U ⟶ N.Z) (p : N.Z ⟶ U)



omit [IsKilling ℂ (ℂ ⊗[ℝ] g)] in
theorem transfer_constituent
    (K : ABPTV.CompactRealization A)
    (hn : N.N.MeetsCompact)
    (hl : D.IsLowest ((N.inductionAt origin).obj U).coaction μ)
    (hJ : J.IsIrreducible) (hs : IsSubquotient J (M t d)) (ho : μ.Occurs J.coaction)
    (hm : finrank ℂ ((typeAt K.complexPoints μ).IntertwiningMap
      (compactAt K.complexPoints (M t a))) = 1)
    (f : M t d ⟶ M t u) (R : M t d ⟶ M t a) (g : M t a ⟶ M t u)
    (he : f = R ≫ g) (hp : L.PositiveRestriction i D f) :
    IsSubquotient J (M t a) := by
  obtain ⟨V,W,e,b,m,hb,hmi,hf⟩ := hp
  have h : PositiveImage.Retains D (L.incl i ≫ f) := by
    rw [hf]
    exact PositiveImage.transport e b m hmi hb
  have hδ := h.2 μ (L.lowest hn hl)
  have hd := intertwinerImage_subquotient_of_factorization (L.incl i ≫ f) (L.incl i) f rfl
  have ha := intertwinerImage_subquotient_of_factorization (L.incl i ≫ f) (L.incl i ≫ R) g
    (by rw [Category.assoc, ← he])
  let _ := μ.action
  let _ := (M t d).coaction
  obtain ⟨E⟩ := L.compact_equiv hn t K.complexPoints
  have hr := (restrictionHomEquiv K.complexPoints K.separating μ.action
    (M t d).coaction).trans (multiplicityPostEquiv (typeAt K.complexPoints μ) E)
  obtain ⟨k⟩ := nonempty_iso_of_irreducible_subquotients_of_compact_multiplicity_one
    ρ.separates K.linearlyReductive h.1 hJ hd hs μ.action μ.simple.2 hδ ho (hr.finrank_eq.trans hm)
  obtain ⟨T,j,q,hj,hq⟩ := ha
  refine ⟨T,j,q ≫ k.hom,hj,fun v ↦ ?_⟩
  obtain ⟨w,hw⟩ := hq (linearMap k.inv v)
  exact ⟨w,(congrArg (linearMap k.hom) hw).trans
    (LinearMap.congr_fun (congrArg linearMap k.inv_hom_id) v)⟩

end TemperedStage.OtherOrder
#print axioms TemperedStage.OtherOrder.transfer_constituent
end ClassicalFPP.SectionSeven
