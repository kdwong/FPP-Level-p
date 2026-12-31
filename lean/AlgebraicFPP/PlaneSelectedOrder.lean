import SharedGK.Modules.Basic
import AlgebraicFPP.PlanePositiveImage
import AlgebraicFPP.PlaneLongFactor
import AlgebraicFPP.SpinCompactStationary
import AlgebraicFPP.SpinCompactFinite

/-! Induction in stages and the positive long image at a sorted
parameter. In particular, the intermediate representation can be
singular. Only its lowest multiplicity is used. -/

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

/-- The two restrictions of an ordinary integral to a summand, by
inclusion and projection. This assertion only concerns one comparison
between parabolics whose zero part is unchanged. -/
def Restricts (R : M t d ⟶ M t a) : Prop :=
  ∃ v : L.induction.obj U ⟶ (N.inductionAt t).obj U,
    L.incl i ≫ R = v ≫ N.inclusion i t ∧ R ≫ N.projection p t = L.proj p ≫ v

/-- Induction in stages for a positive long operator. The target of
the standard operator can be a summand in the opposite induction. -/
def PositiveRestriction (D : CompactWeightData P) (f : M t d ⟶ M t u) : Prop :=
  ∃ (V W : Representations.{0} P.pairCoordinates) (e : L.induction.obj U ≅ V)
      (b : V ⟶ W) (m : W ⟶ M t u), PositiveImage.Retains D b ∧
    Function.Injective (linearMap m) ∧ L.incl i ≫ f = e.hom ≫ b ≫ m

variable (K : ABPTV.CompactRealization A)
local notation "κ" => K.complexPoints
variable (C : CompactCoordinates K.complexPoints (typeAt K.complexPoints τ) M)

include L in
omit [IsKilling ℂ (ℂ ⊗[ℝ] g)] in
theorem dimensions (hn : N.N.MeetsCompact) : finrank ℂ (C.W d) = finrank ℂ (C.W a) := by
  obtain ⟨f⟩ := L.compact_equiv hn t (κ)
  exact (((C.identify t d).symm.trans (multiplicityPostEquiv (typeAt (κ) τ) f)).trans
    (C.identify t a)).finrank_eq

/-- A single compact projection at the fixed order suffices. This
identifies the image without inverting the sorting operator on any
other compact type. -/
theorem selected (hn : N.N.MeetsCompact) (hip : i ≫ p = 𝟙 U)
    (hl : D.IsLowest ((N.inductionAt origin).obj U).coaction μ)
    (hJ : J.IsIrreducible) (hs : IsSubquotient J (M t a)) (ho : μ.Occurs J.coaction)
    (hm : letI := μ.action; letI := (M t a).coaction
          finrank ℂ (TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A) (Fin μ.dim → ℂ) (M t a).V) = 1)
    (R : M t d ⟶ M t a) (g : M t a ⟶ M t u) (f : M t d ⟶ M t u)
    (hf : f = R ≫ g) (hr : L.Restricts i p R) (hpos : L.PositiveRestriction i D f) :
    finrank ℂ (C.W d) = finrank ℂ (C.W a) ∧
    ∃ q : C.W d →ₗ[ℂ] C.W d,
      (C.transition R).comp q =
        (C.transition (N.induce (p ≫ i) t)).comp (C.transition R) ∧
      Nonempty (OrderedImage (typeAt (κ) τ) (compactAt (κ) J) ((C.transition f).comp q)) := by
  obtain ⟨v,h₁,h₂⟩ := hr
  obtain ⟨V,W,e,b,m,hb,hmi,he⟩ := hpos
  have hP : PositiveImage.Retains D (L.incl i ≫ f) := by
    rw [he]
    exact PositiveImage.transport e b m hmi hb
  refine ⟨L.dimensions K C hn, C.transition (L.proj p ≫ L.incl i), ?_, ?_⟩
  · rw [← C.transition_comp, ← C.transition_comp, L.commutes R i p v h₁ h₂]
  exact orderedImage_through K hJ hs ho hm (L.incl i) (L.proj p) (L.retract i p hip)
    f R g hf hP.1 (hP.2 μ (L.lowest hn hl)) C

end TemperedStage.OtherOrder
#print axioms TemperedStage.OtherOrder.selected
end ClassicalFPP.SectionSeven
