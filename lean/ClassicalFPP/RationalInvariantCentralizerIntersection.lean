import ClassicalFPP.RationalJointCentralizer

/-! Intersection of an invariant subspace with the centralizer of a
rationally fixed element. -/

noncomputable section
open LieAlgebra TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.RationalComodule

variable {B g : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g]

/-- The intersection of an invariant subspace and the centralizer of
an invariant element is an invariant subspace. -/
def invariantCentralizerIntersection
    (c : TauCeti.Comodule ℂ B g)
    (hbr : EnvelopingCoaction.PreservesBracket c)
    (S : letI := c; TauCeti.Subcomodule ℂ B g)
    (Y : g) (hY : c.coact Y = Y ⊗ₜ[ℂ] (1 : B)) :
    letI := c
    TauCeti.Subcomodule ℂ B g := by
  letI := c
  let f := fixedAdjointHom c hbr Y hY
  let q := quotient S
  letI := q
  let F := productLift c q f (quotientMap S)
  letI := product c q
  exact kernel F

/-- Membership is precisely membership in the original invariant
subspace together with commutation with the fixed element. -/
theorem mem_invariantCentralizerIntersection
    (c : TauCeti.Comodule ℂ B g)
    (hbr : EnvelopingCoaction.PreservesBracket c)
    (S : letI := c; TauCeti.Subcomodule ℂ B g)
    (Y : g) (hY : c.coact Y = Y ⊗ₜ[ℂ] (1 : B)) (X : g) :
    letI := c
    X ∈ invariantCentralizerIntersection c hbr S Y hY ↔
      X ∈ S.carrier ∧ ⁅Y, X⁆ = 0 := by
  letI := c
  change (⁅Y, X⁆, S.carrier.mkQ X) = 0 ↔ _
  simp only [Prod.mk_eq_zero]
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  tauto

theorem invariantCentralizerIntersection_toSubmodule
    (c : TauCeti.Comodule ℂ B g)
    (hbr : EnvelopingCoaction.PreservesBracket c)
    (S : letI := c; TauCeti.Subcomodule ℂ B g)
    (Y : g) (hY : c.coact Y = Y ⊗ₜ[ℂ] (1 : B)) :
    letI := c
    (invariantCentralizerIntersection c hbr S Y hY).toSubmodule =
      S.toSubmodule ⊓ (LieAlgebra.ad ℂ g Y).ker := by
  letI := c
  ext X
  change X ∈ invariantCentralizerIntersection c hbr S Y hY ↔
    X ∈ S.carrier ∧ ⁅Y, X⁆ = 0
  exact mem_invariantCentralizerIntersection c hbr S Y hY X

end ClassicalFPP.RationalComodule
