import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneDeformation
import ClassicalFPP.SectionSevenDeformation
import ClassicalFPP.SectionSevenPlaneCoordinates

/-! Multiplicity one in the block order, before sorting the exponents. -/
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


namespace SignedOrder
variable {r m : ℕ} {x : Fin r → ℝ} {h : ℝ} {l : Fin r → ℕ} {j : Fin r}
    {a b : Grade r} {M : Ray → Grade r → Representations.{0} P.pairCoordinates}
    {ev : ∀ s u, (M s u).V →ₗ[ℂ] E}
    {J : Ray → Representations.{0} P.pairCoordinates}
    (K : ABPTV.CompactRealization A)
    (R : CompactIdentifications (S := M) ev)

variable [MeasurableSpace K.K] [BorelSpace K.K]

include R in
theorem plane_multiplicity (pl : Planes m l x h) (hj : j ∈ moving l x h)
    (F : Family P K.complexPoints (fun t ↦ M t a) J μ)
    (T : PlaneTest l (moving l x h) j (restriction F.action)
      (typeAt K.complexPoints μ) (typeAt K.complexPoints τ)) (t : Ray) :
    letI := μ.action
    letI := (M t a).coaction
    finrank ℂ (TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A) (Fin μ.dim → ℂ) (M t a).V) = 1 := by
  obtain ⟨f,hf⟩ := F.occurrence
  have h₀ := (T.detect (fun i ↦ (pl.degrees i).1) hj f hf).1
  let := μ.action
  let := (M t a).coaction
  let k := restrictionHomEquiv K.complexPoints K.separating μ.action (M t a).coaction
  exact (k.trans (R.identify (κ := K.complexPoints)
    (δ := typeAt K.complexPoints μ) t a)).finrank_eq.trans h₀

#print axioms plane_multiplicity
end SignedOrder
end ClassicalFPP.SectionSeven
