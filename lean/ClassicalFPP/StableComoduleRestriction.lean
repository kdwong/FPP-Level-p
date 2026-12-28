import ClassicalFPP.PairSubquotients

noncomputable section

namespace ClassicalFPP.Representations.StableSubmodule

variable {A g U : Type*} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation] {X : Representations P} (S : X.StableSubmodule)
  [AddCommGroup U] [Module ℂ U] [TauCeti.Comodule ℂ A U]

/-- A compact intertwiner whose image is contained in a stable subspace
is a compact intertwiner to the corresponding subobject. -/
def codRestrictHom (f : letI := X.coaction; TauCeti.Comodule.Hom ℂ A U X.V)
    (hf : letI := X.coaction; ∀ v, f v ∈ S.carrier) :
    letI := S.asGK.coaction
    TauCeti.Comodule.Hom ℂ A U S.asGK.V := by
  letI := X.coaction
  let a := f.codRestrict S.carrier hf
  letI := S.asGK.coaction
  refine ⟨a.toLinearMap, ?_⟩
  change _ = S.asGK.coact.comp a.toLinearMap
  unfold Representations.coact
  rw [S.coaction_asGK]
  exact a.map_coact

end ClassicalFPP.Representations.StableSubmodule
