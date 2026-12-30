import ClassicalFPP.ZuckermanComplex
import ClassicalFPP.PairCategory

/-! Independence of the Zuckerman adjunction from the choice of the representing object. -/

noncomputable section
open CategoryTheory
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.Representations

open private restriction_comp from ClassicalFPP.ZuckermanComplex

variable {A B g : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [P.Presentation]
  {Q : GKCoordinates B g} [Q.Presentation]
  {r : A →ₗ[ℂ] B} {M : Representations.{0} Q} {X Y : Representations.{0} P}
  {d : X.V →ₗ[ℂ] M.V}

theorem IsZuckerman.of_source_iso (h : IsZuckerman r M X d) (e : Y ≅ X) :
    IsZuckerman r M Y (d.comp (linearMap e.hom)) := by
  refine ⟨restriction_comp h.1 (morphism_intertwines e.hom),?_⟩
  intro T f hf
  obtain ⟨l,⟨hl,he⟩,hu⟩ := h.2 T f hf
  have h₁ : (linearMap e.hom).comp (linearMap e.inv) = LinearMap.id := by
    rw [← linearMap_comp,e.inv_hom_id,linearMap_id]
  have h₂ : (linearMap e.inv).comp (linearMap e.hom) = LinearMap.id := by
    rw [← linearMap_comp,e.hom_inv_id,linearMap_id]
  refine ⟨(linearMap e.inv).comp l,⟨intertwines_comp (morphism_intertwines e.inv) hl,?_⟩,?_⟩
  · rw [LinearMap.comp_assoc,← LinearMap.comp_assoc l (linearMap e.inv) (linearMap e.hom),h₁,LinearMap.id_comp,he]
  intro k hk
  have hx := hu ((linearMap e.hom).comp k)
    ⟨intertwines_comp (morphism_intertwines e.hom) hk.1,by rw [← LinearMap.comp_assoc,hk.2]⟩
  rw [← hx,← LinearMap.comp_assoc,h₂,LinearMap.id_comp]

end ClassicalFPP.Representations
