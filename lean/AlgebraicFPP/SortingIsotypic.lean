import SharedGK.Modules.Basic
import SharedGK.MultiplicitySpaces.MultiplicitySpaces
import SharedGK.MultiplicitySpaces.MultiplicityNormalization
import ClassicalFPP.ExactCompactMultiplicities
import AlgebraicFPP.DeformationNormalizedForms
import ClassicalFPP.PairCategory

noncomputable section

set_option quotPrecheck false

open CategoryTheory Representation TauCeti.Comodule Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionThree

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.HarishChandra
set_option maxHeartbeats 760000
set_option maxRecDepth 2900

open ABPTV
open scoped Classical
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "zeroRay" => (⟨0,le_refl (0 : ℝ)⟩ : Ray)
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g₀] [LieAlgebra ℝ g₀]
    {P : GKCoordinates (ℂ ⊗[ℝ] A₀) (ℂ ⊗[ℝ] g₀)} [R : P.Presentation]
    {γ : PairConjugation P} (K : CompactRealization A₀)
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "g" => ℂ ⊗[ℝ] g₀
local notation:max "krep" c:max => ((pointRepresentation c).comp K.complexPoints)

/-- An isometry of the two simple constituents identifies their compact
multiplicity spaces, including the two indices of the multiplicity form
for any choices of positive reference forms on the type. -/
theorem sorting_signature_of_isometry
    (J J' : HC.{0} R.pair)
    (H : (inCoordinates (P := P) R J).InvariantHermitianForm γ)
    (H' : (inCoordinates (P := P) R J').InvariantHermitianForm γ)
    (e : J.obj.V ≃ₗ[ℂ] J'.obj.V)
    (he : ∀ x y, H.toForm x y = H'.toForm (e x) (e y))
    (hσ : ∀ X x, e (J.obj.lieAction X x) = J'.obj.lieAction X (e x))
    (hk : ∀ k x, e ((krep (inCoordinates R J).coaction) k x) =
      (krep (inCoordinates R J').coaction) k (e x))
    (τ : CompactType A₀) :
    Module.finrank ℂ (IntertwiningMap (R.action τ.action) J.obj.compactAction) =
      Module.finrank ℂ (IntertwiningMap (R.action τ.action) J'.obj.compactAction) ∧
    Module.finrank ℂ (τ.isotypic (inCoordinates R J).coaction) =
      Module.finrank ℂ (τ.isotypic (inCoordinates R J').coaction) ∧
    ∀ m m', IsMultiplicityForm (IntertwiningMap.toLinearMapl (R.action τ.action)
      J.obj.compactAction) H.toForm m →
      IsMultiplicityForm (IntertwiningMap.toLinearMapl (R.action τ.action)
        J'.obj.compactAction) H'.toForm m' → inertia m ⊤ = inertia m' ⊤ := by
  let Y := inCoordinates R J
  let Z := inCoordinates R J'
  have h : Y.Intertwines Z e.toLinearMap :=
    ⟨hσ,(colinear_of_separatingPoints _ K.separating (c := Y.coaction) (d := Z.coaction)
      e.toLinearMap hk).symm⟩
  let f : Y ≅ Z := Representations.isoOfLinearEquiv e h
  let σ := R.action τ.action
  refine ⟨(compactCopiesIso σ f).finrank_eq,?_,?_⟩
  · let η : τ.isotypic Y.coaction ≃ₗ[ℂ] τ.isotypic Z.coaction :=
      { toFun := fun x ↦ ⟨GK.linear f.hom x,
          τ.map_mem_isotypic _ (Representations.morphism_intertwines f.hom).2.symm x.property⟩
        invFun := fun y ↦ ⟨GK.linear f.inv y,
          τ.map_mem_isotypic _ (Representations.morphism_intertwines f.inv).2.symm y.property⟩
        map_add' := fun x y ↦ Subtype.ext (map_add (GK.linear f.hom) x.val y.val)
        map_smul' := fun c x ↦ Subtype.ext (map_smul (GK.linear f.hom) c x.val)
        left_inv := fun x ↦ Subtype.ext
          (congrArg (fun a : Y ⟶ Y ↦ GK.linear a x.val) f.hom_inv_id)
        right_inv := fun y ↦ Subtype.ext
          (congrArg (fun a : Z ⟶ Z ↦ GK.linear a y.val) f.inv_hom_id) }
    exact η.finrank_eq
  · intro m m' hm hm'
    letI : Nontrivial (Fin τ.dim → ℂ) := τ.simple.1
    have ht : (H'.toForm.comp (GK.linear f.hom)).compl₂ (GK.linear f.hom) = H.toForm :=
      LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ (he x y).symm
    obtain ⟨hc,hq⟩ := compactCopiesIso_inertia σ f H'.toForm m' hm'
    rw [ht] at hc
    exact (hm.inertia_eq hc ⊤).trans hq

end ClassicalFPP.SectionThree
