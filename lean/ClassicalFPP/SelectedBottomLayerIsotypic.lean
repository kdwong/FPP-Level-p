import ClassicalFPP.RightBottomLayerMultiplicity
import ClassicalFPP.CompactTypePairLift
import ClassicalFPP.RationalSemisimple

noncomputable section

set_option quotPrecheck false

open CategoryTheory ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct MonoidAlgebra

namespace ClassicalFPP

universe u

namespace CompactType

variable {A₀ U V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  (δ : CompactType A₀) (c : RationalRepresentation A₀ U) (d : RationalRepresentation A₀ V)

local notation "A" => ℂ ⊗[ℝ] A₀

/-- Compact intertwiners preserve a full isotypic subspace. -/
theorem rational_isotypic_le_comap
    (f : letI := c; letI := d; TauCeti.Comodule.Hom ℂ A U V) :
    δ.isotypic c ≤ (δ.isotypic d).comap f.toLinearMap := by
  letI := δ.action
  letI := c
  letI := d
  refine iSup_le fun g ↦ ?_
  rintro _ ⟨v, rfl⟩
  exact (le_iSup (fun j : TauCeti.Comodule.Hom ℂ A (Fin δ.dim → ℂ) V ↦
    j.toLinearMap.range) (f.comp g)) ⟨v, rfl⟩

/-- An injective compact intertwiner reflects membership in a full
isotypic subspace. The retraction uses rational complete reducibility
on the actual compact group. -/
theorem rational_isotypic_eq_comap_of_injective
    (hA : AlgebraicPointsSeparate A) (hred : IsLinearlyReductive.{u} A)
    (f : letI := c; letI := d; TauCeti.Comodule.Hom ℂ A U V)
    (hf : Function.Injective f) :
    δ.isotypic c = (δ.isotypic d).comap f.toLinearMap := by
  letI := c
  letI := d
  let Points := WithConv (A →ₐ[ℂ] ℂ)
  let ρ := pointRepresentation c
  let σ := pointRepresentation d
  let f₀ := Representation.IntertwiningMap.equivLinearMapAsModule ρ σ (pointHomEquiv hA c d f)
  letI : IsSemisimpleModule ℂ[Points] σ.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule σ).mp
      (pointRepresentation_semisimple hA hred d)
  obtain ⟨r, hr⟩ := IsSemisimpleModule.extension_property f₀
    (show Function.Injective f₀ from hf) (LinearMap.id (R := ℂ[Points]) (M := ρ.asModule))
  let r₀ := (pointHomEquiv hA d c).symm
    ((Representation.IntertwiningMap.equivLinearMapAsModule σ ρ).symm r)
  have hr₀ (x : U) : r₀ (f x) = x := LinearMap.congr_fun hr x
  refine le_antisymm (δ.rational_isotypic_le_comap c d f) ?_
  intro x hx
  exact hr₀ x ▸ (δ.rational_isotypic_le_comap d c r₀) hx

end CompactType

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  (C : BottomLayerCartan D Q)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "I" => Q.rightCohomologicalInduction Q.degree L
local notation "β" => Q.rightCohomologicalInductionBottomLayerMap C.ambientPoints L C.leviPoints
local notation "hK" => P.compactLiePair_full C.ambientPoints

end ClassicalFPP
