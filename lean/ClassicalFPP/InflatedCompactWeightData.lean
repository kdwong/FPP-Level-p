import ClassicalFPP.InflatedCartanPair
import ClassicalFPP.ProductRationalHighestWeights

noncomputable section

open TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem corestrict_subcomodule_coaction {C D M : Type*}
    [CommRing C] [HopfAlgebra ℂ C] [CommRing D] [HopfAlgebra ℂ D]
    [AddCommGroup M] [Module ℂ M] (φ : C →ₗc[ℂ] D) (hφ : Function.Injective φ)
    (c : TauCeti.Comodule ℂ C M) (S : letI := c; TauCeti.Subcomodule ℂ C M) :
    letI := c; letI := corestrictRationalComodule φ c
    ((corestrictSubcomoduleOrderIso φ hφ c) S).instComodule =
      corestrictRationalComodule φ S.instComodule := by
  let _ := c
  let _ := corestrictRationalComodule φ c
  let T := (corestrictSubcomoduleOrderIso φ hφ c) S
  let _ := T.instComodule
  have hT := T.subtype.map_coact
  let _ := S.instComodule
  let _ := corestrictRationalComodule φ S.instComodule
  let F := corestrictHom φ S.subtype
  have hS := F.map_coact
  apply TauCeti.Comodule.ext
  apply LinearMap.ext
  intro v
  apply TensorProduct.map_injective_of_flat_flat S.subtype.toLinearMap LinearMap.id
    Subtype.val_injective Function.injective_id
  exact (LinearMap.congr_fun hT v).trans (LinearMap.congr_fun hS v).symm

universe u

variable {A B g : Type u} [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [LieAlgebra.IsSemisimple ℝ g]
  {P : CartanPair A g}
  (φ : (ℂ ⊗[ℝ] A) →ₐc[ℂ] (ℂ ⊗[ℝ] B)) (hφ : Function.Injective φ)
  (e : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] B) ≃ₗ⁅ℂ⁆
    AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))
  (he : ∀ T, (tangentFunctional (ℂ ⊗[ℝ] B) T).comp φ.toCoalgHom.toLinearMap =
    tangentFunctional (ℂ ⊗[ℝ] A) (e T))
  (D : CompactWeightData P)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The original compact Cartan, positive roots, coroots and weight form
are retained under inflation; the noncompact coaction is inflated. -/
def inflatedCompactWeightData : CompactWeightData (inflatedCartanPair P φ e he) where
  h := D.h
  isCartan := D.isCartan
  positiveElement := D.positiveElement
  regular := D.regular
  coroot := D.coroot
  coroot_normalized := D.coroot_normalized
  coroot_bracket := D.coroot_bracket
  weightForm := D.weightForm
  symmetric := D.symmetric
  positive := D.positive
  reflection_invariant := D.reflection_invariant
  noncompact := by
    let _ := P.adjoint
    let _ := corestrictRationalComodule φ.toCoalgHom P.adjoint
    exact (corestrictSubcomoduleOrderIso φ.toCoalgHom hφ P.adjoint) D.noncompact
  noncompact_carrier := D.noncompact_carrier

/-- The full shifted compact-weight norm is unchanged. -/
theorem inflatedCompactWeightData_cost (μ : Module.Dual ℂ D.h) :
    (inflatedCompactWeightData φ hφ e he D).cost μ = D.cost μ := rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The original noncompact representation has precisely its inflated coaction. -/
theorem inflatedCompactWeightData_noncompact_action :
    letI := P.adjoint; letI := (inflatedCartanPair P φ e he).adjoint
    (inflatedCompactWeightData φ hφ e he D).noncompact.instComodule =
      corestrictRationalComodule φ.toCoalgHom D.noncompact.instComodule := by
  let _ := P.adjoint
  let _ := corestrictRationalComodule φ.toCoalgHom P.adjoint
  exact corestrict_subcomodule_coaction φ.toCoalgHom hφ P.adjoint D.noncompact

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Every original highest-weight witness is preserved and reflected by inflation. -/
theorem isHighestWeight_inflatedCompactType_iff (τ : CompactType A) (μ : Module.Dual ℂ D.h) :
    (inflatedCompactWeightData φ hφ e he D).IsHighestWeight
      (corestrictCompactType φ.toCoalgHom hφ τ) μ ↔ D.IsHighestWeight τ μ := by
  have hact : compactRationalLieAction (inflatedCartanPair P φ e he)
      (corestrictRationalComodule φ.toCoalgHom τ.action) =
      compactRationalLieAction P τ.action := by
    apply LieHom.ext
    intro Y
    exact LinearMap.ext fun v => inflatedCartanPair_compact_action P φ e he τ.action Y v
  simp only [isHighestWeight_iff_compactRationalLieAction]
  simp only [inflatedCompactWeightData, corestrictCompactType, hact]
  rfl

end ClassicalFPP
