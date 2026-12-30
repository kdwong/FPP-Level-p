import SharedGK.Modules.Basic
import AlgebraicFPP.NestedRadical
import ClassicalFPP.ParabolicDeterminantTwist

/-! Equivariance of each summand in the nested nilradical decomposition. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour.NestedNormalizedParabolicData

universe u


variable {A₀ B₁ B₂ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B₁] [HopfAlgebra ℂ B₁] [CommRing B₂] [HopfAlgebra ℂ B₂]
  {P : CartanPair A₀ g₀} {Q₁ : ProperThetaStableParabolic P B₁}
  [Q₁.ambientPair.Presentation] {Q₂ : ProperThetaStableParabolic P B₂}
  [Q₂.ambientPair.Presentation] (N : NestedNormalizedParabolicData Q₁ Q₂)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "R" => N.relative

local notation "φ" => (R).compact.coordinate
local notation "E" => N.radicalSum N.radical_inclusion N.radical_decomposition
local notation "d₂" => corestrictRationalComodule (φ).toCoalgHom Q₂.radicalCoaction

theorem outer_radical_colinear
    (hc : corestrictRationalComodule (φ).toCoalgHom Q₂.ambientPair.adjoint =
      Q₁.ambientPair.adjoint) :
    let i := (E).toLinearMap.comp (LinearMap.inl ℂ Q₂.u (R).radical.V)
    (i.rTensor B₁).comp (d₂).coact = Q₁.radicalCoaction.coact.comp i := by
  intro i
  refine ProperThetaStableParabolic.coact_inclusion (d₂).coact Q₁.radicalCoaction.coact
    Q₁.ambientPair.adjoint.coact i Q₁.u.incl.toLinearMap Subtype.val_injective ?_ Q₁.radical_adjoint
  have hi : Q₁.u.incl.toLinearMap.comp i = Q₂.u.incl.toLinearMap := by
    apply LinearMap.ext
    intro v
    change (E (v,0) : 𝔤) = (v : 𝔤)
    simp only [radicalSum_apply, map_zero, add_zero]
  rw [hi, ← hc]
  letI := Q₂.radicalCoaction
  letI := Q₂.ambientPair.adjoint
  let j : TauCeti.Comodule.Hom ℂ B₂ Q₂.u 𝔤 :=
    ⟨Q₂.u.incl.toLinearMap,Q₂.radical_adjoint⟩
  letI : TauCeti.Comodule ℂ B₁ Q₂.u := (d₂)
  letI : TauCeti.Comodule ℂ B₁ 𝔤 :=
    corestrictRationalComodule (φ).toCoalgHom Q₂.ambientPair.adjoint
  exact (corestrictHom (φ).toCoalgHom j).map_coact

theorem relative_radical_colinear
    (ha : (Q₂.l.incl.toLinearMap.rTensor B₁).comp (R).ambientPair.adjoint.coact =
      Q₁.ambientPair.adjoint.coact.comp Q₂.l.incl.toLinearMap) :
    let k := (E).toLinearMap.comp (LinearMap.inr ℂ Q₂.u (R).radical.V)
    (k.rTensor B₁).comp (R).radical.coact = Q₁.radicalCoaction.coact.comp k := by
  intro k
  refine ProperThetaStableParabolic.coact_inclusion (R).radical.coact Q₁.radicalCoaction.coact
    Q₁.ambientPair.adjoint.coact k Q₁.u.incl.toLinearMap Subtype.val_injective ?_ Q₁.radical_adjoint
  have hk : Q₁.u.incl.toLinearMap.comp k = Q₂.l.incl.toLinearMap.comp (R).radicalEmbedding := by
    apply LinearMap.ext
    intro v
    change (E (0,v) : 𝔤) = (Q₂.l.incl.toLinearMap.comp (R).radicalEmbedding) v
    simp only [radicalSum_apply, ZeroMemClass.coe_zero, zero_add]
  rw [hk]
  letI := (R).radical.coaction
  letI := (R).ambientPair.adjoint
  letI := Q₁.ambientPair.adjoint
  let i : TauCeti.Comodule.Hom ℂ B₁ (R).radical.V Q₂.l :=
    ⟨(R).radicalEmbedding,(R).radical_adjoint⟩
  let j : TauCeti.Comodule.Hom ℂ B₁ Q₂.l 𝔤 := ⟨Q₂.l.incl.toLinearMap,ha⟩
  exact (j.comp i).map_coact

end ClassicalFPP.SectionFour.NestedNormalizedParabolicData
