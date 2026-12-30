import AlgebraicFPP.CoveringCharacter
import ClassicalFPP.DeterminantIsotypicUntwist
import ClassicalFPP.CorestrictionTensor

/-! Pieri occurrences on the covering compact group. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open WithConv HopfAlgebra
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule SectionFour SectionSeven

variable {A B g l : Type} [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation]
  {Q : GKCoordinates (ℂ ⊗[ℝ] B) l} [Q.Presentation]
  {Γ : PairConjugation P} {γ : PairConjugation Q} (L : PairCover Γ γ)
  (χ : PairCharacter Q)
local notation "A₀" => ℂ ⊗[ℝ] A
local notation "B₀" => ℂ ⊗[ℝ] B

namespace RationalComodule
variable {C U V : Type} [CommRing C] [HopfAlgebra ℂ C]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

private abbrev tensorOf (r : TauCeti.Comodule ℂ C U) (s : TauCeti.Comodule ℂ C V) :=
  letI := r
  letI := s
  TauCeti.Comodule.tensor ℂ C U V

/-- On a tensor product the scalar character on the first module
acts on the whole tensor product. -/
theorem tensor_twist_left (hp : AlgebraicPointsSeparate C) (z : GroupLike ℂ C)
    (r : TauCeti.Comodule ℂ C U) (s : TauCeti.Comodule ℂ C V) :
    tensorOf (letI := r; twist (V := U) z) s =
      (letI := tensorOf r s; twist (V := U ⊗[ℂ] V) z) := by
  let r' : TauCeti.Comodule ℂ C U := letI := r; twist z
  let t' : TauCeti.Comodule ℂ C (U ⊗[ℂ] V) := letI := tensorOf r s; twist z
  apply TauCeti.Comodule.ext
  apply TensorProduct.ext'
  intro u v
  apply tensor_eq_of_algebraicPoints hp
  intro p
  change atPoint p (tensorOf r' s) (u ⊗ₜ[ℂ] v) = atPoint p t' (u ⊗ₜ[ℂ] v)
  exact (atPoint_tensor p r' s u v).trans (by
    rw [show atPoint p r' u = _ from twist_atPoint z r p u,
      show atPoint p t' (u ⊗ₜ[ℂ] v) = _ from twist_atPoint z (tensorOf r s) p _,
      show atPoint p (tensorOf r s) (u ⊗ₜ[ℂ] v) = _ from atPoint_tensor p r s u v,
      TensorProduct.smul_tmul'])

end RationalComodule

namespace SectionSeven.PairCover

/-- Translation of the compact type does not translate the tangent
factor. It preserves exactly the directional tensor occurrences. -/
theorem shifted_tensor {U : Type} [AddCommGroup U] [Module ℂ U]
    (τ σ : CompactType A) (r : RationalRepresentation A U) :
    (L.shiftedType χ τ).Occurs
      (letI := (L.shiftedType χ σ).action
       letI := corestrictRationalComodule L.coordinates.toCoalgHom r
       TauCeti.Comodule.tensor ℂ (B₀) (Fin (L.shiftedType χ σ).dim → ℂ) U) ↔
      τ.Occurs (letI := σ.action; letI := r; TauCeti.Comodule.tensor ℂ (A₀) (Fin σ.dim → ℂ) U) := by
  let D := corestrictCompactType L.coordinates.toCoalgHom L.injective σ
  let r' := corestrictRationalComodule L.coordinates.toCoalgHom r
  change (L.shiftedType χ τ).Occurs
    (RationalComodule.tensorOf (letI := D.action; twist (V := Fin D.dim → ℂ) χ.value) r') ↔ _
  rw [tensor_twist_left L.points χ.value D.action r']
  unfold shiftedType
  rw [CompactType.translated_occurs]
  exact compactType_occurs_tensor_corestrict_iff L.coordinates L.injective τ σ.action r

end SectionSeven.PairCover

end ClassicalFPP
