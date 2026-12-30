import AlgebraicFPP.Symplectic.PieriProductFactors
import AlgebraicFPP.Symplectic.PieriTangent
import ClassicalFPP.ProductRationalIsotypic
import ClassicalFPP.ProductRationalOccurrences
import ClassicalFPP.TensorRepresentationInterchange
import ClassicalFPP.SectionFourPieriCompact

/-! Tensor interchange on the two general linear factors of the compact group. -/

noncomputable section
open WithConv LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct BigOperators
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 640000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryPieri
attribute [local instance 100] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp

local notation "A[" r "]" => compactSymplecticCoordinateAlgebra r
local notation "G[" r "]" => Matrix.GeneralLinearGroup (Fin r) ℂ
local notation "V[" r "]" => Fin r → ℂ

open Representation
open private ClassicalFPP.occurs_source_equiv_iff from ClassicalFPP.ProductRationalOccurrences

variable {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀] {p q : ℕ}
    {C : UnitaryCompactCoordinates A₀ p q}
    {U W Z : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup Z] [Module ℂ Z]

local notation "k[" r "]" => lemma47NativePointOfMatrixHom r

private abbrev factorRep {n : ℕ} (c : RationalRepresentation A[n] U) :=
  (pointRepresentation c).comp k[n]

private def point_equiv {c : RationalRepresentation A₀ Z}
    {d : RationalRepresentation A[p] U} {e : RationalRepresentation A[q] W}
    {L : (U ⊗[ℂ] W) ≃ₗ[ℂ] Z} (he : ProductAction C c d e L) :
    Representation.Equiv
      (Representation.tprod ((factorRep d).comp (MonoidHom.fst G[p] G[q]))
        ((factorRep e).comp (MonoidHom.snd G[p] G[q])))
      ((pointRepresentation c).comp C.points.symm.toMonoidHom) := by
  refine Representation.Equiv.mk L ?_
  rintro ⟨g,h⟩
  apply TensorProduct.ext'
  intro x y
  exact (he g h x y).symm

private theorem factor_occurs {n : ℕ} (τ δ : CompactType A[n])
    (d : RationalRepresentation A[n] U)
    (h : δ.Occurs (compactPieriTensorCoaction τ d)) :
    Occurs (factorRep δ.action) (Representation.tprod (factorRep τ.action) (factorRep d)) := by
  have he := (compactType_occurs_iff_point_occurs k[n] (points_separate n) δ
    (compactPieriTensorCoaction τ d)).mp h
  unfold factorRep
  rw [← pointRepresentation_tensor k[n] τ.action d]
  exact he

private def tensor_equiv {G X : Type} [Group G] [AddCommGroup X] [Module ℂ X]
    {ρ : Representation ℂ G U} {σ : Representation ℂ G W}
    {π : Representation ℂ G Z} {ξ : Representation ℂ G X}
    (e : ρ.Equiv σ) (f : π.Equiv ξ) : (ρ.tprod π).Equiv (σ.tprod ξ) :=
  Representation.Equiv.mk (TensorProduct.congr e.toLinearEquiv f.toLinearEquiv)
    (e.toIntertwiningMap.tensor f.toIntertwiningMap).2

theorem assemble {τ δ : CompactType A₀} (S : Factors C τ) (T : Factors C δ)
    {c : RationalRepresentation A₀ Z}
    {d : RationalRepresentation A[p] U} {e : RationalRepresentation A[q] W}
    {L : (U ⊗[ℂ] W) ≃ₗ[ℂ] Z} (he : ProductAction C c d e L)
    (hl : T.left.Occurs (compactPieriTensorCoaction S.left d))
    (hr : T.right.Occurs (compactPieriTensorCoaction S.right e)) :
    δ.Occurs (compactPieriTensorCoaction τ c) := by
  let ε : UnitaryCompactMatrixGroup p q →* WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ) :=
    C.points.symm.toMonoidHom
  have hpts : SeparatingPointFamily fun t ↦ (ε t).ofConv := by
    intro x y h
    apply points_separate_product C
    intro k
    have hk : (C.points.symm (C.points (toConv k))).ofConv x =
        (C.points.symm (C.points (toConv k))).ofConv y := h (C.points (toConv k))
    rw [C.points.symm_apply_apply] at hk
    exact hk
  have hS : ProductAction C τ.action S.left.action S.right.action S.equiv := S.action
  have hT : ProductAction C δ.action T.left.action T.right.action T.equiv := T.action
  have h := occurs_externalTensor_of_factor_tensors
    (factorRep T.left.action) (factorRep T.right.action) (factorRep S.left.action)
    (factorRep d) (factorRep S.right.action) (factorRep e)
    (factor_occurs _ _ _ hl) (factor_occurs _ _ _ hr)
  apply (compactType_occurs_iff_point_occurs ε hpts δ (compactPieriTensorCoaction τ c)).mpr
  apply (ClassicalFPP.occurs_source_equiv_iff (point_equiv hT) _).mpr
  have h' := occurs_target_equiv (tensor_equiv (point_equiv hS) (point_equiv he)) h
  rw [← pointRepresentation_tensor ε τ.action c] at h'
  exact h'

end ClassicalFPP.UnitaryPieri
