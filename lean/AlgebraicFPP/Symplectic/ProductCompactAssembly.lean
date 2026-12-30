import AlgebraicFPP.Symplectic.PieriProductFactors

/-! Compact representations in the two prescribed general linear coordinates. -/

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


variable {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀] {p q : ℕ}
    (C : UnitaryCompactCoordinates A₀ p q)

local notation "Aprod" => (A[p] ⊗[ℝ] A[q])
local notation "B" => ℂ ⊗[ℝ] A₀
local notation "k[" r "]" => lemma47NativePointOfMatrixHom r

local notation "φ" => (productCoordinates C).symm.toBialgHom
local notation "ε" => productPointHom A[p] A[q] k[p] k[q]

theorem from_product_point (g : G[p]) (h : G[q]) :
    (C.points.symm (g,h)).ofConv.comp (φ).toAlgHom = ((ε) (g,h)).ofConv := by
  rw [← product_point C g h]
  exact AlgHom.ext fun z ↦ congrArg ((ε) (g,h)).ofConv ((productCoordinates C).apply_symm_apply z)

variable {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]

def fromProduct (u : RationalRepresentation A[p] U) (w : RationalRepresentation A[q] W) :
    RationalRepresentation A₀ (U ⊗[ℂ] W) :=
  corestrictRationalComodule (φ).toCoalgHom (productRationalTensor u w)

theorem fromProduct_act (u : RationalRepresentation A[p] U) (w : RationalRepresentation A[q] W)
    (g : G[p]) (h : G[q]) (x : U) (y : W) :
    atPoint (C.points.symm (g,h)).ofConv (fromProduct C u w) (x ⊗ₜ[ℂ] y) =
      act u g x ⊗ₜ[ℂ] act w h y := by
  unfold fromProduct
  rw [pairCoordinate_corestrict_atPoint, from_product_point C g h, productRationalTensor_atPoint,
    productPointHom_comp_inl,productPointHom_comp_inr] <;> rfl

/-- Any two prescribed simple factors give a simple rational representation
in the compact coordinates of the given unitary group. -/
theorem assemble_factors (L : CompactType A[p]) (R : CompactType A[q]) :
    ∃ (τ : CompactType A₀) (E : ((Fin L.dim → ℂ) ⊗[ℂ] (Fin R.dim → ℂ)) ≃ₗ[ℂ] (Fin τ.dim → ℂ)),
      ∀ (g : G[p]) (h : G[q]) x y,
        atPoint (C.points.symm (g,h)).ofConv τ.action (E (x ⊗ₜ[ℂ] y)) =
          E (act L.action g x ⊗ₜ[ℂ] act R.action h y) := by
  obtain ⟨σ,f,hf⟩ := exists_productCompactType_rational_tensor_isomorphism k[p] k[q]
    (points_separate p) (points_separate q) L R
  let τ := corestrictCompactType (φ).toCoalgHom (productCoordinates C).symm.injective σ
  letI := productRationalTensor L.action R.action
  letI := σ.action
  refine ⟨τ,LinearEquiv.ofBijective f.toLinearMap hf,?_⟩
  intro g h x y
  have e := atPoint_natural ((ε) (g,h)).ofConv f.toLinearMap f.map_coact (x ⊗ₜ[ℂ] y)
  rw [productRationalTensor_atPoint, productPointHom_comp_inl, productPointHom_comp_inr] at e
  change atPoint (C.points.symm (g,h)).ofConv (corestrictRationalComodule (φ).toCoalgHom σ.action)
    (f.toLinearMap (x ⊗ₜ[ℂ] y)) = _
  rw [pairCoordinate_corestrict_atPoint,from_product_point C g h]
  exact e

end ClassicalFPP.UnitaryPieri
