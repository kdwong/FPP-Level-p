import ClassicalFPP.SectionFiveQuaternionicProductHighest
import ClassicalFPP.SectionFourOriginalProductHighestFactors
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! A detected external tensor coefficient gives an original product compact type. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open ClassicalFPP.SectionSix TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 300000
set_option Elab.async false

namespace ClassicalFPP.SectionFive

private theorem tensorEvaluation_nonzero_of_left_surjective
    {C U V T W : Type} [AddCommGroup C] [Module ℂ C] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup T] [Module ℂ T]
    [AddCommGroup W] [Module ℂ W]
    (f : C →ₗ[ℂ] U) (hf : Function.Surjective f) (g : T →ₗ[ℂ] V)
    (φ : U ⊗[ℂ] V →ₗ[ℂ] W)
    (hne : φ.comp (TensorProduct.map (LinearMap.id : U →ₗ[ℂ] U) g) ≠ 0) :
    φ.comp (TensorProduct.map f g) ≠ 0 := by
  have hs : Function.Surjective (TensorProduct.map f (LinearMap.id : T →ₗ[ℂ] T)) :=
    TensorProduct.map_surjective hf (fun x ↦ ⟨x, rfl⟩)
  have he : (TensorProduct.map (LinearMap.id : U →ₗ[ℂ] U) g).comp
      (TensorProduct.map f (LinearMap.id : T →ₗ[ℂ] T)) = TensorProduct.map f g := by
    apply TensorProduct.ext'
    intro x y
    rfl
  intro hz
  apply hne
  apply (LinearMap.cancel_right hs).mp
  rw [LinearMap.comp_assoc, he, hz, LinearMap.zero_comp]

private theorem product_detection_of_equiv
    {A₁ A₂ : Type} [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
    (τ : CompactType A₁) (ρ : CompactType A₂) (θ : CompactType (A₁ ⊗[ℝ] A₂))
    {U V W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (c : RationalRepresentation A₁ U) (d : RationalRepresentation A₂ V) :
    letI := τ.action
    letI := ρ.action
    letI := c
    letI := d
    letI := productRationalTensor τ.action ρ.action
    letI := productRationalTensor c d
    letI := θ.action
    ∀ (H : Hom ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
      ((Fin τ.dim → ℂ) ⊗[ℂ] (Fin ρ.dim → ℂ)) (Fin θ.dim → ℂ))
      (hH : Function.Bijective H)
      (F₁ : Hom ℂ (ℂ ⊗[ℝ] A₁) (Fin τ.dim → ℂ) U) (hF₁ : Function.Bijective F₁.toLinearMap)
      (F₂ : Hom ℂ (ℂ ⊗[ℝ] A₂) (Fin ρ.dim → ℂ) V)
      (φ : U ⊗[ℂ] V →ₗ[ℂ] W)
      (hne : φ.comp (TensorProduct.map (LinearMap.id : U →ₗ[ℂ] U) F₂.toLinearMap) ≠ 0),
      ∃ G : Hom ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (Fin θ.dim → ℂ) (U ⊗[ℂ] V),
        φ.comp G.toLinearMap ≠ 0 := by
  letI := τ.action
  letI := ρ.action
  letI := c
  letI := d
  letI := productRationalTensor τ.action ρ.action
  letI := productRationalTensor c d
  letI := θ.action
  intro H hH F₁ hF₁ F₂ φ hne
  let i₁ := productCoordinateInl A₁ A₂
  let i₂ := productCoordinateInr A₁ A₂
  letI := pushCoaction (C := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) τ.action i₁
  letI := pushCoaction (C := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) ρ.action i₂
  letI := pushCoaction (C := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) c i₁
  letI := pushCoaction (C := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) d i₂
  let C₀ := productRationalTensor τ.action ρ.action
  let C₁ := productRationalTensor c d
  letI := C₀
  letI := C₁
  letI := θ.action
  let F₁' : Hom ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (Fin τ.dim → ℂ) U :=
    corestrictHom i₁.toCoalgHom F₁
  let F₂' : Hom ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (Fin ρ.dim → ℂ) V :=
    corestrictHom i₂.toCoalgHom F₂
  let J : Hom ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
      ((Fin τ.dim → ℂ) ⊗[ℂ] (Fin ρ.dim → ℂ)) (U ⊗[ℂ] V) := Hom.tensorMap F₁' F₂'
  have hJ : J.toLinearMap = TensorProduct.map F₁.toLinearMap F₂.toLinearMap := by
    simp only [J, F₁', F₂', Hom.tensorMap_toLinearMap, corestrictHom_toLinearMap]
  have hn : φ.comp J.toLinearMap ≠ 0 := by
    rw [hJ]
    exact tensorEvaluation_nonzero_of_left_surjective F₁.toLinearMap hF₁.2 F₂.toLinearMap φ hne
  let Hinv := SectionFour.inverseRationalHom C₀ θ.action H hH
  let G := J.comp Hinv
  have hInv : Function.Surjective Hinv.toLinearMap :=
    (LinearEquiv.ofBijective H.toLinearMap hH).symm.surjective
  refine ⟨G, fun hz ↦ hn ?_⟩
  apply (LinearMap.cancel_right hInv).mp
  change φ.comp G.toLinearMap = (0 : (Fin τ.dim → ℂ) ⊗[ℂ] (Fin ρ.dim → ℂ) →ₗ[ℂ] W).comp Hinv.toLinearMap
  rw [hz, LinearMap.zero_comp]


set_option maxHeartbeats 800000 in
/-- The established product theorem constructs an original product compact
type for every pair of factor compact types, independently of coefficient maps. -/
theorem originalQuaternionic_exists_product_type
    (p q : ℕ)
    (τ : CompactType (quaternionicCompactCoordinateAlgebra p))
    (ρ : CompactType (quaternionicCompactCoordinateAlgebra q)) :
    ∃ θ : CompactType (quaternionicCompactProductCoordinateAlgebra p q),
      SectionFour.IsRationalProductCompactType τ ρ θ := by
  let A₁ := quaternionicCompactCoordinateAlgebra p
  let A₂ := quaternionicCompactCoordinateAlgebra q
  let B₁ := ℂ ⊗[ℝ] A₁
  let B₂ := ℂ ⊗[ℝ] A₂
  let ε₁ : WithConv (B₁ →ₐ[ℂ] ℂ) →* WithConv (B₁ →ₐ[ℂ] ℂ) := MonoidHom.id _
  let ε₂ : WithConv (B₂ →ₐ[ℂ] ℂ) →* WithConv (B₂ →ₐ[ℂ] ℂ) := MonoidHom.id _
  have h₁ : SeparatingPointFamily (fun k : WithConv (B₁ →ₐ[ℂ] ℂ) ↦ (ε₁ k).ofConv) :=
    fun a b h ↦ quaternionicCompactAlgebraicPointsSeparate p a b (fun f ↦ h (WithConv.toConv f))
  have h₂ : SeparatingPointFamily (fun k : WithConv (B₂ →ₐ[ℂ] ℂ) ↦ (ε₂ k).ofConv) :=
    fun a b h ↦ quaternionicCompactAlgebraicPointsSeparate q a b (fun f ↦ h (WithConv.toConv f))
  let hex := exists_productCompactType_rational_tensor_isomorphism
    (A₁ := A₁) (A₂ := A₂)
    (G := WithConv (B₁ →ₐ[ℂ] ℂ)) (H := WithConv (B₂ →ₐ[ℂ] ℂ))
    ε₁ ε₂ h₁ h₂ τ ρ
  let θ := hex.choose
  let H := hex.choose_spec.choose
  have hH := hex.choose_spec.choose_spec
  exact ⟨θ, H, hH⟩

attribute [local irreducible] TauCeti.GeneralLinear.coordinateHopfAlgebra

/-- Nonzero evaluation on the prescribed factor embedding is nonzero on an
actual rational compact type of the original quaternionic product. The
product identification is retained for the existing highest-weight theorem. -/
theorem originalQuaternionic_exists_product_detecting_type
    (p q : ℕ)
    (τ : CompactType (quaternionicCompactCoordinateAlgebra p))
    (ρ : CompactType (quaternionicCompactCoordinateAlgebra q))
    {U V W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (c : RationalRepresentation (quaternionicCompactCoordinateAlgebra p) U)
    (d : RationalRepresentation (quaternionicCompactCoordinateAlgebra q) V) :
    letI := τ.action
    letI := ρ.action
    letI := c
    letI := d
    ∀ (F₁ : Hom ℂ (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra p) (Fin τ.dim → ℂ) U)
    (hF₁ : Function.Bijective F₁.toLinearMap)
    (F₂ : Hom ℂ (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra q) (Fin ρ.dim → ℂ) V)
    (φ : U ⊗[ℂ] V →ₗ[ℂ] W)
    (hne : φ.comp (TensorProduct.map (LinearMap.id : U →ₗ[ℂ] U) F₂.toLinearMap) ≠ 0),
    ∃ θ : CompactType (quaternionicCompactProductCoordinateAlgebra p q),
      SectionFour.IsRationalProductCompactType τ ρ θ ∧
      (letI := θ.action
       letI := productRationalTensor c d
       ∃ G : Hom ℂ (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q)
         (Fin θ.dim → ℂ) (U ⊗[ℂ] V), φ.comp G.toLinearMap ≠ 0) := by
  letI := τ.action
  letI := ρ.action
  letI := c
  letI := d
  intro F₁ hF₁ F₂ φ hne
  let hex := originalQuaternionic_exists_product_type p q τ ρ
  let θ := hex.choose
  let H := hex.choose_spec.choose
  have hH := hex.choose_spec.choose_spec
  exact ⟨θ, hex.choose_spec, product_detection_of_equiv τ ρ θ c d H hH F₁ hF₁ F₂ φ hne⟩

end ClassicalFPP.SectionFive
