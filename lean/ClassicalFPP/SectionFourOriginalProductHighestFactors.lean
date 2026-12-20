import ClassicalFPP.SectionFourOriginalProductHighestAssembly
import ClassicalFPP.SectionFourContentLeviProductCoordinates
import ClassicalFPP.SectionFourReductiveProductWitness
import ClassicalFPP.SectionFourTensorHighestFactors
import ClassicalFPP.ProductCoordinateTangentEquiv
import ClassicalFPP.SectionFourSpectatorHighestTensor
import ClassicalFPP.SectionFourOriginalHighestNativeCriterion
import ClassicalFPP.SectionFourTangentEquivalenceNaturality
import ClassicalFPP.SectionFourOriginalContentLocalHighest

/-! The compact spectator type retained from the specified original
compact Levi type, with its actual rational action and highest vector. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups WithConv
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct Classical

set_option maxHeartbeats 400000
set_option maxRecDepth 4096
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

section RationalInverse

variable {B U V : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

/-- The inverse of a bijective rational morphism is rational, on the
specified original coactions. -/
def inverseRationalHom (c : TauCeti.Comodule ℂ B U) (d : TauCeti.Comodule ℂ B V)
    (F : letI := c; letI := d; Hom ℂ B U V) (hF : Function.Bijective F) :
    letI := d; letI := c; Hom ℂ B V U := by
  letI := c
  letI := d
  let e := LinearEquiv.ofBijective F.toLinearMap hF
  refine ⟨e.symm.toLinearMap, ?_⟩
  ext v
  obtain ⟨u, rfl⟩ := hF.2 v
  change TensorProduct.map e.symm.toLinearMap LinearMap.id (d.coact (F u)) =
    c.coact (e.symm (F u))
  rw [← F.map_coact_apply, TensorProduct.map_map]
  change TensorProduct.map (e.symm.toLinearMap.comp e.toLinearMap) LinearMap.id (c.coact u) =
    c.coact (e.symm (e u))
  simp

/-- An injective equivariant map preserves occurrence of a compact type. -/
theorem compactType_occurs_rationalHom
    {A : Type*} [CommRing A] [HopfAlgebra ℝ A]
    (c : RationalRepresentation A U) (d : RationalRepresentation A V)
    (F : letI := c; letI := d; Hom ℂ (ℂ ⊗[ℝ] A) U V) (hF : Function.Injective F)
    (τ : CompactType A) (hτ : τ.Occurs c) : τ.Occurs d := by
  letI := τ.action
  letI := c
  letI := d
  obtain ⟨f, hf⟩ := hτ
  refine ⟨F.comp f, ?_⟩
  intro hz
  apply hf
  apply LinearMap.ext
  intro v
  change f v = 0
  apply hF
  change F (f v) = F 0
  exact (LinearMap.congr_fun hz v).trans (map_zero F).symm

/-- A bijective rational morphism preserves and reflects occurrence of
every specified rational compact type. -/
theorem compactType_occurs_bijective_rationalHom_iff
    {A : Type*} [CommRing A] [HopfAlgebra ℝ A]
    (c : RationalRepresentation A U) (d : RationalRepresentation A V)
    (F : letI := c; letI := d; Hom ℂ (ℂ ⊗[ℝ] A) U V) (hF : Function.Bijective F)
    (τ : CompactType A) : τ.Occurs c ↔ τ.Occurs d := by
  refine ⟨compactType_occurs_rationalHom c d F hF.1 τ, ?_⟩
  apply compactType_occurs_rationalHom d c (inverseRationalHom c d F hF) ?_ τ
  exact (LinearEquiv.ofBijective F.toLinearMap hF).symm.injective

end RationalInverse

section RationalProductTypes

universe u

variable {A₀ A₁ A₂ : Type u}
  [CommRing A₀] [HopfAlgebra ℝ A₀] [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂]

theorem corestrictRationalComodule_equiv_cancel
    {B C V : Type*} [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]
    [AddCommGroup V] [Module ℂ V] (φ : B ≃ₐc[ℂ] C) (d : TauCeti.Comodule ℂ B V) :
    corestrictRationalComodule φ.symm.toBialgHom.toCoalgHom
      (corestrictRationalComodule φ.toBialgHom.toCoalgHom d) = d := by
  apply TauCeti.Comodule.ext
  ext v
  change TensorProduct.map LinearMap.id φ.symm.toBialgHom.toCoalgHom.toLinearMap
    (TensorProduct.map LinearMap.id φ.toBialgHom.toCoalgHom.toLinearMap (d.coact v)) = d.coact v
  rw [TensorProduct.map_map]
  have he : φ.symm.toBialgHom.toCoalgHom.toLinearMap.comp
      φ.toBialgHom.toCoalgHom.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro a
    exact φ.symm_apply_apply a
  rw [he, LinearMap.id_comp, TensorProduct.map_id, LinearMap.id_apply]

/-- Decomposition of the specified original compact type retains an
actual tensor isomorphism over the original coordinate algebra. -/
theorem originalCompactType_product_decomposition
    {G K : Type*} [Group G] [Group K]
    (φ : (ℂ ⊗[ℝ] A₀) ≃ₐc[ℂ] (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)))
    (ε₁ : G →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
    (ε₂ : K →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
    (hε₁ : SeparatingPointFamily fun k ↦ (ε₁ k).ofConv)
    (hε₂ : SeparatingPointFamily fun l ↦ (ε₂ l).ofConv)
    (θ : CompactType A₀) :
    ∃ (τ : CompactType A₁) (σ : CompactType A₂),
      IsRationalProductCompactType τ σ
        (corestrictCompactType φ.toBialgHom.toCoalgHom φ.injective θ) ∧
      ∃ F : ((Fin τ.dim → ℂ) ⊗[ℂ] (Fin σ.dim → ℂ)) →ₗ[ℂ] (Fin θ.dim → ℂ),
        Function.Bijective F ∧
        (TensorProduct.map F LinearMap.id).comp
          (transportedProductRationalTensor τ.action σ.action φ.symm.toBialgHom).coact =
            θ.action.coact.comp F := by
  let θ' := corestrictCompactType φ.toBialgHom.toCoalgHom φ.injective θ
  obtain ⟨τ, σ, F, hF⟩ := productCompactType_rational_tensor_isomorphism ε₁ ε₂ hε₁ hε₂ θ'
  letI := productRationalTensor τ.action σ.action
  letI := θ'.action
  refine ⟨τ, σ, ⟨F, hF⟩, F.toLinearMap, hF, ?_⟩
  apply LinearMap.ext
  intro t
  have h := F.map_coact_apply t
  have hh := congrArg (TensorProduct.map (LinearMap.id : (Fin θ.dim → ℂ) →ₗ[ℂ] (Fin θ.dim → ℂ))
    φ.symm.toBialgHom.toCoalgHom.toLinearMap) h
  have hid : φ.symm.toBialgHom.toCoalgHom.toLinearMap.comp
      φ.toBialgHom.toCoalgHom.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact φ.symm_apply_apply x
  change TensorProduct.map LinearMap.id φ.symm.toBialgHom.toCoalgHom.toLinearMap
      (TensorProduct.map F.toLinearMap LinearMap.id ((productRationalTensor τ.action σ.action).coact t)) =
    TensorProduct.map LinearMap.id φ.symm.toBialgHom.toCoalgHom.toLinearMap
      (TensorProduct.map LinearMap.id φ.toBialgHom.toCoalgHom.toLinearMap (θ.action.coact (F t))) at hh
  simp only [TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id, hid,
    TensorProduct.map_id, LinearMap.id_apply] at hh
  change TensorProduct.map F.toLinearMap LinearMap.id
    (TensorProduct.map LinearMap.id φ.symm.toBialgHom.toCoalgHom.toLinearMap
      ((productRationalTensor τ.action σ.action).coact t)) = θ.action.coact (F t)
  simpa only [TensorProduct.map_map, LinearMap.comp_id, LinearMap.id_comp] using hh

/-- Occurrence of the specified original compact type in the actual
rational tensor representation forces occurrence of its retained factors. -/
theorem originalCompactType_product_factor_occurrences
    {G K U W V : Type*} [Group G] [Group K]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup V] [Module ℂ V]
    (φ : (ℂ ⊗[ℝ] A₀) ≃ₐc[ℂ] (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)))
    (ε₁ : G →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
    (ε₂ : K →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
    (hε₁ : SeparatingPointFamily fun k ↦ (ε₁ k).ofConv)
    (hε₂ : SeparatingPointFamily fun l ↦ (ε₂ l).ofConv)
    (θ : CompactType A₀) (τ : CompactType A₁) (σ : CompactType A₂)
    (hθ : IsRationalProductCompactType τ σ
      (corestrictCompactType φ.toBialgHom.toCoalgHom φ.injective θ))
    (d₁ : RationalRepresentation A₁ U) (d₂ : RationalRepresentation A₂ W)
    (d : RationalRepresentation A₀ V)
    (E : letI := productRationalTensor d₁ d₂
      letI := corestrictRationalComodule (C := ℂ ⊗[ℝ] A₀) (D := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
        φ.toBialgHom.toCoalgHom d
      Hom ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (U ⊗[ℂ] W) V)
    (hE : Function.Bijective E) (hocc : θ.Occurs d) :
    τ.Occurs d₁ ∧ σ.Occurs d₂ := by
  let θ' := corestrictCompactType φ.toBialgHom.toCoalgHom φ.injective θ
  let δ := corestrictRationalComodule (C := ℂ ⊗[ℝ] A₀) (D := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
    φ.toBialgHom.toCoalgHom d
  have hθ' : θ'.Occurs δ := (compactType_occurs_corestrict_iff
    φ.toBialgHom.toCoalgHom φ.injective θ d).mpr hocc
  have hprod := (compactType_occurs_bijective_rationalHom_iff
    (productRationalTensor d₁ d₂) δ E hE θ').mpr hθ'
  obtain ⟨F, hF⟩ := hθ
  exact (occurs_productRationalTensor_iff ε₁ ε₂ hε₁ hε₂ τ σ θ' F hF d₁ d₂).mp hprod
end RationalProductTypes

section OriginalProductMatrices

variable {n p q : ℕ} (c : Fin n → ℝ) (e : Fin n ≃ Fin p ⊕ Fin q)
local notation "c₁" => c ∘ e.symm ∘ Sum.inl
local notation "c₂" => c ∘ e.symm ∘ Sum.inr
local notation "A₀" => compactLeviCoordinateAlgebra n c
local notation "A₁" => compactLeviCoordinateAlgebra p (c₁)
local notation "A₂" => compactLeviCoordinateAlgebra q (c₂)
local notation "B₀" => ℂ ⊗[ℝ] A₀
local notation "BT" => ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)

/-- Native tangent matrices preserve the actual signed-content spaces. -/
theorem originalLeviNativeTangentMatrix_entry_eq_zero
    (Y : AlgebraicGroupLieAlgebra ℂ B₀) (i j : Fin n) (hij : c i ≠ c j) :
    originalLeviNativeTangentMatrix n c Y i j = 0 := by
  have hz (u v : Fin n ⊕ Fin n) (h : Sum.elim c c u ≠ Sum.elim c c v) :
      compactLeviComplexDefiningMatrix n c u v = 0 := by
    change (1 : ℂ) ⊗ₜ[ℝ] compactLeviGenericMatrix n c u v = 0
    rw [compactLeviGenericMatrix_entry_eq_zero n c u v h, TensorProduct.tmul_zero]
  have hU : (compactLeviUniversalGeneralLinear n c).val j i = 0 := by
    rw [compactLeviUniversalGeneralLinear_matrix, scalarSymplecticCayley_upper_formula]
    change (1 / 2 : ℂ) • compactLeviComplexDefiningMatrix n c (.inl j) (.inl i) +
      (Complex.I / 2 : ℂ) • compactLeviComplexDefiningMatrix n c (.inr j) (.inl i) -
      (Complex.I / 2 : ℂ) • compactLeviComplexDefiningMatrix n c (.inl j) (.inr i) +
      (1 / 2 : ℂ) • compactLeviComplexDefiningMatrix n c (.inr j) (.inr i) = 0
    rw [hz (.inl j) (.inl i) hij.symm, hz (.inr j) (.inl i) hij.symm,
      hz (.inl j) (.inr i) hij.symm, hz (.inr j) (.inr i) hij.symm]
    simp
  change -tangentFunctional B₀ Y ((compactLeviUniversalGeneralLinear n c).val j i) = 0
  rw [hU, map_zero, neg_zero]

variable (φ : (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c) ≃ₐc[ℂ]
  (ℂ ⊗[ℝ] (compactLeviCoordinateAlgebra p (c ∘ e.symm ∘ Sum.inl) ⊗[ℝ]
    compactLeviCoordinateAlgebra q (c ∘ e.symm ∘ Sum.inr))))

/-- The original compact tangent with the two prescribed factor
tangents, defined through the actual coordinate product equivalence. -/
def originalCompactProductTangentLift
    (D₁ : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₁))
    (D₂ : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₂)) : AlgebraicGroupLieAlgebra ℂ B₀ :=
  coordinateTangentMap (A := B₀) (B := BT) φ.toBialgHom
    ((productCoordinateTangentEquiv A₁ A₂).symm (D₁, D₂))

theorem originalCompactProductTangentLift_left
    (D₁ : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₁))
    (D₂ : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₂)) :
    coordinateTangentMap (originalCompactProductLeftCoordinate n c e φ)
      (originalCompactProductTangentLift c e φ D₁ D₂) = D₁ := by
  let T := (productCoordinateTangentEquiv A₁ A₂).symm (D₁, D₂)
  have hh := coordinateTangentMap_equiv_inverse_comp_apply
    (A := ℂ ⊗[ℝ] A₁) (B := B₀) (C := BT) φ (productCoordinateInl A₁ A₂) T
  exact hh.trans (congrArg Prod.fst
    ((productCoordinateTangentEquiv A₁ A₂).apply_symm_apply (D₁, D₂)))

theorem originalCompactProductTangentLift_right
    (D₁ : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₁))
    (D₂ : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₂)) :
    coordinateTangentMap (originalCompactProductRightCoordinate n c e φ)
      (originalCompactProductTangentLift c e φ D₁ D₂) = D₂ := by
  let T := (productCoordinateTangentEquiv A₁ A₂).symm (D₁, D₂)
  have hh := coordinateTangentMap_equiv_inverse_comp_apply
    (A := ℂ ⊗[ℝ] A₂) (B := B₀) (C := BT) φ (productCoordinateInr A₁ A₂) T
  exact hh.trans (congrArg Prod.snd
    ((productCoordinateTangentEquiv A₁ A₂).apply_symm_apply (D₁, D₂)))

theorem originalLeviNativeTangentMatrix_zero {m : ℕ} (s : Fin m → ℝ) :
    originalLeviNativeTangentMatrix m s
      (0 : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra m s)) = 0 := by
  ext i j
  change -tangentFunctional (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra m s)
    (0 : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra m s))
    ((compactLeviUniversalGeneralLinear m s).val j i) = 0
  simp [tangentFunctional]

/-- The spectator tangent lift is zero on the entire selected block,
and equals the given tangent on the spectator block. -/
theorem originalCompactProductTangentLift_spectator_matrix
    (hφ : originalCompactProductMatrixComparison n c e φ)
    (hsep : ∀ i j, c (e.symm (.inl i)) ≠ c (e.symm (.inr j)))
    (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₂)) :
    (originalLeviNativeTangentMatrix n c (originalCompactProductTangentLift c e φ 0 D)).submatrix
      e.symm e.symm = Matrix.fromBlocks 0 0 0 (originalLeviNativeTangentMatrix q (c₂) D) := by
  let Y := originalCompactProductTangentLift c e φ 0 D
  have hl := originalCompactProductLeftCoordinate_nativeTangent n c e φ hφ Y
  have hr := originalCompactProductRightCoordinate_nativeTangent n c e φ hφ Y
  rw [originalCompactProductTangentLift_left c e φ 0 D,
    originalLeviNativeTangentMatrix_zero (c ∘ e.symm ∘ Sum.inl)] at hl
  rw [originalCompactProductTangentLift_right c e φ 0 D] at hr
  ext (i | i) (j | j)
  · exact (congrArg (fun M ↦ M i j) hl).symm
  · exact originalLeviNativeTangentMatrix_entry_eq_zero c Y _ _ (hsep i j)
  · exact originalLeviNativeTangentMatrix_entry_eq_zero c Y _ _ (hsep j i).symm
  · exact (congrArg (fun M ↦ M i j) hr).symm

/-- A diagonal spectator tangent has the corresponding diagonal
matrix on the original axes and vanishes on the selected axes. -/
theorem originalCompactProductTangentLift_spectator_diagonal
    (hφ : originalCompactProductMatrixComparison n c e φ)
    (hsep : ∀ i j, c (e.symm (.inl i)) ≠ c (e.symm (.inr j)))
    (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₂)) (β : Fin q → ℂ)
    (hD : originalLeviNativeTangentMatrix q (c₂) D = Matrix.diagonal β) :
    originalLeviNativeTangentMatrix n c (originalCompactProductTangentLift c e φ 0 D) =
      Matrix.diagonal (Sum.elim (fun _ : Fin p ↦ (0 : ℂ)) β ∘ e) := by
  have hm := originalCompactProductTangentLift_spectator_matrix c e φ hφ hsep D
  rw [hD] at hm
  ext i j
  obtain ⟨i, rfl⟩ := e.symm.surjective i
  obtain ⟨j, rfl⟩ := e.symm.surjective j
  have h := congrArg (fun M ↦ M i j) hm
  cases i <;> cases j <;>
    simpa only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.diagonal_apply, Function.comp_apply, e.apply_symm_apply,
      e.symm.injective.eq_iff, Sum.inl.injEq, Sum.inr.injEq, Sum.elim_inl, Sum.elim_inr,
      Sum.inl_ne_inr, Sum.inr_ne_inl, if_false, ite_self] using h

/-- A strictly upper spectator tangent is strictly upper on the
original axes when the spectator axes retain their increasing order. -/
theorem originalCompactProductTangentLift_spectator_upper
    (hφ : originalCompactProductMatrixComparison n c e φ)
    (hsep : ∀ i j, c (e.symm (.inl i)) ≠ c (e.symm (.inr j)))
    (hrest : StrictMono (fun i : Fin q ↦ e.symm (.inr i)))
    (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₂))
    (hD : ∀ i j : Fin q, j ≤ i → originalLeviNativeTangentMatrix q (c₂) D i j = 0) :
    ∀ i j : Fin n, j ≤ i →
      originalLeviNativeTangentMatrix n c (originalCompactProductTangentLift c e φ 0 D) i j = 0 := by
  have hm := originalCompactProductTangentLift_spectator_matrix c e φ hφ hsep D
  intro i j hji
  obtain ⟨i, rfl⟩ := e.symm.surjective i
  obtain ⟨j, rfl⟩ := e.symm.surjective j
  have h := congrArg (fun M ↦ M i j) hm
  cases i with
  | inl i => cases j <;> exact h
  | inr i =>
    cases j with
    | inl j => exact h
    | inr j => exact h.trans (hD i j (hrest.le_iff_le.mp hji))

private theorem rational_tangent_zero {B V : Type*} [CommRing B] [HopfAlgebra ℂ B]
    [AddCommGroup V] [Module ℂ V] (d : TauCeti.Comodule ℂ B V) :
    (letI := d; coactComponent (tangentFunctional B (0 : AlgebraicGroupLieAlgebra ℂ B))) =
      (0 : Module.End ℂ V) := by
  letI := d
  exact (RationalComodule.lieAction V).map_zero

set_option maxHeartbeats 1500000 in
/-- The spectator highest vector is extracted from the actual full
highest vector through its specified rational tensor isomorphism. -/
theorem originalCompactProduct_spectator_highest
    (hφ : originalCompactProductMatrixComparison n c e φ)
    (hsep : ∀ i j, c (e.symm (.inl i)) ≠ c (e.symm (.inr j)))
    (hrest : StrictMono (fun i : Fin q ↦ e.symm (.inr i)))
    (τ : CompactType A₁) (σ : CompactType A₂) (θ : CompactType A₀)
    (α : Fin n → ℂ)
    (F : ((Fin τ.dim → ℂ) ⊗[ℂ] (Fin σ.dim → ℂ)) →ₗ[ℂ] (Fin θ.dim → ℂ))
    (hF : Function.Bijective F)
    (hco : (TensorProduct.map F LinearMap.id).comp
      (transportedProductRationalTensor τ.action σ.action φ.symm.toBialgHom).coact = θ.action.coact.comp F)
    (v : Fin θ.dim → ℂ) (hv : OriginalNativeMatrixHighestVector c θ.action α v) :
    ∃ w : Fin σ.dim → ℂ,
      OriginalNativeMatrixHighestVector (c₂) σ.action (α ∘ e.symm ∘ Sum.inr) w := by
  let t := (LinearEquiv.ofBijective F hF).symm v
  have hFt : F t = v := (LinearEquiv.ofBijective F hF).apply_symm_apply v
  have ht : t ≠ 0 := fun hz ↦ hv.1 (hFt.symm.trans (hz ▸ F.map_zero))
  have hOp (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₂))
      (z : (Fin τ.dim → ℂ) ⊗[ℂ] (Fin σ.dim → ℂ)) :
      (letI := θ.action; coactComponent (tangentFunctional B₀
        (originalCompactProductTangentLift c e φ 0 D)) (F z)) =
      F (TensorProduct.map LinearMap.id (letI := σ.action; coactComponent (tangentFunctional _ D)) z) := by
    rw [rationalLinearMap_tangent (transportedProductRationalTensor τ.action σ.action φ.symm.toBialgHom)
      θ.action F hco]
    apply congrArg F
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      rw [transportedProductRationalTensor_tangent]
      change ((letI := τ.action; coactComponent (tangentFunctional _
          (coordinateTangentMap (originalCompactProductLeftCoordinate n c e φ)
            (originalCompactProductTangentLift c e φ 0 D))) x) ⊗ₜ[ℂ] y) +
        (x ⊗ₜ[ℂ] (letI := σ.action; coactComponent (tangentFunctional _
          (coordinateTangentMap (originalCompactProductRightCoordinate n c e φ)
            (originalCompactProductTangentLift c e φ 0 D))) y)) = _
      rw [originalCompactProductTangentLift_left c e φ 0 D,
        originalCompactProductTangentLift_right c e φ 0 D, rational_tangent_zero τ.action]
      simp only [LinearMap.zero_apply, TensorProduct.zero_tmul, zero_add,
        TensorProduct.map_tmul, LinearMap.id_apply]
  apply exists_spectator_native_highest_of_tensor_equations (c₂) σ.action
    (α ∘ e.symm ∘ Sum.inr) t ht
  · intro D β hD
    let γ : Fin n → ℂ := Sum.elim (fun _ : Fin p ↦ (0 : ℂ)) β ∘ e
    have hsum : (∑ i : Fin n, α i * γ i) = ∑ i : Fin q, (α ∘ e.symm ∘ Sum.inr) i * β i := by
      rw [← e.symm.sum_comp (fun i ↦ α i * γ i)]
      simp only [γ, Function.comp_apply, e.apply_symm_apply, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, zero_add]
    apply hF.1
    rw [F.map_smul, ← hOp D t, hFt]
    exact (hv.2.1 _ γ (originalCompactProductTangentLift_spectator_diagonal c e φ hφ hsep D β hD)).trans
      (congrArg (fun z : ℂ ↦ z • v) hsum)
  · intro D hD
    apply hF.1
    rw [F.map_zero, ← hOp D t, hFt]
    exact hv.2.2 _ (originalCompactProductTangentLift_spectator_upper c e φ hφ hsep hrest D hD)

end OriginalProductMatrices

section ActualOriginal

private local instance (m : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin m) ℝ) := isKilling_sp
private local instance (m : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin m) ℝ) :=
  isKilling_complexification

variable (n : ℕ) (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
  (C : BottomLayerCartan (originalNativeCompactWeightData n)
    (originalContentParabolic n μ hμ hc)) (a : ℝ) (ha : 0 < a)

local notation "c" => signedContent μ
local notation "p" => (contentLevelIndexSet c a).card
local notation "q" => (contentLevelIndexSet c (-a)).card
local notation "r" => (contentLocalComplementSet c a).card
local notation "Axes" => contentLocalProductAxes c a ha
local notation "A₀" => compactLeviCoordinateAlgebra n c
local notation "A₁" => compactLeviCoordinateAlgebra (p + q) (c ∘ (Axes).symm ∘ Sum.inl)
local notation "A₂" => compactLeviCoordinateAlgebra r (c ∘ (Axes).symm ∘ Sum.inr)
local notation "Φ" => contentLocalProductComplexHopfEquiv c a ha

set_option maxHeartbeats 1800000 in
/-- The spectator compact type is taken from the specified occurring
original compact Levi type. Its occurrence and its highest vector with
the precisely restricted original weight are both consequences. -/
theorem originalContentLocal_prescribed_spectator
    {G K U W V : Type} [Group G] [Group K]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup V] [Module ℂ V]
    (ε₁ : G →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
    (ε₂ : K →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
    (hε₁ : SeparatingPointFamily fun k ↦ (ε₁ k).ofConv)
    (hε₂ : SeparatingPointFamily fun l ↦ (ε₂ l).ofConv)
    (d₁ : RationalRepresentation A₁ U) (d₂ : RationalRepresentation A₂ W)
    (ρ : RationalRepresentation A₀ V)
    (E : letI := productRationalTensor d₁ d₂
      letI := corestrictRationalComodule (C := ℂ ⊗[ℝ] A₀) (D := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
        (Φ).toBialgHom.toCoalgHom ρ
      Hom ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (U ⊗[ℂ] W) V)
    (hE : Function.Bijective E)
    (θ : LeviCompactType (ℂ ⊗[ℝ] A₀)) (ξ : C.Weight)
    (hθ : C.IsLeviHighestWeight θ ξ) (hocc : θ.Occurs ρ) :
    ∃ (τ : CompactType A₁) (σ : CompactType A₂),
      IsRationalProductCompactType τ σ
        (corestrictCompactType (Φ).toBialgHom.toCoalgHom (Φ).injective
          ⟨θ.dim, θ.action, θ.simple⟩) ∧
      τ.Occurs d₁ ∧ σ.Occurs d₂ ∧
      (∃ F : ((Fin τ.dim → ℂ) ⊗[ℂ] (Fin σ.dim → ℂ)) →ₗ[ℂ] (Fin θ.dim → ℂ),
        Function.Bijective F ∧
        (TensorProduct.map F LinearMap.id).comp
          (transportedProductRationalTensor τ.action σ.action (Φ).symm.toBialgHom).coact =
            θ.action.coact.comp F) ∧
      ∃ w : Fin σ.dim → ℂ,
        OriginalNativeMatrixHighestVector (c ∘ (Axes).symm ∘ Sum.inr) σ.action
          (originalNativeCompactWeightCoordinates n ξ ∘ (Axes).symm ∘ Sum.inr) w := by
  let θc : CompactType A₀ := ⟨θ.dim, θ.action, θ.simple⟩
  obtain ⟨τ, σ, htype, F, hF, hco⟩ :=
    originalCompactType_product_decomposition (Φ) ε₁ ε₂ hε₁ hε₂ θc
  have hoc : θc.Occurs ρ := hocc
  obtain ⟨hτ, hσ⟩ := originalCompactType_product_factor_occurrences
    (Φ) ε₁ ε₂ hε₁ hε₂ θc τ σ htype d₁ d₂ ρ E hE hoc
  obtain ⟨v, hv⟩ := originalContentCartan_native_matrix_of_highest n μ hμ hc C θ ξ hθ
  have hs : ∀ (i : Fin (p + q)) (j : Fin r),
      c ((Axes).symm (.inl i)) ≠ c ((Axes).symm (.inr j)) := by
    intro i j he
    exact contentLocalProductAxes_abs_disjoint c a ha i j (congrArg abs he)
  obtain ⟨w, hw⟩ := originalCompactProduct_spectator_highest c (Axes) (Φ)
    (contentLocalProductComplexHopfEquiv_matrix c a ha) hs
    (contentLocalProductAxes_complement_mono c a ha) τ σ θc
    (originalNativeCompactWeightCoordinates n ξ) F hF hco v hv
  exact ⟨τ, σ, htype, hτ, hσ, ⟨F, hF, hco⟩, w, hw⟩

end ActualOriginal

end ClassicalFPP.SectionFour


