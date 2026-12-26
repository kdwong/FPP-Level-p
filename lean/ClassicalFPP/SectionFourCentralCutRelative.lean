import ClassicalFPP.RationalComoduleCorestrictionSubmodule
import ClassicalFPP.CorestrictionTensor
import ClassicalFPP.SectionFourCentralCutRelativeStages

/-! Compact coordinates and the canonical product at the central stage. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Matrix WithConv
open ClassicalFPP.RationalComodule
open scoped TensorProduct ClassicalFPP.SectionFour.OriginalCompactLeviRealPoints

set_option autoImplicit false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxRecDepth 4096
set_option maxHeartbeats 300000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)

local notation "d" => signedContent μ
local notation "c" => centralContentValue ∘ d
local notation "m" => centralContentIntermediateValue ∘ d
local notation "r" => (contentLevelIndexSet c 0).card
local notation "ν" => centralContentFactorWeight μ
local notation "e" => zeroFirstProductAxes c
local notation "k" => (nonzeroContentIndexSet c).card
local notation "S" => originalGradedLevi k (c ∘ (e).symm ∘ Sum.inr)
local notation "L" => originalGradedLevi n c
local notation "G" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "G₀" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ
local notation "E" => zeroFactorProductLieEquiv c
local notation "ιCartan" => LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi n c)

local notation "Aₑ" => compactLeviCoordinateAlgebra k (c ∘ (e).symm ∘ Sum.inr)
local notation "Bc" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c
local notation "coarseCoordinates" => compactLeviProductComplexHopfEquiv c (e)
  (fun i j hij ↦ zeroFirstProductAxes_abs_disjoint c i j (congrArg abs hij))

section ExteriorCompact

variable (a : ℕ) (dₑ : Fin a → ℝ)
local notation "Bₑ" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra a dₑ
local notation "Tₑ" => originalGradedLeviPair a dₑ
local notation "tₑ" => (Tₑ).inclusion.range

private theorem gradedLeviTangent_invariant
    (p : WithConv (Bₑ →ₐ[ℂ] ℂ)) (D : AlgebraicGroupLieAlgebra ℂ Bₑ) :
    atPoint p.ofConv (Tₑ).adjoint ((Tₑ).inclusion D) =
      (Tₑ).inclusion (conjugateTangent p D) :=
  PairCoordinates.subpair_inclusion_conjugateTangent
    («P» := originalCompactLeviAmbientPair a dₑ) (Q := Tₑ)
    (originalGradedLevi a dₑ).incl Subtype.val_injective (originalGradedLeviPair_inclusion a dₑ)
    (originalGradedLeviPair_adjoint a dₑ)
    ((originalCompactLeviAmbientPair a dₑ).inclusion_conjugateTangent
      (originalCompactLeviAdjoint_bracket a dₑ)
      (fun D X ↦ (LinearMap.congr_fun ((originalCompactLeviAdjointModule a dₑ).differential D) X).symm)
      (LieAlgebra.center_eq_bot (R := ℂ) («L» := ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin a) ℝ))) p D

private def gradedLeviTangentCoaction :
    letI := (Tₑ).adjoint
    TauCeti.Subcomodule ℂ Bₑ (originalGradedLevi a dₑ) :=
  subcomoduleOfAlgebraicPoints (compactLeviComplexAlgebraicPointsSeparate a dₑ)
    (Tₑ).adjoint (tₑ).toSubmodule (by
      rintro p _ ⟨D, rfl⟩
      exact ⟨conjugateTangent (toConv p) D, (gradedLeviTangent_invariant a dₑ (toConv p) D).symm⟩)

private def gradedLeviTangentPair : PairCoordinates Bₑ (tₑ) where
  inclusion := (Tₑ).inclusion.rangeRestrict
  adjoint := letI := (Tₑ).adjoint; (gradedLeviTangentCoaction a dₑ).instComodule

private theorem gradedLeviTangentPair_adjoint :
    ((tₑ).incl.toLinearMap.rTensor Bₑ).comp (gradedLeviTangentPair a dₑ).adjoint.coact =
      (Tₑ).adjoint.coact.comp (tₑ).incl.toLinearMap :=
  letI := (Tₑ).adjoint
  (TauCeti.Subcomodule.subtype (gradedLeviTangentCoaction a dₑ)).map_coact

end ExteriorCompact

section CanonicalProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

local notation "dₑ" => c ∘ (e).symm ∘ Sum.inr
local notation "Psp" => (originalSymplecticCartanPair r).pairCoordinates
local notation "Pₑ" => originalGradedLeviPair k dₑ
local notation "Asp" => compactSymplecticCoordinateAlgebra r
local notation "A₁" => compactLeviCoordinateAlgebra r (signedContent ν)

private theorem centralCut_tensor_separate {U V : Type}
    [CommRing U] [HopfAlgebra ℂ U] [CommRing V] [HopfAlgebra ℂ V]
    (hu : AlgebraicPointsSeparate U) (hv : AlgebraicPointsSeparate V) :
    AlgebraicPointsSeparate (U ⊗[ℂ] V) := by
  have he (f : U →ₐ[ℂ] ℂ) (t : V →ₐ[ℂ] ℂ) (z : U ⊗[ℂ] V) :
      f (LinearMap.tensorComponent t.toLinearMap z) =
        Algebra.TensorProduct.lift f t (fun _ _ ↦ Commute.all _ _) z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp [LinearMap.tensorComponent_tmul, mul_comm]
  intro x y h
  apply tensor_eq_of_algebraicPoints hv
  intro t
  apply hu
  intro f
  rw [he, he]
  exact h _

private theorem centralCut_product_separate (U V : Type)
    [CommRing U] [HopfAlgebra ℝ U] [CommRing V] [HopfAlgebra ℝ V]
    (hu : AlgebraicPointsSeparate (ℂ ⊗[ℝ] U)) (hv : AlgebraicPointsSeparate (ℂ ⊗[ℝ] V)) :
    AlgebraicPointsSeparate (ℂ ⊗[ℝ] (U ⊗[ℝ] V)) := by
  let t := productCoordinateTensorEquiv U V
  intro x y h
  apply t.symm.injective
  apply centralCut_tensor_separate hu hv
  intro f
  exact h (f.comp t.symm.toAlgHom)

def centralCut_coarseProduct_separate : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (Asp ⊗[ℝ] Aₑ)) :=
  centralCut_product_separate Asp Aₑ (compactCoordinateAlgebraicPointsSeparate r)
    (compactLeviComplexAlgebraicPointsSeparate k dₑ)

def centralCut_fineProduct_separate : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] Aₑ)) :=
  centralCut_product_separate A₁ Aₑ (compactLeviComplexAlgebraicPointsSeparate r (signedContent ν))
    (compactLeviComplexAlgebraicPointsSeparate k dₑ)

local notation "d₀" => c ∘ (e).symm ∘ Sum.inl
local notation "Az" => compactLeviCoordinateAlgebra r d₀
local notation "Kz" => originalGradedLeviPair r d₀
local notation "ZK" => zeroGradeCoordinateEquiv d₀ (zeroFirstProductAxes_zero_grading c)
local notation "ZL" => zeroGradeLieEquiv d₀ (zeroFirstProductAxes_zero_grading c)

private theorem centralCut_zeroProduct_separate :
    AlgebraicPointsSeparate (ℂ ⊗[ℝ] (Az ⊗[ℝ] Aₑ)) :=
  centralCut_product_separate Az Aₑ (compactLeviComplexAlgebraicPointsSeparate r d₀)
    (compactLeviComplexAlgebraicPointsSeparate k dₑ)

local notation "φz" => productCoordinateCongrLeft Az Aₑ (ZK)
local notation "jz" => firstProductLieEquiv («T» := S) (ZL)

private theorem centralCut_zeroPoint_inl (p : (ℂ ⊗[ℝ] (Asp ⊗[ℝ] Aₑ)) →ₐ[ℂ] ℂ) :
    (p.comp (φz).toBialgHom.toAlgHom).comp (productCoordinateInl Az Aₑ).toAlgHom =
      (p.comp (productCoordinateInl Asp Aₑ).toAlgHom).comp (ZK).toBialgHom.toAlgHom :=
  AlgHom.ext fun x ↦ congrArg p (DFunLike.congr_fun (productCoordinateCongrLeft_inl Az Aₑ (ZK)) x)

private theorem centralCut_zeroPoint_inr (p : (ℂ ⊗[ℝ] (Asp ⊗[ℝ] Aₑ)) →ₐ[ℂ] ℂ) :
    (p.comp (φz).toBialgHom.toAlgHom).comp (productCoordinateInr Az Aₑ).toAlgHom =
      p.comp (productCoordinateInr Asp Aₑ).toAlgHom :=
  AlgHom.ext fun x ↦ congrArg p (DFunLike.congr_fun (productCoordinateCongrLeft_inr Az Aₑ (ZK)) x)

local notation "Csp" => (ℂ ⊗[ℝ] (Asp ⊗[ℝ] Aₑ))
local notation "Cz" => (ℂ ⊗[ℝ] (Az ⊗[ℝ] Aₑ))
local notation "tz" => coordinateTangentMap (A := Cz) (B := Csp) (φz).toBialgHom

section FactorMaps

variable {U V W X Y : Type}
  [CommRing U] [HopfAlgebra ℂ U] [CommRing V] [HopfAlgebra ℂ V]
  [CommRing W] [HopfAlgebra ℂ W] [CommRing X] [HopfAlgebra ℂ X]
  [CommRing Y] [HopfAlgebra ℂ Y]
  (z : U →ₐc[ℂ] W) (φ : X →ₐc[ℂ] Y)
  (i : U →ₐc[ℂ] X) (j : V →ₐc[ℂ] X) (i' : W →ₐc[ℂ] Y) (j' : V →ₐc[ℂ] Y)

private theorem centralCut_tangent_factors
    (hi : ∀ x, φ (i x) = i' (z x)) (hj : ∀ y, φ (j y) = j' y)
    (D : AlgebraicGroupLieAlgebra ℂ Y) :
    coordinateTangentMap z (coordinateTangentMap i' D) =
        coordinateTangentMap i (coordinateTangentMap φ D) ∧
      coordinateTangentMap j' D = coordinateTangentMap j (coordinateTangentMap φ D) := by
  have hi' : φ.comp i = i'.comp z := DFunLike.ext _ _ hi
  have hj' : φ.comp j = j' := DFunLike.ext _ _ hj
  have hl := coordinateTangentMap_comp i φ
  have hr := coordinateTangentMap_comp j φ
  rw [hi', coordinateTangentMap_comp z i'] at hl
  rw [hj'] at hr
  exact ⟨LieHom.congr_fun hl D, LieHom.congr_fun hr D⟩

-- The two coordinate identities determine the corestricted tensor coaction.
private theorem centralCut_tensor_factors
    (hi : ∀ x, φ (i x) = i' (z x)) (hj : ∀ y, φ (j y) = j' y)
    {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (a : TauCeti.Comodule ℂ U M) (b : TauCeti.Comodule ℂ V N) :
    let src := corestrictRationalComodule φ.toCoalgHom
      (letI := corestrictRationalComodule i.toCoalgHom a
       letI := corestrictRationalComodule j.toCoalgHom b
       TauCeti.Comodule.tensor ℂ X M N)
    let tgt :=
      (letI := corestrictRationalComodule i'.toCoalgHom (corestrictRationalComodule z.toCoalgHom a)
       letI := corestrictRationalComodule j'.toCoalgHom b
       TauCeti.Comodule.tensor ℂ Y M N)
    tgt = src := by
  intro src tgt
  have hi' : φ.comp i = i'.comp z := DFunLike.ext _ _ hi
  have hj' : φ.comp j = j' := DFunLike.ext _ _ hj
  dsimp only [src, tgt]
  rw [corestrict_tensor_eq, corestrictRationalComodule_comp i φ a,
    corestrictRationalComodule_comp j φ b, corestrictRationalComodule_comp z i' a, hi', hj']

private theorem centralCut_coaction_id
    {V₀ : Type} [AddCommGroup V₀] [Module ℂ V₀]
    (a b : TauCeti.Comodule ℂ Y V₀) (h : a = b) :
    a.coact.comp LinearMap.id = (TensorProduct.map (LinearMap.id : Module.End ℂ V₀)
        (LinearMap.id : Module.End ℂ Y)).comp b.coact := by
  rw [TensorProduct.map_id, LinearMap.id_comp, LinearMap.comp_id, h]

end FactorMaps

section ChangeFirst

variable (A B D : Type) [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [CommRing D] [HopfAlgebra ℝ D]
  {𝔞 𝔟 𝔡 : Type} [LieRing 𝔞] [LieAlgebra ℂ 𝔞]
  [LieRing 𝔟] [LieAlgebra ℂ 𝔟] [LieRing 𝔡] [LieAlgebra ℂ 𝔡]
  (R : PairCoordinates (ℂ ⊗[ℝ] A) 𝔞) (F : PairCoordinates (ℂ ⊗[ℝ] B) 𝔟)
  (R' : PairCoordinates (ℂ ⊗[ℝ] D) 𝔡)
  (z : (ℂ ⊗[ℝ] A) ≃ₐc[ℂ] (ℂ ⊗[ℝ] D)) (u : 𝔡 ≃ₗ⁅ℂ⁆ 𝔞)

local notation "X₁" => (ℂ ⊗[ℝ] (A ⊗[ℝ] B))
local notation "X₂" => (ℂ ⊗[ℝ] (D ⊗[ℝ] B))
local notation "u₁" => firstProductLieEquiv («T» := 𝔟) u
local notation "R₁" => productPairCoordinates R F
local notation "R₂" => productPairCoordinates R' F

-- Work with an arbitrary equivalence having the two displayed restrictions.
-- The basis change on the product is instantiated only after the calculation.
private theorem centralCut_changeFirst_inclusion
    (changeMap : X₁ ≃ₐc[ℂ] X₂)
    (hl : ∀ x, changeMap (productCoordinateInl A B x) = productCoordinateInl D B (z x))
    (hr : ∀ y, changeMap (productCoordinateInr A B y) = productCoordinateInr D B y)
    (hi : ∀ t, u (R'.inclusion t) = R.inclusion
      (coordinateTangentMap (A := ℂ ⊗[ℝ] A) (B := ℂ ⊗[ℝ] D) z.toBialgHom t))
    (t : AlgebraicGroupLieAlgebra ℂ X₂) :
    (u₁) ((R₂).inclusion t) = (R₁).inclusion
      (coordinateTangentMap (A := X₁) (B := X₂) changeMap.toBialgHom t) := by
  have he := centralCut_tangent_factors (U := ℂ ⊗[ℝ] A) (V := ℂ ⊗[ℝ] B)
    (W := ℂ ⊗[ℝ] D) (X := X₁) (Y := X₂) z.toBialgHom changeMap.toBialgHom
    (productCoordinateInl A B) (productCoordinateInr A B)
    (productCoordinateInl D B) (productCoordinateInr D B) hl hr t
  apply Prod.ext
  · exact (hi (coordinateTangentMap (A := ℂ ⊗[ℝ] D) (B := X₂)
      (productCoordinateInl D B) t)).trans (congrArg R.inclusion he.1)
  · exact congrArg F.inclusion he.2

-- Pullback in the first factor commutes with the external tensor product.
private def centralCut_changeFirst_tensor
    (changeMap : X₁ ≃ₐc[ℂ] X₂)
    (hl : ∀ x, changeMap (productCoordinateInl A B x) = productCoordinateInl D B (z x))
    (hr : ∀ y, changeMap (productCoordinateInr A B y) = productCoordinateInr D B y)
    (hi : ∀ t, u (R'.inclusion t) = R.inclusion
      (coordinateTangentMap (A := ℂ ⊗[ℝ] A) (B := ℂ ⊗[ℝ] D) z.toBialgHom t))
    (ha : ∀ (p : (ℂ ⊗[ℝ] D) →ₐ[ℂ] ℂ) (x : 𝔡),
      u (atPoint p R'.adjoint x) = atPoint (p.comp z.toBialgHom.toAlgHom) R.adjoint (u x))
    (h₁ : AlgebraicPointsSeparate X₁) (h₂ : AlgebraicPointsSeparate X₂)
    (hD : AlgebraicPointsSeparate (ℂ ⊗[ℝ] D))
    (hi' : ∀ t, (u₁) ((R₂).inclusion t) = (R₁).inclusion
      (coordinateTangentMap (A := X₁) (B := X₂) changeMap.toBialgHom t))
    (ha' : ∀ (p : X₂ →ₐ[ℂ] ℂ) (x : 𝔡 × 𝔟),
      (u₁) (atPoint p (R₂).adjoint x) =
        atPoint (p.comp changeMap.toAlgEquiv.toAlgHom) (R₁).adjoint ((u₁) x))
    (M : GKModule.{0} R) (N : GKModule.{0} F) :
    (pairCoordinateEquivalenceOfIso (B := X₁) (C := X₂) R₁ R₂ h₂ (changeMap) (u₁) hi' ha').functor.obj
        (productPairTensor R F h₁ M N) ≅
      productPairTensor R' F h₂ (pairCoordinateTransport (B := ℂ ⊗[ℝ] A) (C := ℂ ⊗[ℝ] D)
        R R' z.toBialgHom u.toLieHom hi ha hD M) N := by
  let M' := pairCoordinateTransport (B := ℂ ⊗[ℝ] A) (C := ℂ ⊗[ℝ] D)
    R R' z.toBialgHom u.toLieHom hi ha hD M
  refine GKModule.isoOfLinearEquiv (LinearEquiv.refl ℂ (M.V ⊗[ℂ] N.V)) ⟨?_, ?_⟩
  · intro x
    let l : Module.End ℂ (M.V ⊗[ℂ] N.V) := (productPairTensor R F h₁ M N).action ((u₁) x)
    let t : Module.End ℂ (M.V ⊗[ℂ] N.V) := (productPairTensor R' F h₂ M' N).action x
    have he : l = t := by
      apply TensorProduct.ext'
      intro v w
      rfl
    exact LinearMap.congr_fun he
  · have hc := centralCut_tensor_factors (U := ℂ ⊗[ℝ] A) (V := ℂ ⊗[ℝ] B)
      (W := ℂ ⊗[ℝ] D) (X := X₁) (Y := X₂) z.toBialgHom changeMap.toBialgHom
      (productCoordinateInl A B) (productCoordinateInr A B)
      (productCoordinateInl D B) (productCoordinateInr D B) hl hr
      (M := M.V) (N := N.V) M.coaction N.coaction
    let c₁ : TauCeti.Comodule ℂ X₂ (M.V ⊗[ℂ] N.V) :=
      (productPairTensor R' F h₂ M' N).coaction
    let c₂ := corestrictRationalComodule («C» := X₁) («D» := X₂) (U := M.V ⊗[ℂ] N.V)
      changeMap.toBialgHom.toCoalgHom (productPairTensor R F h₁ M N).coaction
    have hco := centralCut_coaction_id (Y := X₂) (V₀ := M.V ⊗[ℂ] N.V) c₁ c₂ hc
    exact hco

end ChangeFirst

private theorem centralCut_zero_inl (x : ℂ ⊗[ℝ] Az) :
    (φz) (productCoordinateInl Az Aₑ x) = productCoordinateInl Asp Aₑ ((ZK) x) :=
  DFunLike.congr_fun (productCoordinateCongrLeft_inl Az Aₑ (ZK)) x

private theorem centralCut_zero_inr (y : ℂ ⊗[ℝ] Aₑ) :
    (φz) (productCoordinateInr Az Aₑ y) = productCoordinateInr Asp Aₑ y :=
  DFunLike.congr_fun (productCoordinateCongrLeft_inr Az Aₑ (ZK)) y

private theorem centralCut_zeroProduct_inclusion (D : AlgebraicGroupLieAlgebra ℂ Csp) :
    (jz) ((productPairCoordinates Psp Pₑ).inclusion D) =
      (productPairCoordinates Kz Pₑ).inclusion ((tz) D) :=
  centralCut_changeFirst_inclusion Az Aₑ Asp (Kz) (Pₑ) (Psp) (ZK) (ZL)
    (φz) (centralCut_zero_inl μ) (centralCut_zero_inr μ)
    (zeroGradePair_inclusion d₀ (zeroFirstProductAxes_zero_grading c)) D

private theorem centralCut_zeroProduct_adjoint (p : Csp →ₐ[ℂ] ℂ) (x : G₀ × S) :
    (jz) (atPoint p (productPairCoordinates Psp Pₑ).adjoint x) =
      atPoint (p.comp (φz).toBialgHom.toAlgHom) (productPairCoordinates Kz Pₑ).adjoint ((jz) x) := by
  refine (congrArg (jz) (product_adjoint_atPoint Psp Pₑ p x)).trans
    (Eq.trans ?_ (product_adjoint_atPoint Kz Pₑ (p.comp (φz).toBialgHom.toAlgHom) ((jz) x)).symm)
  apply Prod.ext
  · exact (zeroGradePair_adjoint d₀ (zeroFirstProductAxes_zero_grading c)
      (p.comp (productCoordinateInl Asp Aₑ).toAlgHom) x.1).trans
      (congrArg (fun t : (ℂ ⊗[ℝ] Az) →ₐ[ℂ] ℂ ↦ atPoint t (Kz).adjoint ((ZL) x.1))
        (centralCut_zeroPoint_inl μ p).symm)
  · exact congrArg (fun t : (ℂ ⊗[ℝ] Aₑ) →ₐ[ℂ] ℂ ↦ atPoint t (Pₑ).adjoint x.2)
      (centralCut_zeroPoint_inr μ p).symm

def centralCut_zeroProductEquivalence :
    GKModule.{0} (productPairCoordinates Kz Pₑ) ≌ GKModule.{0} (productPairCoordinates Psp Pₑ) :=
  pairCoordinateEquivalenceOfIso _ _ (centralCut_coarseProduct_separate μ) (φz) (jz)
    (centralCut_zeroProduct_inclusion μ) (centralCut_zeroProduct_adjoint μ)

/-- Transport through the zero-grade identification commutes with
adjoining the exterior tensor factor. -/
def centralCut_zeroProductTensorIso (N : GKModule.{0} Pₑ) (M : GKModule.{0} Kz) :
    (centralCut_zeroProductEquivalence μ).functor.obj
      (productPairTensor Kz Pₑ (centralCut_zeroProduct_separate μ) M N) ≅
      productPairTensor Psp Pₑ (centralCut_coarseProduct_separate μ) (zeroGradeModule d₀
        (zeroFirstProductAxes_zero_grading c) M) N :=
  centralCut_changeFirst_tensor Az Aₑ Asp (Kz) (Pₑ) (Psp) (ZK) (ZL)
    (φz) (centralCut_zero_inl μ) (centralCut_zero_inr μ)
    (zeroGradePair_inclusion d₀ (zeroFirstProductAxes_zero_grading c))
    (zeroGradePair_adjoint d₀ (zeroFirstProductAxes_zero_grading c))
    (centralCut_zeroProduct_separate μ) (centralCut_coarseProduct_separate μ)
    (compactCoordinateAlgebraicPointsSeparate r)
    (centralCut_zeroProduct_inclusion μ) (centralCut_zeroProduct_adjoint μ) M N

variable (h₀ : signedContent (centralContentFactorWeight μ) ≠ 0)
local notation "Q₀" => originalContentParabolic r ν (centralContentFactorWeight_antitone μ hμ) h₀
local notation "T₁" => (Q₀).ambientPair
local notation "hP" => (originalSymplecticCartanPair r).preservesBracket
local notation "hQ" => (Q₀).ambient_preservesBracket
local notation "hE" => originalGradedLevi_preservesBracket k dₑ

variable (hc : centralContentValue ∘ signedContent μ ≠ (0 : Fin n → ℝ))
local notation "Rc" => (centralContentIntermediateNestedData μ hμ hc).relative
local notation "Pc" => originalGradedLeviPair n c
local notation "Pce" => productPairCoordinates Psp Pₑ
local notation "Pfe" => productPairCoordinates T₁ Pₑ
local notation "rc" => productPairCoordinates_restrictFirst Psp Pₑ (Q₀).compactPairRestriction
local notation "φc" => (coarseCoordinates).trans (productCoordinateCongrLeft Az Aₑ (ZK))

-- Change just the labels on the two factors of a coordinate equivalence.
local notation "Cm" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n m

section Relabel
variable {a b : ℕ} {u u' : Fin a → ℝ} {v v' : Fin b → ℝ}

private def centralCut_relabel (hu : u = u') (hv : v = v')
    (ψ : Cm ≃ₐc[ℂ] (ℂ ⊗[ℝ] (compactLeviCoordinateAlgebra a u ⊗[ℝ] compactLeviCoordinateAlgebra b v))) :
    Cm ≃ₐc[ℂ] (ℂ ⊗[ℝ] (compactLeviCoordinateAlgebra a u' ⊗[ℝ] compactLeviCoordinateAlgebra b v')) := by
  subst u'
  subst v'
  exact ψ

private theorem centralCut_relabel_factors (hu : u = u') (hv : v = v')
    (ψ : Cm ≃ₐc[ℂ] (ℂ ⊗[ℝ] (compactLeviCoordinateAlgebra a u ⊗[ℝ] compactLeviCoordinateAlgebra b v))) :
    let i := productCoordinateInl (compactLeviCoordinateAlgebra a u) (compactLeviCoordinateAlgebra b v)
    let j := productCoordinateInr (compactLeviCoordinateAlgebra a u) (compactLeviCoordinateAlgebra b v)
    let t := (centralCut_relabel μ hu hv ψ).toBialgHom
    t.comp (castIntermediateCompactMap μ hu (ψ.symm.toBialgHom.comp i)) =
      productCoordinateInl (compactLeviCoordinateAlgebra a u') (compactLeviCoordinateAlgebra b v') ∧
    t.comp (castIntermediateCompactMap μ hv (ψ.symm.toBialgHom.comp j)) =
      productCoordinateInr (compactLeviCoordinateAlgebra a u') (compactLeviCoordinateAlgebra b v') := by
  subst u'
  subst v'
  intro i j t
  exact ⟨DFunLike.ext _ _ (fun x ↦ ψ.apply_symm_apply (i x)),
    DFunLike.ext _ _ (fun x ↦ ψ.apply_symm_apply (j x))⟩

end Relabel

def centralCut_fineAmbientCoordinate :
    (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n m) ≃ₐc[ℂ] (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] Aₑ)) :=
  centralCut_relabel μ (centralContentIntermediate_central μ hμ)
    (centralContentIntermediate_exterior μ)
    (compactLeviProductComplexHopfEquiv m (e) (centralIntermediateCompact_separation μ))

local notation "φm" => centralCut_fineAmbientCoordinate μ hμ

-- Precomposition by a change of the first coordinate does not alter
-- the second restriction, independently of the target algebra.
private theorem centralCut_lift_change_first (U V Y : Type)
    [CommRing U] [HopfAlgebra ℝ U] [CommRing V] [HopfAlgebra ℝ V]
    [CommRing Y] [HopfAlgebra ℝ Y] {Z : Type} [CommRing Z] [HopfAlgebra ℂ Z]
    (z : (ℂ ⊗[ℝ] U) ≃ₐc[ℂ] (ℂ ⊗[ℝ] Y))
    (p : (ℂ ⊗[ℝ] Y) →ₐc[ℂ] Z) (s : (ℂ ⊗[ℝ] V) →ₐc[ℂ] Z) :
    (productCoordinateLift Y V p s).comp (productCoordinateCongrLeft U V (A₀ := Y) z).toBialgHom =
      productCoordinateLift U V (p.comp z.toBialgHom) s := by
  let ρ := productCoordinateLift Y V p s
  let φ := (productCoordinateCongrLeft U V (A₀ := Y) z).toBialgHom
  have hl : (ρ.comp φ).comp (productCoordinateInl U V) = p.comp z.toBialgHom := by
    dsimp only [ρ, φ]
    rw [BialgHom.comp_assoc, productCoordinateCongrLeft_inl, ← BialgHom.comp_assoc,
      productCoordinateLift_inl]
  have hr : (ρ.comp φ).comp (productCoordinateInr U V) = s := by
    dsimp only [ρ, φ]
    rw [BialgHom.comp_assoc, productCoordinateCongrLeft_inr, productCoordinateLift_inr]
  exact productCoordinateLift_of_factors U V (ρ.comp φ) (p.comp z.toBialgHom) s
    (fun x ↦ DFunLike.congr_fun hl x) (fun y ↦ DFunLike.congr_fun hr y)

-- A map out of the product is determined by its two factor maps.
private theorem centralCut_product_square (U V W Y : Type)
    [CommRing U] [HopfAlgebra ℝ U] [CommRing V] [HopfAlgebra ℝ V]
    [CommRing W] [HopfAlgebra ℝ W] [CommRing Y] [HopfAlgebra ℝ Y]
    {D D' : Type} [CommRing D] [HopfAlgebra ℂ D] [CommRing D'] [HopfAlgebra ℂ D']
    (α : D ≃ₐc[ℂ] (ℂ ⊗[ℝ] (U ⊗[ℝ] V))) (β : D' ≃ₐc[ℂ] (ℂ ⊗[ℝ] (W ⊗[ℝ] V)))
    (z : (ℂ ⊗[ℝ] U) ≃ₐc[ℂ] (ℂ ⊗[ℝ] Y)) (q : (ℂ ⊗[ℝ] Y) →ₐc[ℂ] (ℂ ⊗[ℝ] W))
    (f : D →ₐc[ℂ] D') (l : (ℂ ⊗[ℝ] W) →ₐc[ℂ] D') (j : (ℂ ⊗[ℝ] V) →ₐc[ℂ] D')
    (hf : f.comp α.symm.toBialgHom =
      productCoordinateLift U V (B := D') (l.comp (q.comp z.toBialgHom)) j)
    (hlj : β.toBialgHom.comp l = productCoordinateInl W V ∧
      β.toBialgHom.comp j = productCoordinateInr W V) :
    β.toBialgHom.comp f =
      (productCoordinateLift Y V (B := ℂ ⊗[ℝ] (W ⊗[ℝ] V))
        ((productCoordinateInl W V).comp q) (productCoordinateInr W V)).comp
        (α.trans (productCoordinateCongrLeft U V (A₀ := Y) z)).toBialgHom := by
  let p := (productCoordinateInl W V).comp q
  let s := productCoordinateInr W V
  let t := l.comp (q.comp z.toBialgHom)
  have hleft : β.toBialgHom.comp (f.comp α.symm.toBialgHom) =
      productCoordinateLift U V (B := ℂ ⊗[ℝ] (W ⊗[ℝ] V)) (p.comp z.toBialgHom) s := by
    rw [hf]
    apply productCoordinateLift_of_factors U V (D := ℂ ⊗[ℝ] (W ⊗[ℝ] V))
    · intro x
      exact (congrArg β (DFunLike.congr_fun (productCoordinateLift_inl U V t j) x)).trans
        (DFunLike.congr_fun hlj.1 (q (z x)))
    · intro y
      exact (congrArg β (DFunLike.congr_fun (productCoordinateLift_inr U V t j) y)).trans
        (DFunLike.congr_fun hlj.2 y)
  have hright := centralCut_lift_change_first U V Y (Z := ℂ ⊗[ℝ] (W ⊗[ℝ] V)) z p s
  apply DFunLike.ext
  intro x
  exact (congrArg (fun y ↦ β (f y)) (α.symm_apply_apply x).symm).trans
    (DFunLike.congr_fun (hleft.trans hright.symm) (α x))

private theorem centralCut_compactSquare_coordinates :
    (φm).toBialgHom.comp (Rc).compact.coordinate = (rc).coordinate.comp (φc).toBialgHom :=
  centralCut_product_square Az Aₑ A₁ Asp (D := Bc) (D' := Cm) (coarseCoordinates) (φm) (ZK)
    (compactLeviComplexRestriction r (signedContent ν)) (Rc).compact.coordinate
    (centralContentIntermediate_fineCompactMap μ hμ) (centralContentIntermediate_exteriorCompactMap μ)
    (centralContentIntermediate_compactRestriction_product μ hμ hc)
    (centralCut_relabel_factors μ (centralContentIntermediate_central μ hμ)
      (centralContentIntermediate_exterior μ)
      (compactLeviProductComplexHopfEquiv m (e) (centralIntermediateCompact_separation μ)))

private theorem centralCut_tangent_trans {A B C : Type}
    [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [CommRing C] [HopfAlgebra ℂ C]
    (z : A ≃ₐc[ℂ] B) (φ : B ≃ₐc[ℂ] C)
    (t : AlgebraicGroupLieAlgebra ℂ C) :
    coordinateTangentMap (z.trans φ).toBialgHom t =
      coordinateTangentMap z.toBialgHom (coordinateTangentMap φ.toBialgHom t) :=
  LieHom.congr_fun (coordinateTangentMap_comp z.toBialgHom φ.toBialgHom) t

private theorem centralCut_coarseTransport_inclusion (t : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] (Asp ⊗[ℝ] Aₑ))) :
    (E) ((Pce).inclusion t) =
      (Pc).inclusion (coordinateTangentMap (A := Bc) (B := Csp) (φc).toBialgHom t) := by
  rw [centralCut_tangent_trans (A := Bc) (B := Cz) (C := Csp) (coarseCoordinates) (φz) t]
  exact (congrArg (contentLeviProductLieJoin c (e)) (centralCut_zeroProduct_inclusion μ t)).trans
    (originalGradedLevi_product_inclusion c (e)
      (fun i j hij ↦ zeroFirstProductAxes_abs_disjoint c i j (congrArg abs hij)) ((tz) t))

private theorem centralCut_coarseTransport_adjoint
    (p : (ℂ ⊗[ℝ] (Asp ⊗[ℝ] Aₑ)) →ₐ[ℂ] ℂ) (x : G₀ × S) :
    (E) (atPoint p (Pce).adjoint x) = atPoint (p.comp (φc).toAlgEquiv.toAlgHom) (Pc).adjoint ((E) x) :=
  (congrArg (contentLeviProductLieJoin c (e)) (centralCut_zeroProduct_adjoint μ p x)).trans
    (originalGradedLevi_product_adjoint_atPoint c (e)
      (fun i j hij ↦ zeroFirstProductAxes_abs_disjoint c i j (congrArg abs hij))
      (toConv (p.comp (φz).toAlgEquiv.toAlgHom)) ((jz) x))

local notation "hci" => centralCut_coarseTransport_inclusion μ
local notation "hca" => centralCut_coarseTransport_adjoint μ
local notation "hmCoord" => centralCut_compactSquare_coordinates μ hμ h₀ hc
local notation "hmi" => compactSquare_transport_inclusion Pc Pce (φc).toBialgHom (E).toLieHom hci
  (Rc).compact (rc) (φm).toBialgHom hmCoord
local notation "hma" => compactSquare_transport_adjoint Pc Pce (φc).toBialgHom (E).toLieHom hca
  (Rc).compact (rc) (φm).toBialgHom hmCoord

def centralCut_fineAmbientEquivalence : GKModule.{0} (Rc).ambientPair ≌ GKModule.{0} Pfe :=
  pairCoordinateEquivalenceOfIso _ _ (centralCut_fineProduct_separate μ) φm E hmi hma

theorem centralCut_fineAmbientTransport_inclusion
    (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] Aₑ))) :
    (E) ((Pfe).inclusion D) = (Rc).ambientPair.inclusion
      (coordinateTangentMap (A := Cm) (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] Aₑ)) (φm).toBialgHom D) :=
  hmi D

theorem centralCut_fineAmbientTransport_adjoint
    (p : (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] Aₑ)) →ₐ[ℂ] ℂ) (x : G₀ × S) :
    (E) (atPoint p (Pfe).adjoint x) =
      atPoint (p.comp (φm).toAlgEquiv.toAlgHom) (Rc).ambientPair.adjoint ((E) x) :=
  hma p x

def centralCut_coarseSymplecticProductEquivalence : GKModule.{0} Pc ≌ GKModule.{0} Pce :=
  pairCoordinateEquivalenceOfIso _ _ (centralCut_coarseProduct_separate μ) φc E hci hca

/-- The actual relative Zuckerman functor is the canonical product
Zuckerman functor under the original compact and Lie identifications. -/
def centralCut_relativeDerivedTransport (q : ℕ) :
    GKModule.zuckermanDerived (originalGradedLevi_preservesBracket n c) (Rc).ambient_bracket
        (Rc).compact.coordinate.toCoalgHom.toLinearMap q ⋙
      (centralCut_coarseSymplecticProductEquivalence μ).functor ≅
    (centralCut_fineAmbientEquivalence μ hμ h₀ hc).functor ⋙ GKModule.zuckermanDerived
      (productPairCoordinates_preservesBracket Psp Pₑ hP hE)
      (productPairCoordinates_preservesBracket T₁ Pₑ hQ hE) (rc).coordinate.toCoalgHom.toLinearMap q := by
  refine GKModule.zuckermanDerivedIsoOfPairEquivalences (Rc).compact (rc)
    (centralCut_coarseSymplecticProductEquivalence μ) (centralCut_fineAmbientEquivalence μ hμ h₀ hc)
    ?_ (originalGradedLevi_preservesBracket n c) (Rc).ambient_bracket
    (productPairCoordinates_preservesBracket Psp Pₑ hP hE)
    (productPairCoordinates_preservesBracket T₁ Pₑ hQ hE) q
  exact pairTransportCompactSquare Pc Pce (φc).toBialgHom (E).toLieHom hci hca
    (centralCut_coarseProduct_separate μ) (Rc).compact (rc) (φm).toBialgHom hmCoord
    (centralCut_fineProduct_separate μ) hmi hma

/-- The derived Zuckerman comparison on the intrinsic central pair and
the actual unchanged exterior pair, in every degree. -/
def centralCut_derivedZuckermanProduct
    (C : GKModule.{0} T₁) (N : GKModule.{0} Pₑ) (hN : HasFiniteMultiplicities N.coaction)
    (q : ℕ) :
    productPairTensor Psp Pₑ (centralCut_coarseProduct_separate μ)
      ((GKModule.zuckermanDerived hP hQ (Q₀).restriction.toCoalgHom.toLinearMap q).obj C) N ≅
    (GKModule.zuckermanDerived (productPairCoordinates_preservesBracket Psp Pₑ hP hE)
      (productPairCoordinates_preservesBracket T₁ Pₑ hQ hE)
      (productPairCoordinates_restrictFirst Psp Pₑ (Q₀).compactPairRestriction).coordinate.toCoalgHom.toLinearMap q).obj
        (productPairTensor T₁ Pₑ (centralCut_fineProduct_separate μ) C N) := by
  let K := gradedLeviTangentPair k dₑ
  let i := (Pₑ).inclusion.range.incl
  let ε := compactLeviRealPointHom k dₑ
  let hc := continuous_compactLeviRealPointHom_evaluation k dₑ
  let hsep := compactLeviRealPointHom_separating k dₑ
  let J := CompactHecke.compactIntegral ε hc
  exact GKModule.zuckermanDerivedProductCompactIsoObj Pₑ (Q₀).compactPairRestriction
    K i rfl (gradedLeviTangentPair_adjoint k dₑ) (centralCut_coarseProduct_separate μ)
    Subtype.val_injective (Pₑ).inclusion.surjective_rangeRestrict
    (compactCoordinateAlgebraicPointsSeparate r) (compactLeviComplexAlgebraicPointsSeparate r (signedContent ν))
    (compactLeviComplexAlgebraicPointsSeparate k dₑ) (centralCut_fineProduct_separate μ)
    (CompactHecke.isLinearlyReductive_of_compactPoints ε hc hsep)
    J (CompactHecke.compactIntegral_isLeftIntegral ε hc hsep) (CompactHecke.compactIntegral_one ε hc)
    hP hQ (productPairCoordinates_preservesBracket Psp Pₑ hP hE)
    (productPairCoordinates_preservesBracket T₁ Pₑ hQ hE)
    (productPairCoordinates_differential_of_factors Psp Pₑ (originalSymplecticCartanPair r).adjoint_differential
      (originalGradedLevi_adjoint_differential k dₑ))
    (productPairCoordinates_differential_of_factors T₁ Pₑ (Q₀).ambient_adjoint_differential
      (originalGradedLevi_adjoint_differential k dₑ)) N hN C q

end CanonicalProduct

end ClassicalFPP.SectionFour
