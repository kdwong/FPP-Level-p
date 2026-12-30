import ClassicalFPP.SectionFiveQuaternionicQuotientHighestCoefficient
import ClassicalFPP.SectionFiveQuaternionicCartanKernel
import ClassicalFPP.SectionFiveQuaternionicOrdinaryHomMultiplicity

/-! The highest coefficient of every nonzero actual quaternionic Frobenius map. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 900000


namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
  quaternionicResidualOrdinarySymmetricCoefficient
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

private theorem restrictedHom_atPoint
    {Aalg Balg Usrc Wout : Type}
    [CommRing Aalg] [HopfAlgebra ℂ Aalg] [CommRing Balg] [HopfAlgebra ℂ Balg]
    [AddCommGroup Usrc] [Module ℂ Usrc] [AddCommGroup Wout] [Module ℂ Wout]
    (r : Aalg →ₐc[ℂ] Balg) (c : TauCeti.Comodule ℂ Aalg Usrc)
    (e : TauCeti.Comodule ℂ Balg Wout) :
    letI := corestrictRationalComodule r.toCoalgHom c
    letI := e
    ∀ (f : Hom ℂ Balg Usrc Wout) (p : Balg →ₐ[ℂ] ℂ) (u : Usrc),
      f (atPoint (p.comp r.toAlgHom) c u) = atPoint p e (f u) := by
  letI := corestrictRationalComodule r.toCoalgHom c
  letI := e
  intro f p u
  exact (congrArg f (SectionFour.pairCoordinate_corestrict_atPoint r c p u)).symm.trans
    (atPoint_natural p f.toLinearMap f.map_coact u).symm

variable (n m : ℕ) (η : CompactType (quaternionicCompactCoordinateAlgebra (n + 1)))
local notation "s" => n + 1
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "D" => originalQuaternionicCompactWeightData (s + m) s
local notation "A₀" => quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m (quaternionicResidualRegularParameters s)
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m (quaternionicResidualRegularParameters s)
local notation "r" => (quaternionicLieCentralizerRestriction (s + m) s H).hom
local notation "Z" μ => quaternionicResidualOrdinarySymmetricCoefficient s m μ
local notation "g" => LieAlgebra.Symplectic.sp (Fin s) ℂ
local notation "h" => minusculeCartan (I := Fin s)
local notation "V" => (Fin η.dim → ℂ)

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) := isKilling_complexification
private local instance : IsKilling ℂ (P).k := originalQuaternionicCompact_isKilling (s + m) s
private local instance : AddCommGroup (P).k := inferInstance
private local instance : Module ℂ (P).k := inferInstance
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m (quaternionicResidualRegularParameters s)).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m (quaternionicResidualRegularParameters s)
private local instance actualFibreCoefficientComodule :
    TauCeti.Comodule ℂ (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra s) V := η.action
private local instance actualFibreCoefficientLieRing : LieRingModule g V :=
  LieRingModule.compLieHom V ((lieAction V).comp (quaternionicCompactDefiningLieEquiv s).symm.toLieHom)
private local instance actualFibreCoefficientLieModule : LieModule ℂ g V :=
  LieModule.compLieHom V ((lieAction V).comp (quaternionicCompactDefiningLieEquiv s).symm.toLieHom)

attribute [local irreducible] TauCeti.GeneralLinear.coordinateHopfAlgebra

private theorem highestCoefficient_from_torus
    (μ : Weight s) (v : V)
    (hv : IsHighestWeightVector h (minusculePositiveAlgebra n)
      (minusculeRowWeight (fun i ↦ (μ i : ℂ))) v)
    {Usrc Wout : Type*} [AddCommGroup Usrc] [Module ℂ Usrc]
    [AddCommGroup Wout] [Module ℂ Wout]
    (E : Usrc ≃ₗ[ℂ] V) (f : Usrc →ₗ[ℂ] Wout)
    (hsurj : Function.Surjective (f.comp E.symm.toLinearMap))
    (hpoint : ∀ z : Fin s → ℂˣ, ∀ u : V,
      (f.comp E.symm.toLinearMap) u = 0 →
      (f.comp E.symm.toLinearMap) (atPoint (quaternionicCompactDiagonalPoint s z) η.action u) = 0)
    (hfv : (f.comp E.symm.toLinearMap) v ≠ 0) :
    ∃ p : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ, p.IsSymm ∧
      (∀ u : V, u ≠ 0 → 0 < (p u u).re) ∧
      (∀ X : g, ∀ u w : V,
        p (quaternionicCompactMatrixAction s η.action X u) w =
          p u (quaternionicCompactMatrixAction s η.action (compactSymplecticAdjoint X) w)) ∧
      ∃ l : Wout →ₗ[ℂ] ℂ, ∀ u : Usrc, l (f u) = p v (E u) := by
  let F := f.comp E.symm.toLinearMap
  have hker (i : Fin s) (u : V) (hu : F u = 0) :
      F (quaternionicCompactMatrixAction s η.action (minusculeDiagonal (Pi.single i 1)).val u) = 0 :=
    quaternionicCompact_cartan_kernel_stable (W := Wout) s η.action F hpoint i u hu
  obtain ⟨p, hs, hp, ha, l, hl⟩ :=
    originalCompactType_highest_coefficient_descends (W := Wout) n η μ v hv F hsurj hker hfv
  refine ⟨p, hs, hp, ha, l, fun u ↦ ?_⟩
  simpa only [F, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply] using hl (E u)

/-- The original nonzero Frobenius map has the actual highest Hermitian
coefficient after the established trivial-factor identification. -/
theorem quaternionicResidualOrdinaryHom_highest_coefficient
    (δ : CompactType A₀) (μ : Weight s)
    (hδ : (D).IsHighestWeight δ (originalQuaternionicRowWeight (s + m) s (fun _ ↦ 0) μ))
    (E : (Fin δ.dim → ℂ) ≃ₗ[ℂ] V)
    (hE : ∀ (k : A →ₐ[ℂ] ℂ) (u : Fin δ.dim → ℂ),
      E (atPoint k δ.action u) =
        atPoint (k.comp (productCoordinateInr (quaternionicCompactCoordinateAlgebra (s + m))
          (quaternionicCompactCoordinateAlgebra s)).toAlgHom) η.action (E u))
    (v : V) (hv : IsHighestWeightVector h (minusculePositiveAlgebra n)
      (minusculeRowWeight (fun i ↦ (μ i : ℂ))) v)
    : letI := corestrictRationalComodule (r).toCoalgHom δ.action
      letI := (Z μ).coaction
      ∀ (f : Hom ℂ B (Fin δ.dim → ℂ) (Z μ).V), f ≠ 0 →
    ∃ p : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ, p.IsSymm ∧
      (∀ u : V, u ≠ 0 → 0 < (p u u).re) ∧
      (∀ X : g, ∀ u w : V,
        p (quaternionicCompactMatrixAction s η.action X u) w =
          p u (quaternionicCompactMatrixAction s η.action (compactSymplecticAdjoint X) w)) ∧
      ∃ l : (Z μ).V →ₗ[ℂ] ℂ, ∀ u : Fin δ.dim → ℂ, l (f.toLinearMap u) = p v (E u) := by
  letI := corestrictRationalComodule (r).toCoalgHom δ.action
  letI := (Z μ).coaction
  intro f hf
  let F : V →ₗ[ℂ] (Z μ).V := f.toLinearMap.comp E.symm.toLinearMap
  have hsurj : Function.Surjective F :=
    (quaternionicResidualOrdinarySymmetricCoefficient_hom_surjective s m μ
      (corestrictRationalComodule (r).toCoalgHom δ.action) f hf).comp E.symm.surjective
  let pB := fun z : Fin s → ℂˣ ↦ quaternionicResidualOrdinaryDiagonalPoint s m z (fun _ ↦ 1)
  have hfpoint (q : B →ₐ[ℂ] ℂ) (x : Fin δ.dim → ℂ) :
      f (atPoint (q.comp (r).toAlgHom) δ.action x) =
        atPoint q (Z μ).coaction (f x) :=
    restrictedHom_atPoint (Aalg := A) (Balg := B)
      (Usrc := Fin δ.dim → ℂ) (Wout := (Z μ).V) (r) δ.action (Z μ).coaction f q x
  have he (z : Fin s → ℂˣ) (x : Fin δ.dim → ℂ) :
      E (atPoint ((pB z).comp (r).toAlgHom) δ.action x) =
        atPoint (quaternionicCompactDiagonalPoint s z) η.action (E x) := by
    rw [hE, quaternionicResidualOrdinaryDiagonalPoint_right]
  have hpoint (z : Fin s → ℂˣ) (u : V) :
      F (atPoint (quaternionicCompactDiagonalPoint s z) η.action u) =
        atPoint (pB z) (Z μ).coaction (F u) := by
    have hx := he z (E.symm u)
    rw [LinearEquiv.apply_symm_apply] at hx
    have hi : E.symm (atPoint (quaternionicCompactDiagonalPoint s z) η.action u) =
        atPoint ((pB z).comp (r).toAlgHom) δ.action (E.symm u) := by
      apply E.injective
      rw [LinearEquiv.apply_symm_apply]
      exact hx.symm
    change f (E.symm (atPoint (quaternionicCompactDiagonalPoint s z) η.action u)) = _
    exact (congrArg f hi).trans (hfpoint (pB z) (E.symm u))
  have hβ : v ∈ quaternionicCompactDiagonalWeightSpace s η.action (fun i ↦ (μ i : ℤ)) := by
    have hv' : IsHighestWeightVector h (minusculePositiveAlgebra n)
        (minusculeRowWeight (fun i ↦ ((μ i : ℤ) : ℂ))) v := by
      simpa only [Int.cast_natCast] using hv
    rw [originalCompactType_highest_torusSpace_eq_span n η (fun i ↦ (μ i : ℤ)) v hv']
    exact Submodule.subset_span (Set.mem_singleton v)
  have hu : E.symm v ∈ quaternionicResidualOrdinarySourceWeightSpace s m δ (fun i ↦ (μ i : ℤ)) := by
    apply (quaternionicResidualOrdinarySourceWeightSpace_mem_iff s m δ η E hE _ _).mpr
    simpa only [LinearEquiv.apply_symm_apply] using hβ
  have hu0 : E.symm v ≠ 0 := fun hz ↦ hv.1 (E.symm.injective (hz.trans E.symm.map_zero.symm))
  have hFv : F v ≠ 0 := quaternionicResidualOrdinaryHom_detects_highest s m δ μ hδ
    (E.symm v) hu hu0 f hf
  exact highestCoefficient_from_torus n η μ v hv E f.toLinearMap hsurj
    (fun z u hu ↦ (hpoint z u).trans
      ((congrArg (atPoint (pB z) (Z μ).coaction) hu).trans
        (atPoint (pB z) (Z μ).coaction).map_zero)) hFv

end ClassicalFPP.SectionFive
