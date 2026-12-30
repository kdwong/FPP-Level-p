import ClassicalFPP.SectionFourCentralOrdinaryCartanCompact
import ClassicalFPP.SectionFourCentralOrdinaryCompactPair
import ClassicalFPP.SectionFourOriginalCompactStabilizer
import ClassicalFPP.SectionFourCentralLeviCartan
import ClassicalFPP.RationalJointCentralizer

/-! The rational adjoint action of the full common compact stabilizer. -/

noncomputable section

open CategoryTheory LieAlgebra TauCeti.Comodule TauCeti.GeneralLinear
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) (μ : Fin n → ℤ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_complexification

local notation "H" => coordinateHopfAlgebra ℝ (n + n)
local notation "K" => compactSymplecticCoordinateAlgebra n
local notation "O" => centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "L" => compactLeviCoordinateAlgebra n (signedContent μ)
local notation "T" => centralOriginalCommonCompactCoordinateAlgebra s hs μ
local notation "A" => ℂ ⊗[ℝ] K
local notation "B" => ℂ ⊗[ℝ] T
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ

/-- The original compact group restricts to the full common stabilizer. -/
def centralOriginalCommonCompactRestriction : K ⟶ T :=
  CommHopfAlgCat.quotientMapOfLe H
    ((le_sup_left : compactSymplecticHopfIdeal n ≤
      centralOriginalOrdinaryCompactHopfIdeal s hs).trans le_sup_left)

/-- Complexification of the original restriction to the common stabilizer. -/
def centralOriginalCommonComplexRestriction : A →ₐc[ℂ] B :=
  Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ)
    (centralOriginalCommonCompactRestriction s hs μ).hom

/-- The restriction factors through the full ordinary compact group. -/
theorem centralOriginalCommonOrdinary_comp :
    centralOriginalOrdinaryCompactRestriction s hs ≫
      centralOriginalCommonOrdinaryRestriction s hs μ =
    centralOriginalCommonCompactRestriction s hs μ := by
  exact CommHopfAlgCat.quotientMapOfLe_comp H
    (le_sup_left : compactSymplecticHopfIdeal n ≤
      centralOriginalOrdinaryCompactHopfIdeal s hs)
    (le_sup_left : centralOriginalOrdinaryCompactHopfIdeal s hs ≤
      centralOriginalCommonCompactHopfIdeal s hs μ)

/-- The restriction factors through the original compact Levi. -/
theorem centralOriginalCommonLevi_comp :
    compactLeviRestriction n (signedContent μ) ≫
      centralOriginalCommonLeviRestriction s hs μ =
    centralOriginalCommonCompactRestriction s hs μ := by
  exact CommHopfAlgCat.quotientMapOfLe_comp H
    (le_sup_left : compactSymplecticHopfIdeal n ≤
      compactLeviHopfIdeal n (signedContent μ))
    (le_sup_right : compactLeviHopfIdeal n (signedContent μ) ≤
      centralOriginalCommonCompactHopfIdeal s hs μ)

theorem centralOriginalCommonCompactRestriction_surjective :
    Function.Surjective (centralOriginalCommonCompactRestriction s hs μ).hom := by
  rw [← centralOriginalCommonOrdinary_comp]
  exact (centralOriginalCommonOrdinaryRestriction_surjective s hs μ).comp
    (centralOriginalOrdinaryCompactRestriction_surjective s hs)

theorem centralOriginalCommonComplexRestriction_surjective :
    Function.Surjective (centralOriginalCommonComplexRestriction s hs μ) := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul z x =>
    obtain ⟨y, rfl⟩ := centralOriginalCommonCompactRestriction_surjective s hs μ x
    exact ⟨z ⊗ₜ[ℝ] y, rfl⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩

/-- Complexified restriction through the ordinary compact stabilizer. -/
def centralOriginalCommonOrdinaryComplexRestriction :
    (ℂ ⊗[ℝ] O) →ₐc[ℂ] B :=
  Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ)
    (centralOriginalCommonOrdinaryRestriction s hs μ).hom

/-- Complexified restriction through the original compact Levi. -/
def centralOriginalCommonLeviComplexRestriction :
    (ℂ ⊗[ℝ] L) →ₐc[ℂ] B :=
  Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ)
    (centralOriginalCommonLeviRestriction s hs μ).hom

theorem centralOriginalCommonOrdinaryComplex_comp :
    (centralOriginalCommonOrdinaryComplexRestriction s hs μ).comp
      (centralOriginalOrdinaryComplexRestriction s hs) =
    centralOriginalCommonComplexRestriction s hs μ := by
  apply BialgHom.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z a =>
    exact congrArg (fun b : T ↦ z ⊗ₜ[ℝ] b)
      (congrArg (fun f : K ⟶ T ↦ f.hom a)
        (centralOriginalCommonOrdinary_comp s hs μ))
  | add x y hx hy => simp only [map_add, hx, hy]

theorem centralOriginalCommonLeviComplex_comp :
    (centralOriginalCommonLeviComplexRestriction s hs μ).comp
      (compactLeviComplexRestriction n (signedContent μ)) =
    centralOriginalCommonComplexRestriction s hs μ := by
  apply BialgHom.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z a =>
    exact congrArg (fun b : T ↦ z ⊗ₜ[ℝ] b)
      (congrArg (fun f : K ⟶ T ↦ f.hom a)
        (centralOriginalCommonLevi_comp s hs μ))
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The original Lie algebra with the full compact stabilizer of both grading elements. -/
abbrev centralOriginalCommonAmbientPair : GKCoordinates B g :=
  coordinateRestrictedPair (originalSymplecticCartanPair n).pairCoordinates
    (centralOriginalCommonComplexRestriction s hs μ)

private theorem common_corestrict_comp_of_eq
    {C D E W : Type*}
    [CommRing C] [HopfAlgebra ℂ C] [CommRing D] [HopfAlgebra ℂ D]
    [CommRing E] [HopfAlgebra ℂ E] [AddCommGroup W] [Module ℂ W]
    (d : TauCeti.Comodule ℂ C W) (f : C →ₐc[ℂ] D) (r : D →ₐc[ℂ] E)
    (q : C →ₐc[ℂ] E) (h : r.comp f = q) :
    corestrictRationalComodule r.toCoalgHom
        (corestrictRationalComodule f.toCoalgHom d) =
      corestrictRationalComodule q.toCoalgHom d := by
  have hc : corestrictRationalComodule r.toCoalgHom
        (corestrictRationalComodule f.toCoalgHom d) =
      corestrictRationalComodule (r.comp f).toCoalgHom d := by
    apply TauCeti.Comodule.ext
    letI := d
    exact (corestrictCoact_comp f.toCoalgHom r.toCoalgHom).symm
  exact hc.trans (congrArg
    (fun q : C →ₐc[ℂ] E ↦ corestrictRationalComodule q.toCoalgHom d) h)

/-- The common compact subgroup fixes the real split grading. -/
theorem centralOriginalCommonAdjoint_fixes_split :
    (centralOriginalCommonAmbientPair s hs μ).adjoint.coact
      (centralRegularComplexSplit s hs) =
    centralRegularComplexSplit s hs ⊗ₜ[ℂ] (1 : B) := by
  have he := common_corestrict_comp_of_eq (compactOriginalAdjoint n)
    (centralOriginalOrdinaryComplexRestriction s hs)
    (centralOriginalCommonOrdinaryComplexRestriction s hs μ)
    (centralOriginalCommonComplexRestriction s hs μ)
    (centralOriginalCommonOrdinaryComplex_comp s hs μ)
  have h := centralOriginalOrdinaryAdjoint_fixes_split s hs
  change (corestrictRationalComodule
    (centralOriginalOrdinaryComplexRestriction s hs).toCoalgHom
      (compactOriginalAdjoint n)).coact (centralRegularComplexSplit s hs) = _ at h
  change (corestrictRationalComodule
    (centralOriginalCommonComplexRestriction s hs μ).toCoalgHom
      (compactOriginalAdjoint n)).coact (centralRegularComplexSplit s hs) = _
  rw [← he]
  change (corestrictRationalComodule
    (centralOriginalCommonOrdinaryComplexRestriction s hs μ).toCoalgHom
      (corestrictRationalComodule
        (centralOriginalOrdinaryComplexRestriction s hs).toCoalgHom
        (compactOriginalAdjoint n))).coact
          (centralRegularComplexSplit s hs) = _
  change TensorProduct.map LinearMap.id
      (centralOriginalCommonOrdinaryComplexRestriction s hs μ).toAlgHom.toLinearMap
      ((corestrictRationalComodule
        (centralOriginalOrdinaryComplexRestriction s hs).toCoalgHom
        (compactOriginalAdjoint n)).coact (centralRegularComplexSplit s hs)) = _
  rw [h]
  simp only [TensorProduct.map_tmul, LinearMap.id_apply]
  change centralRegularComplexSplit s hs ⊗ₜ[ℂ]
      (centralOriginalCommonOrdinaryComplexRestriction s hs μ).toAlgHom 1 = _
  rw [map_one]

/-- The common compact subgroup fixes the original compact content grading. -/
theorem centralOriginalCommonAdjoint_fixes_grading :
    (centralOriginalCommonAmbientPair s hs μ).adjoint.coact
      (originalNativeParameterElement n (fun i ↦ signedContent μ i)) =
    originalNativeParameterElement n (fun i ↦ signedContent μ i) ⊗ₜ[ℂ] (1 : B) := by
  have he := common_corestrict_comp_of_eq (compactOriginalAdjoint n)
    (compactLeviComplexRestriction n (signedContent μ))
    (centralOriginalCommonLeviComplexRestriction s hs μ)
    (centralOriginalCommonComplexRestriction s hs μ)
    (centralOriginalCommonLeviComplex_comp s hs μ)
  have h := originalCompactLeviAdjoint_fixes_grading n (signedContent μ)
  change (corestrictRationalComodule
    (compactLeviComplexRestriction n (signedContent μ)).toCoalgHom
      (compactOriginalAdjoint n)).coact
        (originalNativeParameterElement n (signedContent μ)) = _ at h
  change (corestrictRationalComodule
    (centralOriginalCommonComplexRestriction s hs μ).toCoalgHom
      (compactOriginalAdjoint n)).coact
        (originalNativeParameterElement n (signedContent μ)) = _
  rw [← he]
  change (corestrictRationalComodule
    (centralOriginalCommonLeviComplexRestriction s hs μ).toCoalgHom
      (corestrictRationalComodule
        (compactLeviComplexRestriction n (signedContent μ)).toCoalgHom
        (compactOriginalAdjoint n))).coact
          (originalNativeParameterElement n (signedContent μ)) = _
  change TensorProduct.map LinearMap.id
      (centralOriginalCommonLeviComplexRestriction s hs μ).toAlgHom.toLinearMap
      ((corestrictRationalComodule
        (compactLeviComplexRestriction n (signedContent μ)).toCoalgHom
        (compactOriginalAdjoint n)).coact
          (originalNativeParameterElement n (signedContent μ))) = _
  rw [h]
  simp only [TensorProduct.map_tmul, LinearMap.id_apply]
  change originalNativeParameterElement n (signedContent μ) ⊗ₜ[ℂ]
      (centralOriginalCommonLeviComplexRestriction s hs μ).toAlgHom 1 = _
  rw [map_one]

/-- Both scheme-theoretic adjoint fixing ideals vanish on the full common
compact stabilizer. -/
theorem centralOriginalCommonVectorFixingIdeals_le_kernel :
    OrdinaryInduction.SRV.vectorFixingIdeal
        ((originalSymplecticCartanPair n).pairCoordinates.adjoint)
        (centralRegularComplexSplit s hs) ⊔
      OrdinaryInduction.SRV.vectorFixingIdeal
        ((originalSymplecticCartanPair n).pairCoordinates.adjoint)
        (originalNativeParameterElement n (signedContent μ)) ≤
    RingHom.ker (centralOriginalCommonComplexRestriction s hs μ).toAlgHom.toRingHom := by
  apply sup_le
  · change originalAdjointStabilizerIdeal n (centralRegularComplexSplit s hs) ≤ _
    apply (originalAdjointStabilizerIdeal_le_ker_iff n
      (centralRegularComplexSplit s hs)
      (centralOriginalCommonComplexRestriction s hs μ).toAlgHom).mpr
    exact centralOriginalCommonAdjoint_fixes_split s hs μ
  · change originalAdjointStabilizerIdeal n
      (originalNativeParameterElement n (signedContent μ)) ≤ _
    apply (originalAdjointStabilizerIdeal_le_ker_iff n
      (originalNativeParameterElement n (signedContent μ))
      (centralOriginalCommonComplexRestriction s hs μ).toAlgHom).mpr
    exact centralOriginalCommonAdjoint_fixes_grading s hs μ

/-- Restriction of the original adjoint joint module to the full common stabilizer. -/
def centralOriginalCommonCompactPairRestriction :
    GKCoordinates.CompactRestriction
      (originalSymplecticCartanPair n).pairCoordinates
      (centralOriginalCommonAmbientPair s hs μ) :=
  coordinatePairRestriction (originalSymplecticCartanPair n).pairCoordinates
    (centralOriginalCommonComplexRestriction s hs μ)

instance (priority := 100) centralCommonAmbientPresentation :
    (centralOriginalCommonAmbientPair s hs μ).Presentation := by
  letI : Algebra.FiniteType ℂ B :=
    Algebra.FiniteType.of_surjective (centralOriginalCommonComplexRestriction s hs μ).toAlgHom
      (centralOriginalCommonComplexRestriction_surjective s hs μ)
  exact ABPTV.compactRestrictionPresentation
    (P := originalSymplecticCartanPair n) (centralOriginalCommonCompactPairRestriction s hs μ)
    (centralOriginalCommonComplexRestriction_surjective s hs μ)
    ((splitCompactRealization n).real_quotient_reductive
      (centralOriginalCommonCompactRestriction s hs μ).hom
      (centralOriginalCommonComplexRestriction_surjective s hs μ))

abbrev centralOriginalCommonAdjointModule :
    Representations (centralOriginalCommonAmbientPair s hs μ) :=
  Representations.restrictCompact (centralOriginalCommonCompactPairRestriction s hs μ)
    (Representations.adjointModule
      (originalSymplecticCartanPair n).pairCoordinates
      (originalSymplecticCartanPair n).preservesBracket
      (originalSymplecticCartanPair n).adjoint_differential)

/-- The restricted rational adjoint action preserves the Lie bracket. -/
theorem centralOriginalCommonAdjoint_preservesBracket :
    EnvelopingCoaction.PreservesBracket
      (centralOriginalCommonAmbientPair s hs μ).adjoint :=
  ABPTV.compactRestriction_bracket (P := originalSymplecticCartanPair n)
    (centralOriginalCommonCompactPairRestriction s hs μ)

end ClassicalFPP.SectionFour
