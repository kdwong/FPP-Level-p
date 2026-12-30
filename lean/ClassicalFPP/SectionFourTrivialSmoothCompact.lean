import ClassicalFPP.SectionFourTrivialCompactPicture
import ClassicalFPP.SectionFourLemma47SplitPointSeparation
import ClassicalFPP.SectionFourOriginalCompactRationality

/-! The compact realization of the enlarged standard family on real points. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme WithConv Representation LieAlgebra
open ClassicalFPP.RationalComodule Langlands.AlgebraicGeometry Langlands.RealCoveringGroups
open scoped TensorProduct Manifold ContDiff CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6900000
set_option synthInstance.maxHeartbeats 50000

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n : ℕ} (c : Fin n → ℝ)
local notation "A₀" => compactSymplecticCoordinateAlgebra n
local notation "O" => lemma47SplitCompactCoordinate c
local notation "X" => Spec (CommRingCat.of A₀)
local notation "K" => points ℝ X ℝ
local notation "C" => WithConv (O →ₐ[ℝ] ℝ)
local notation "ε" => CompactRealPoints.pointHom A₀
local notation "P₀" => originalSymplecticCartanPair n

private local instance compactSmooth (k : ℕ) :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℝ (compactSymplecticCoordinateAlgebra k)))) :=
  (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr (compactOriginalRealCoordinate_smooth k))

private local instance : Smooth (X ↘ Spec (.of ℝ)) := compactSmooth n
private local instance : TopologicalSpace K := realPointsTopology X
private local instance : ChartedSpace (Fin (realPointsDimension X) → ℝ) K := realPointsChartedSpace X
local notation "I" => 𝓘(ℝ, Fin (realPointsDimension X) → ℝ)

/-- Inclusion of the real compact split stabilizer into the original
maximal compact subgroup. -/
def lemma47SplitCompactRealInclusion : C →* K :=
  (Spec.mapMulEquiv (R := ℝ) (S := A₀) (T := ℝ)).toMonoidHom.comp
    (BialgHom.mapDomain (lemma47SplitCompactRestriction c).hom)

theorem lemma47SplitCompactRealInclusion_injective :
    Function.Injective (lemma47SplitCompactRealInclusion c) := by
  intro k l h
  let E := Spec.mapMulEquiv (R := ℝ) (S := A₀) (T := ℝ)
  change E (BialgHom.mapDomain (lemma47SplitCompactRestriction c).hom k) =
    E (BialgHom.mapDomain (lemma47SplitCompactRestriction c).hom l) at h
  have hcomp := E.injective h
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  intro a
  obtain ⟨x, rfl⟩ := lemma47SplitCompactRestriction_surjective c a
  exact congrArg (fun p : WithConv (A₀ →ₐ[ℝ] ℝ) ↦ p.ofConv x) hcomp

private theorem compactRealPoint_restriction_evaluation
    {A B : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
    (f : A →ₐc[ℝ] B) (k : WithConv (B →ₐ[ℝ] ℝ)) :
    (CompactRealPoints.pointHom A
      (Spec.mapMulEquiv (R := ℝ) (S := A) (T := ℝ) (BialgHom.mapDomain f k))).ofConv =
      (complexPointHom B k).ofConv.comp
        (Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) f).toAlgHom := by
  rw [CompactRealPoints.pointHom_apply, MulEquiv.symm_apply_apply, complexPointHom_apply]
  apply Algebra.TensorProduct.ext_ring
  apply AlgHom.ext
  intro a
  rfl

theorem lemma47SplitCompactRealInclusion_evaluation (k : C) :
    (ε (lemma47SplitCompactRealInclusion c k)).ofConv =
      (complexPointHom O k).ofConv.comp (lemma47SplitCompactComplexRestriction c).toAlgHom :=
  compactRealPoint_restriction_evaluation (lemma47SplitCompactRestriction c).hom k

section Enlarged

variable {m R j b : ℕ}
local notation "J₀" => Lemma47SplitBlock R j b
local notation "I₀" => @lemma47SplitBlockAxes R j b
variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
  (d : Lemma47SplitBlock R j b → ℝ) (hd : ∀ i, 0 < d i) (he : Function.Injective d)

local notation "w" => lemma47SplitAxis I₀ e d
local notation "N" => lemma47SplitNormalizedData (n := n) w
local notation "χ" t => lemma47SplitDeterminantParameters (n := n) w d t
local notation "G" => lemma47SplitCompactCoordinate w
local notation "i₀" => lemma47SplitCompactRealInclusion w

attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

include hd he in
/-- Evaluation on compact translates identifies the full enlarged
normalized standard module on the actual real compact subgroup with
the smooth locally finite compact realization. -/
theorem lemma47Split_exists_real_smoothCompactEquiv
    (Z : Representations (lemma47SplitLeviPair (n := n) w)) (t : J₀ → ℂ) :
    let S := ((N).parameterFunctor (χ t) (P₀).preservesBracket).obj Z
    let π : Representation ℂ K S.V := (pointRepresentation S.coaction).comp ε
    let σ := (pointRepresentation Z.coaction).comp (complexPointHom G)
    let W := smoothLocallyFinitePart I (coind (i₀) σ)
    let E : S.V →ₗ[ℂ] Z.V := (N).parameterEvaluation (P₀).preservesBracket (χ t) Z
    ∃ F : π.IntertwiningMap W.toRepresentation, Function.Bijective F ∧
      ∀ (x : S.V) (k : K), (F x).val.val k = E (π k x) := by
  intro S π σ W E
  have hε : SeparatingPointFamily fun k ↦ (ε k).ofConv := by
    intro x y h
    apply compactOriginalRealPoints_separating n
    intro p
    let k := Spec.mapMulEquiv (R := ℝ) (S := A₀) (T := ℝ) (toConv p)
    simpa only [k, CompactRealPoints.pointHom_apply, MulEquiv.symm_apply_apply] using h k
  have hη : SeparatingPointFamily fun k ↦ (complexPointHom G k).ofConv := by
    intro x y h
    exact lemma47SplitCompactRealPoints_separating (m := m) (R := R) (j := j) (b := b)
      e d hd he x y (fun p ↦ h (toConv p))
  refine ((N).exists_parameterSmoothCompactComparison
    (P₀).preservesBracket (χ t) Z I (i₀) ε (complexPointHom G)
    (lemma47SplitCompactRealInclusion_evaluation w) hε hη
    (CompactRealPoints.contMDiff_evaluation A₀) (by rfl)
    (fun _ _ _ c ↦ lemma47SplitParameterEvaluation_bijective w (χ t) Z c)).elim fun F hF ↦ ?_
  exact ⟨F, ⟨hF.1, hF.2.2 (fun _ _ _ ρ hV hρ ↦
    compactOriginal_exists_comodule_of_smoothFinite n I ρ hV hρ)⟩, hF.2.1⟩

end Enlarged
end ClassicalFPP.SectionFour
