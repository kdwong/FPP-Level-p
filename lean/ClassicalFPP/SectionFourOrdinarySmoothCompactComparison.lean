import ClassicalFPP.SectionFourOriginalCompactRationality
import ClassicalFPP.SectionFourMovingSignEvaluation
import ClassicalFPP.OrdinaryOuterCompactTangent
import ClassicalFPP.OrdinaryCompactSmoothComparison
import ClassicalFPP.SectionFourOrdinaryCompactPointInclusion
import ClassicalFPP.SectionFourOrdinaryDiagonalCompactSeparation

/-! Compact comparison for the ordinary inducing datum in the central normal form. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme WithConv Representation LieAlgebra
open ClassicalFPP.RationalComodule
open Langlands.AlgebraicGeometry Langlands.RealCoveringGroups
open scoped TensorProduct Manifold ContDiff CategoryTheory.MonObj

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n s j b : ℕ} (hs : 2 * s ≤ n) (hpos : 0 < s)
    (weight : Fin n → ℤ) (hweight : Antitone weight) (hlen : 2 * s + j + b = n)
    (hform : ∀ i, weight i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "G" => centralOriginalCartanGeometry (n := n) s hs hpos weight hweight hlen hform
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "TC" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs weight
local notation "Areal" => compactSymplecticCoordinateAlgebra n
local notation "X" => Spec (CommRingCat.of Areal)
local notation "K" => points ℝ X ℝ
local notation "ε" => CompactRealPoints.pointHom Areal
local notation "P₀" => originalSymplecticCartanPair n

private local instance compactSmooth :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℝ Areal))) :=
  (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr (compactOriginalRealCoordinate_smooth n))

private local instance : Smooth (X ↘ Spec (.of ℝ)) := compactSmooth (n := n)
private local instance : TopologicalSpace K := realPointsTopology X
private local instance : ChartedSpace (Fin (realPointsDimension X) → ℝ) K := realPointsChartedSpace X
local notation "chartK" => 𝓘(ℝ, Fin (realPointsDimension X) → ℝ)

local notation "Oreal" => centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "C₀" => WithConv (Oreal →ₐ[ℝ] ℝ)
local notation "i₀" => centralOrdinaryCompactRealInclusion hs
local notation "ξ" => complexPointHom Oreal

private theorem exists_bijective_of_surjective_under {U V F : Type} [FunLike F U V]
    {p : F → Prop} {q : Prop} (hq : q)
    (h : ∃ f : F, Function.Injective f ∧ p f ∧ (q → Function.Surjective f)) :
    ∃ f : F, Function.Bijective f ∧ p f := by
  obtain ⟨f, hi, hf, hs⟩ := h
  exact ⟨f, ⟨hi, hs hq⟩, hf⟩

/-- Evaluation on compact translates identifies ordinary induction for the
prescribed central datum with its smooth locally finite compact sections. -/
theorem centralOrdinary_exists_smoothCompactEquiv
    (J : OrdinaryInduction.SRV.InductionGeometry (G) (O) (TC))
    (hJ : (centralOriginalInductionGeometry s hs hpos weight hweight hlen hform).SameCompactRestrictions J)
    (Z : GKModule.{0} J.leviPair) (ν : Module.Dual ℂ (G).splitSpace) :
    let N : OrdinaryInduction.NormalizedData (P₀).pairCoordinates J.leviPair := J.data.outer
    let χ : PairCharacter N.parabolicData.parabolicPair := J.data.outerSplit.character ν
    let S := ((N.parameterFunctor χ (P₀).preservesBracket).obj Z)
    let π : Representation ℂ K S.V := (pointRepresentation S.coaction).comp ε
    let σ : Representation ℂ C₀ Z.V := (pointRepresentation Z.coaction).comp ξ
    let W := smoothLocallyFinitePart chartK (coind i₀ σ)
    ∃ F : π.IntertwiningMap W.toRepresentation, Function.Bijective F ∧
      ∀ x k, (F x).val.val k = N.parameterEvaluation (P₀).preservesBracket χ Z (π k x) := by
  intro N χ S π σ W
  have hcoord : N.parabolicData.compact.coordinate = centralOriginalOrdinaryComplexRestriction s hs :=
    hJ.2.2.1
  have hcompat (c : C₀) :
      (ε (i₀ c)).ofConv = (ξ c).ofConv.comp N.parabolicData.compact.coordinate.toAlgHom := by
    rw [hcoord]
    exact centralOrdinaryCompactRealInclusion_evaluation hs c
  have hε : SeparatingPointFamily fun k ↦ (ε k).ofConv := by
    intro a b h
    apply compactOriginalRealPoints_separating n
    intro p
    let k := Spec.mapMulEquiv (R := ℝ) (S := Areal) (T := ℝ) (toConv p)
    simpa only [k, CompactRealPoints.pointHom_apply, MulEquiv.symm_apply_apply] using h k
  have hξ : SeparatingPointFamily fun c ↦ (ξ c).ofConv := by
    intro a b h
    apply centralOrdinaryCompactRealPoints_separating s hs
    intro p
    exact h (toConv p)
  have hspan : N.parabolicData.parabolic.toSubmodule ⊔ (P₀).k.toSubmodule = ⊤ :=
    centralOrdinaryParabolic_tangent_sum hs hpos weight hweight hlen hform J
  have hinter (Y : N.parabolicData.parabolic) (hY : Y.val ∈ (P₀).k) :
      Y ∈ N.parabolicData.parabolicPair.inclusion.range :=
    J.outer_tangent_intersection Y hY
  have hF (V : Type) [AddCommGroup V] [Module ℂ V]
      (d : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] Areal) V) :
      Function.Bijective (N.parameterEvaluationCompactHom (P₀).preservesBracket χ Z d) :=
    (P₀).ordinaryParameterEvaluation_bijective J.leviPair N
      (compactCoordinateAlgebraicPointsSeparate n) hspan hinter χ Z d
  have hχ : (χ.value : O) = 1 := J.data.outerSplit.compact_trivial ν
  have hSmooth (a : ℂ ⊗[ℝ] Areal) : ContMDiff chartK 𝓘(ℝ, ℂ) ∞ (fun k ↦ (ε k).ofConv a) :=
    CompactRealPoints.contMDiff_evaluation Areal a
  have hRat (V : Type) [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ K V) (hV : Module.Finite ℂ V)
      (hρ : IsSmoothFiniteRepresentation (I := chartK) hV ρ) :
      ∃ d : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] Areal) V, (pointRepresentation d).comp ε = ρ :=
    compactOriginal_exists_comodule_of_smoothFinite n chartK ρ hV hρ
  refine exists_bijective_of_surjective_under hRat ?_
  set_option backward.isDefEq.respectTransparency true in
    exact OrdinaryInduction.NormalizedData.exists_parameterSmoothCompactComparison
      (P := (P₀).pairCoordinates) (L := J.leviPair) N (P₀).preservesBracket χ Z
      (K₀ := K) (C := C₀) (E := Fin (realPointsDimension X) → ℝ) (H := Fin (realPointsDimension X) → ℝ)
      chartK i₀ ε ξ hcompat hε hξ hSmooth hχ hF

end ClassicalFPP.SectionFour
