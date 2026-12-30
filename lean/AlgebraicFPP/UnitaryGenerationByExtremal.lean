import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryTensorForGrade
import AlgebraicFPP.CompactGradedGeneration
import AlgebraicFPP.UnitaryNormalizedEmbedding
import AlgebraicFPP.UnitaryInducedRealization
import AlgebraicFPP.UnitaryInflatedVector
import AlgebraicFPP.UnitaryAngularFunctional

/-! Generation in normalized cohomological induction by an extremal operator. -/
noncomputable section
open TauCeti.Comodule CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1790000
set_option maxRecDepth 5210
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations UnitarySection
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q
variable [FiniteDimensional ℂ g]
open UnitaryPieri RationalCoinduction
local notation "Res" => P.compactRestrictionFunctor
local notation "U𝔤" => UniversalEnvelopingAlgebra ℂ g
local notation:max "E₀" m:arg => envelopingPBWPair P R.preservesBracket R.separates R.adjoint_differential m
local notation:max "j₀" m:arg => envelopingPBWEmbedding P R.preservesBracket R.separates R.adjoint_differential m
local notation:max "c₀" W:arg => inducingEvaluation (P := Q.ambientPair) (Q := Q.parabolicPair) Q.parabolic W Q.ambientPairPresentation.preservesBracket

/-- Nonvanishing after evaluation on the angular line, before taking
relative cohomology. -/
def ActsOnAngular (s : Fin d.length → Bool)
    (Z : Representations.{0} Q.leviPair) (a : U𝔤) : Prop :=
  ∀ (W : Representations.{0} Q.parabolicPair) (e : Z.V ≃ₗ[ℂ] W.V),
    (∀ X v, W.action X (e v) =
      e (Z.action (Q.projection X) v + LinearMap.trace ℂ Q.radical (Q.radicalAction X) • v)) →
    ∀ w : (Q.stage.coinduction.obj W).V, (c₀ W) w ≠ 0 →
      Q.AngularVector s Z.action (e.symm ((c₀ W) w)) →
      UniversalEnvelopingAlgebra.lift ℂ (Q.stage.coinduction.obj W).action a w ≠ 0

/-- For a principal series, a nonvanishing extremal operator of the
prescribed weight difference carries the first compact isotypic
component to generators for the second one in middle degree. -/
theorem generates_of_extremal (hc : C.HasStandardCompactTypes) (hp : 0 < p) (hq : 0 < q)
    (hd : d.IsValid) (s t : Fin d.length → Bool)
    (Z : Representations.{0} Q.leviPair) (hZ : Q.IsPrincipalSeries Z)
    (m : ℕ) (w : (E₀ m).V)
    (hw : w ≠ 0 → RowExtremal (C.topAction (E₀ m))
      (d.orient s).lowestWeight.top (d.orient t).lowestWeight.top w)
    (hw' : w ≠ 0 → RowExtremal (C.bottomAction (E₀ m))
      (d.orient s).lowestWeight.bottom (d.orient t).lowestWeight.bottom w)
    (hact : Q.ActsOnAngular s Z ((j₀ m) w)) :
    let τ := F.compactType (d.orient s).lowestWeight (d.orient_valid hd s).2.2.2.2.2.2
    let σ := F.compactType (d.orient t).lowestWeight (d.orient_valid hd t).2.2.2.2.2.2
    τ.Generates σ (Q.induceBlock Z) := by
  let τ := F.compactType (d.orient s).lowestWeight (d.orient_valid hd s).2.2.2.2.2.2
  let σ := F.compactType (d.orient t).lowestWeight (d.orient_valid hd t).2.2.2.2.2.2
  let L := Q.withOrientations s
  let N := Q.withOrientations t
  let W := Q.inflateBlock.obj Z
  have hW : L.IsNormalizedInflation Z W := Q.inflateBlock_spec Z
  have hz := L.principal_height (d.orient_valid hd s) Z (Q.principal_withOrientations s Z hZ)
  obtain ⟨a,ha,hs⟩ := L.inflated_height Z W hz hW
  let b₀ := fun i ↦ (blockHeight d i : ℂ)
  obtain ⟨u,hu,_,he⟩ := Q.exterior_grade d.inductionDegree a.tangent ha
  obtain ⟨v,hv,hv₀⟩ := L.restricted_grade hc (d.orient_valid hd s) a.tangent ha
  obtain ⟨v',hv',_⟩ := N.restricted_grade hc (d.orient_valid hd t) a.tangent ha
  letI := envelopingPBWPair_finite P R.preservesBracket R.separates R.adjoint_differential m
  obtain ⟨b,hb⟩ := Q.tensor_for_grade hc hp hq (d.orient_valid hd s).2.2.2.2.2.2
    (d.orient_valid hd t).2.2.2.2.2.2 (E₀ m) hw hw' a.tangent ha
  have h₁ := (d.orient s).lowest_diagonal_identity (d.orient_valid hd s) b₀
  have h₂ := (d.orient t).lowest_diagonal_identity (d.orient_valid hd t) b₀
  have h₃ : (d.orient t).angularTrace 0 (diagonal b₀) =
      (d.orient s).angularTrace 0 (diagonal b₀) := Q.oriented_height hd s t Z hZ a.tangent ha
  rw [h₃] at h₂
  refine a.generates_of_contraction m W d.inductionDegree τ σ _ _ _ _ hs h₁ h₂
    (Q.height_tangent_central a.tangent ha) hu ?_ hv hv' b ?_
  · intro i hi
    obtain ⟨u',hu',h₀,_⟩ := Q.exterior_grade i a.tangent ha
    have h : i ≠ d.inductionDegree := by omega
    rw [h₀ h] at hu'
    exact hu'
  intro z hn hz' hdiag φ hφ
  obtain ⟨y,hy⟩ := hb v hv φ hφ
  refine ⟨y,?_⟩
  refine ne_of_eq_of_ne (congrArg (fun u : (E₀ m).V ↦
    UniversalEnvelopingAlgebra.lift ℂ (L.stage.coinduction.obj W).action ((j₀ m) u) z) hy) ?_
  obtain ⟨e,he',_⟩ := hW
  apply hact W e he' z hn
  apply L.angular_of_inflated_vector Z W e he' _ hz'
  intro T c ht
  rw [← (d.orient s).lowest_diagonal_identity (d.orient_valid hd s) c]
  exact hdiag T _ _ (he T c ht) (hv₀ T c ht)

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
