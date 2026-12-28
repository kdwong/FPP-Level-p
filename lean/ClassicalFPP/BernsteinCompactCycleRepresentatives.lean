import ClassicalFPP.BernsteinCompactShapiro
import ClassicalFPP.HomologyComparisonCycles
import ClassicalFPP.RelativePairCoinvariantCycles

noncomputable section

open CategoryTheory Opposite TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule

namespace ClassicalFPP.PairHecke

set_option allowUnsafeReducibility true in
attribute [local irreducible] bernsteinFunctor
  LieCochain.relativePairCoinvariantResolutionComparison

universe u

variable {C B ι κ g : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ] [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation] (r : GKCoordinates.CompactRestriction P Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (hC : AlgebraicPointsSeparate C) (hfull : Function.Surjective P.inclusion)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : C))
  (T : Representations.{u} P) [FiniteDimensional ℂ T.V] [EnoughProjectives (Representations.{u} Q)]
  (X : Representations.{u} Q) (R : ProjectiveResolution X) (n : ℕ)

local notation "Ind" => bernsteinFunctor D hD hDfin S hS hSfin r hP hQ
local notation "DInd" => bernsteinDerived D hD hDfin S hS hSfin r hP hQ
local notation "F" => Functor.obj (linearCoyoneda ℂ _) (op T)
local notation "G" => tensorRight (finiteDualModule hC T) hC ⋙ coinvariantFunctor P
local notation "K" => Functor.obj (Functor.mapHomologicalComplex (Ind) (ComplexShape.down ℕ)) R.complex
local notation "N" => Functor.obj (Functor.mapHomologicalComplex (G) (ComplexShape.down ℕ)) (K)
local notation "c" => compactCoinvariantHomIso hC hfull D hD i₀ h₀ T
local notation "η" => Functor.isoWhiskerLeft (Ind) (Iso.symm (c))
local notation "E" => Iso.app (Functor.mapHomologicalComplexCompIso (η) (ComplexShape.down ℕ)) R.complex
local notation "a" => bernsteinDerived_isoResolution D hD hDfin S hS hSfin r hP hQ X R n
local notation "e" => bernsteinCompactHomIsoCoinvariantHomology D hD hDfin S hS hSfin r hP hQ
  hC hfull i₀ h₀ T X R n

set_option maxHeartbeats 1450000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual compact multiplicity map sends an equivariant cycle lift
to the class of its finite tensor--Hom representative in compact coinvariants. -/
theorem exists_bernsteinCompactHomIsoCoinvariantHomology_cycle
    (f : T ⟶ ((DInd) n).obj X) (ζ : T ⟶ (K).cycles n)
    (hζ : ζ ≫ (K).homologyπ n = f ≫ (a).hom) :
    ∃ α : (N).cycles n,
      (e).hom f = (N).homologyπ n α ∧
      (N).iCycles n α = (c).inv.app ((K).X n) (ζ ≫ (K).iCycles n) := by
  letI : Projective T := projective_of_full_compact hfull
    (CompactHecke.isLinearlyReductive_of_coalgebra_decomposition D hD i₀ h₀ hC) T
  letI : (F).PreservesHomology := projective_linearCoyoneda_preservesHomology T
  let q := (((K).sc n).mapCyclesIso (F)).inv
  let α := HomologicalComplex.cyclesMap (E).hom n (q ζ)
  refine ⟨α, ?_, ?_⟩
  · have h := congrArg (fun t ↦ t ζ) (homologyComparisonIso_cycles R.complex n (a) (η))
    change (homologyComparisonIso R.complex n (a) (η)).hom (ζ ≫ (K).homologyπ n ≫ (a).inv) = (N).homologyπ n α at h
    have hz : ζ ≫ (K).homologyπ n ≫ (a).inv = f := by
      rw [← Category.assoc, hζ, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hz] at h
    exact h
  · have hi : q ≫ (((F).mapHomologicalComplex (ComplexShape.down ℕ)).obj (K)).iCycles n =
        (F).map ((K).iCycles n) := by
      have h : (((K).sc n).mapCyclesIso (F)).inv ≫ (((K).sc n).map (F)).iCycles =
          (F).map (((K).sc n).iCycles) := by
        rw [← ShortComplex.mapCyclesIso_hom_iCycles ((K).sc n) (F)]
        exact Iso.inv_hom_id_assoc _ _
      convert h using 1 <;> rfl
    have he := congrArg (fun t ↦ t (q ζ)) (HomologicalComplex.cyclesMap_i (E).hom n)
    have hq := congrArg (fun t ↦ t ζ) hi
    convert he.trans (congrArg ((E).hom.f n) hq) using 1 <;> rfl

variable (hB : AlgebraicPointsSeparate B)

local instance restrictedCompactTypeFinite : FiniteDimensional ℂ (restrictCompact r T).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)

local notation "FQ" => tensorRight (finiteDualModule hB (restrictCompact r T)) hB
local notation "CQ" => coinvariantFunctor Q

local instance restrictedDualTensorProjective : (FQ).PreservesProjectiveObjects :=
  tensorRight_preservesProjectiveObjects hB (finiteDualModule hB (restrictCompact r T))

local notation "RQ" => Functor.mapProjectiveResolution (FQ) R
local notation "M" => Functor.obj (Functor.mapHomologicalComplex (CQ) (ComplexShape.down ℕ))
  (ProjectiveResolution.complex (RQ))
local notation "res" => ProjectiveResolution.isoLeftDerivedObj (RQ) (CQ) n
local notation "τ" => bernsteinTensorCoinvariantIso D hD hDfin S hS hSfin r hP hQ hC hB T
local notation "Eτ" => Iso.app (Functor.mapHomologicalComplexCompIso (τ) (ComplexShape.down ℕ)) R.complex
local notation "d" => bernsteinCompactHomIsoDerivedCoinvariant D hD hDfin S hS hSfin r hP hQ
  hC hB hfull i₀ h₀ T X R n

set_option maxHeartbeats 1450000 in
set_option backward.isDefEq.respectTransparency false in
/-- Under the actual transfer to inducing-module coinvariants, the compact
multiplicity is represented by the transferred finite tensor--Hom cycle. -/
theorem exists_bernsteinCompactHomIsoDerivedCoinvariant_cycle
    (f : T ⟶ ((DInd) n).obj X) (ζ : T ⟶ (K).cycles n)
    (hζ : ζ ≫ (K).homologyπ n = f ≫ (a).hom) :
    ∃ β : (M).cycles n,
      (res).hom ((d).hom f) = (M).homologyπ n β ∧
      (M).iCycles n β = (τ).hom.app (R.complex.X n)
        ((c).inv.app ((K).X n) (ζ ≫ (K).iCycles n)) := by
  obtain ⟨α, hα, hi⟩ := exists_bernsteinCompactHomIsoCoinvariantHomology_cycle D hD hDfin S hS hSfin
    r hP hQ hC hfull i₀ h₀ T X R n f ζ hζ
  let β := HomologicalComplex.cyclesMap (Eτ).hom n α
  refine ⟨β, ?_, ?_⟩
  · have hd : (d).hom ≫ (res).hom = (e).hom ≫ HomologicalComplex.homologyMap (Eτ).hom n := by
      change ((e).hom ≫ HomologicalComplex.homologyMap (Eτ).hom n ≫ (res).inv) ≫ (res).hom = _
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have he := congrArg (fun q ↦ q f) hd
    have hc := congrArg (fun q ↦ q α) (HomologicalComplex.homologyπ_naturality (Eτ).hom n)
    exact (he.trans (congrArg (HomologicalComplex.homologyMap (Eτ).hom n) hα)).trans hc
  · have he := congrArg (fun q ↦ q α) (HomologicalComplex.cyclesMap_i (Eτ).hom n)
    convert he.trans (congrArg ((Eτ).hom.f n) hi) using 1 <;> rfl

variable [FiniteDimensional ℂ g]
  (H₀ : LieSubalgebra ℂ g) (L₀ : GKCoordinates B H₀) [L₀.Presentation]
  (hi : (H₀.incl.toLinearMap.rTensor B).comp L₀.adjoint.coact = Q.adjoint.coact.comp H₀.incl.toLinearMap)
  (hinc : H₀.incl.comp L₀.inclusion = Q.inclusion)
  (hder : letI := Q.adjoint
    ∀ (d₀ : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B d₀) x = ⁅Q.inclusion d₀, x⁆)
  (hL : Function.Surjective L₀.inclusion)
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)

local notation "Rel" => LieCochain.compactPairRelativeChainComplex H₀ Q L₀ hQ hi hB (Functor.obj (FQ) X)
local notation "cmp" => LieCochain.relativePairCoinvariantResolutionComparison H₀ Q L₀ hQ hi hB
  hinc hder hL l hl h₁ (Functor.obj (FQ) X) (RQ)
local notation "rel" => bernsteinCompactHomIsoRelativeHomology D hD hDfin S hS hSfin r hP hQ
  hC hB T hfull i₀ h₀ H₀ L₀ hi hinc hder hL l hl h₁ X R n

set_option maxHeartbeats 1450000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual compact relative multiplicity comparison is computed by
transferring the tensor--Hom cycle to the standard relative chain complex. -/
theorem exists_bernsteinCompactHomIsoRelativeHomology_cycle
    (f : T ⟶ ((DInd) n).obj X) (ζ : T ⟶ (K).cycles n)
    (hζ : ζ ≫ (K).homologyπ n = f ≫ (a).hom) :
    ∃ γ : (Rel).cycles n,
      (rel).hom f = (Rel).homologyπ n γ ∧
      (Rel).iCycles n γ = (cmp).f n ((τ).hom.app (R.complex.X n)
        ((c).inv.app ((K).X n) (ζ ≫ (K).iCycles n))) := by
  obtain ⟨α, hα, hiα⟩ := exists_bernsteinCompactHomIsoCoinvariantHomology_cycle D hD hDfin S hS hSfin
    r hP hQ hC hfull i₀ h₀ T X R n f ζ hζ
  let t := (Eτ).hom ≫ (cmp)
  let γ := HomologicalComplex.cyclesMap t n α
  refine ⟨γ, ?_, ?_⟩
  · have ht : (rel).hom = (e).hom ≫ HomologicalComplex.homologyMap t n := by
      change (e).hom ≫ HomologicalComplex.homologyMap (Eτ).hom n ≫
        (LieCochain.relativePairCoinvariantHomologyIso H₀ Q L₀ hQ hi hB hinc hder hL l hl h₁
          ((FQ).obj X) (RQ) n).hom = _
      rw [LieCochain.relativePairCoinvariantHomologyIso_hom_eq]
      simp only [t, HomologicalComplex.homologyMap_comp]
    have he := congrArg (fun q ↦ q f) ht
    have hc := congrArg (fun q ↦ q α) (HomologicalComplex.homologyπ_naturality t n)
    exact (he.trans (congrArg (HomologicalComplex.homologyMap t n) hα)).trans hc
  · have he := congrArg (fun q ↦ q α) (HomologicalComplex.cyclesMap_i t n)
    change (Rel).iCycles n γ = (cmp).f n ((Eτ).hom.f n ((N).iCycles n α)) at he
    have hE : (Eτ).hom.f n = (τ).hom.app (R.complex.X n) := rfl
    rw [hE, hiα] at he
    exact he

end ClassicalFPP.PairHecke
