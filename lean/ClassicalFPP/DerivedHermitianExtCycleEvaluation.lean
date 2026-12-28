import ClassicalFPP.DerivedHermitianExtReciprocity
import ClassicalFPP.DerivedHermitianEvaluation
import ClassicalFPP.ProjectiveExtZero
import ClassicalFPP.HermitianInductionCompactEvaluation
import ClassicalFPP.BernsteinCompactGeneration
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Opposite WithConv
open ClassicalFPP.CompactHecke ClassicalFPP.RationalComodule ClassicalFPP.Representations
open scoped ComplexConjugate BigOperators TensorProduct

namespace ClassicalFPP.PairHecke

set_option allowUnsafeReducibility true in
attribute [local irreducible] zuckermanFunctor
  derivedHermitianExtHomEquiv derivedHermitianComparisonNatIso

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
  [EnoughProjectives (Representations.{u} Q)] [HasExt.{u} (Representations.{u} Q)]
  (γP : PairConjugation P) (hC : AlgebraicPointsSeparate C)
  (γQ : PairConjugation Q) (hB : AlgebraicPointsSeparate B)
  (lC : WithConv (C →ₗ[ℂ] ℂ)) (hlC : IsLeftIntegral lC) (h₁C : lC (1 : C) = 1)
  (lB : WithConv (B →ₗ[ℂ] ℂ)) (hlB : IsLeftIntegral lB) (h₁B : lB (1 : B) = 1)
  (hLie : ∀ x, γP.lie x = γQ.lie x)
  (hCoord : ∀ c, r.coordinate (γP.coordinate.equiv c) = γQ.coordinate.equiv (r.coordinate c))
  (X : Representations.{u} Q) (R : ProjectiveResolution X) (n : ℕ)
  (U : Representations.{u} P) [Projective U]

local notation "Ind" => bernsteinFunctor D hD hDfin S hS hSfin r hP hQ
local notation "DInd" => bernsteinDerived D hD hDfin S hS hSfin r hP hQ n
local notation "HQ" => restrictedHermitianDualFunctor γQ hB hQ
local notation "Ur" => restrictCompact r U
local notation "I" => restrictedHermitianDual_injectiveResolution γQ hB hQ lB hlB h₁B X R
local notation "Γ" => zuckermanFunctor (Q := Q) hP r.coordinate.toCoalgHom.toLinearMap
local notation "KΓ" => Functor.obj (Functor.mapHomologicalComplex (Γ) (ComplexShape.up ℕ))
  (InjectiveResolution.cocomplex (I))
local notation "J" => Functor.obj (Functor.mapHomologicalComplex (Ind) (ComplexShape.down ℕ)) R.complex
local notation "MR" => ChainComplex.linearYonedaObj R.complex ℂ (Functor.obj (HQ) (op (Ur)))
local notation "η" => hermitianInductionComparison r hP hQ γP hC γQ hB hLie hCoord
  (bernsteinCompletedAdjunction D hD hDfin S hS hSfin r hP hQ)
  (completedRestrictionDualIso D hD hDfin S hS hSfin r hP hQ hC hB)
local notation "δ" => derivedHermitianComparisonNatIso D hD hDfin S hS hSfin r hP hQ
  γP hC γQ hB lC hlC h₁C lB hlB h₁B (η) n
local notation "rec" => derivedHermitianExtHomEquiv D hD hDfin S hS hSfin r hP hQ
  γP hC γQ hB lC hlC h₁C lB hlB h₁B (η) X R n U
local notation "evExt" => derivedHermitianExtEvaluation D hD hDfin S hS hSfin r hP hQ
  γP hC γQ hB lC hlC h₁C lB hlB h₁B (η) X R n U
local notation "a" => bernsteinDerived_isoResolution D hD hDfin S hS hSfin r hP hQ X R n
local notation "ires" => InjectiveResolution.isoRightDerivedObj (I) (Γ) n
local notation "adj" => restrictCompactZuckermanAdjunction r hP

local notation "HP" => restrictedHermitianDualFunctor γP hC hP
local notation "JH" => Functor.obj (Functor.mapHomologicalComplex (HP) (ComplexShape.up ℕ))
  (HomologicalComplex.op (J))
local notation "Eco" => Iso.app (NatIso.mapHomologicalComplex (η) (ComplexShape.up ℕ)) R.complex.op
private def hermitianCompactArgument (b₀ : WithConv (C →ₗ[ℂ] ℂ)) (t₀ : U.V) : U.V :=
  (ConjugateSpace.of U.V).symm
    (LinearMap.tensorComponent (CompactHecke.convolutionAntipode
      b₀).ofConv
      (((conjugateFunctor γP hC).obj U).coact (ConjugateSpace.of U.V t₀)))

local notation "arg" => hermitianCompactArgument γP hC U

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 4000 in
/-- The actual inverse Hermitian Ext functional evaluates on any cycle
represented by a finite sum of compact generators. Individual summands
need not be cycles, and no compact projection threshold is assumed. -/
theorem derivedHermitianExtEvaluation_sum_compact_generators
    (θ : (MR).cycles n) (u₀ : U.V) {α : Type*} (s : Finset α)
    (b₀ : α → CompactHecke.algebra D) (x : α → (R.complex.X n).V)
    (z : ((J).cycles n).V)
    (hz : linearMap ((J).iCycles n) z =
      ∑ i ∈ s, bernsteinTmul D hD hDfin S hS hSfin r hP hQ (R.complex.X n)
        (compactInclusion D hD hDfin P hP (b₀ i)) (x i)) :
    (evExt) ((projectiveHomologyIsoExt (R := ℂ) R ((HQ).obj (op (Ur))) n).hom
      ((MR).homologyπ n θ)) u₀ (linearMap (a).inv (linearMap ((J).homologyπ n) z)) =
      ∑ i ∈ s, conj (restrictedHermitianFunctorEvaluation (Ur) γQ hB hQ
        (linearMap ((MR).iCycles n θ) (x i)) ((arg) (b₀ i) u₀)) := by
  classical
  let : EnoughInjectives (Representations.{u} Q) := enoughInjectives hQ
  let ξ := (projectiveHomologyIsoExt (R := ℂ) R ((HQ).obj (op (Ur))) n).hom ((MR).homologyπ n θ)
  let f := (rec).symm ξ
  obtain ⟨β, hβ, hc⟩ := exists_derivedHermitianExtHomEquiv_inverse_cocycle
    D hD hDfin S hS hSfin r hP hQ γP hC γQ hB lC hlC h₁C lB hlB h₁B (η) X R n U θ
  let qβ : U ⟶ ((HQ) ⋙ (Γ)).obj (op (R.complex.X n)) := β ≫ (KΓ).iCycles n
  let Φ : U ⟶ (HP).obj (op ((Ind).obj (R.complex.X n))) :=
    qβ ≫ (η).inv.app (op (R.complex.X n))
  have hβu : linearMap ((KΓ).homologyπ n) (linearMap β u₀) =
      linearMap (ires).hom (linearMap ((δ).hom.app (op X)) (linearMap f u₀)) := by
    have h := congrArg (fun k ↦ linearMap k u₀) hβ
    convert h using 1 <;> rfl
  have hΦ : linearMap Φ u₀ = linearMap ((JH).iCycles n)
      (linearMap (HomologicalComplex.cyclesMap (Eco).inv n) (linearMap β u₀)) := by
    have h := congrArg
      (fun k : (KΓ).cycles n ⟶ (JH).X n ↦ linearMap k (linearMap β u₀))
      (HomologicalComplex.cyclesMap_i (Eco).inv n)
    convert h.symm using 1 <;> rfl
  have he := derivedHermitianComparisonNatIso_evaluation
    D hD hDfin S hS hSfin r hP hQ γP hC γQ hB lC hlC h₁C lB hlB h₁B
    (η) X R n (linearMap f u₀) (linearMap β u₀) hβu z
  let ℓ := restrictedHermitianFunctorEvaluation ((J).X n) γP hC hP (linearMap Φ u₀)
  have hvalue : (evExt) ξ u₀ (linearMap (a).inv (linearMap ((J).homologyπ n) z)) =
      ℓ (linearMap ((J).iCycles n) z) := by
    have h := he.symm.trans (congrArg
      (fun q ↦ restrictedHermitianFunctorEvaluation ((J).X n) γP hC hP q
        (linearMap ((J).iCycles n) z)) hΦ.symm)
    convert h using 1 <;> rfl
  have hmate : Φ ≫ (η).hom.app (op (R.complex.X n)) = qβ := by
    change (qβ ≫ (η).inv.app (op (R.complex.X n))) ≫
      (η).hom.app (op (R.complex.X n)) = _
    simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  let gΦ := ((adj).homEquiv U ((HQ).obj (op (R.complex.X n)))).symm
    (Φ ≫ (η).hom.app (op (R.complex.X n)))
  have hgΦ : gΦ = restrictedHermitianTranspose γQ hB hQ ((MR).iCycles n θ) := by
    dsimp only [gΦ]
    rw [hmate, Adjunction.homEquiv_counit]
    convert hc using 1 <;> rfl
  calc
    _ = ℓ (linearMap ((J).iCycles n) z) := hvalue
    _ = ∑ i ∈ s, ℓ (bernsteinTmul D hD hDfin S hS hSfin r hP hQ (R.complex.X n)
        (compactInclusion D hD hDfin P hP (b₀ i)) (x i)) := by rw [hz, map_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      have h := hermitianInductionComparison_compactHomEvaluation
        D hD hDfin S hS hSfin r hP hQ γP hC γQ hB hLie hCoord
        U (R.complex.X n) Φ u₀ (x i) (b₀ i)
      calc
        _ = restrictedHermitianEvaluation (R.complex.X n) γQ hB hQ
            (linearMap gΦ ((arg) (b₀ i) u₀)) (x i) := h.symm
        _ = restrictedHermitianEvaluation (R.complex.X n) γQ hB hQ
            (linearMap (restrictedHermitianTranspose γQ hB hQ ((MR).iCycles n θ))
              ((arg) (b₀ i) u₀)) (x i) :=
          congrArg (fun k : (Ur) ⟶ (HQ).obj (op (R.complex.X n)) ↦
            restrictedHermitianEvaluation (R.complex.X n) γQ hB hQ
              (linearMap k ((arg) (b₀ i) u₀)) (x i)) hgΦ
        _ = _ := restrictedHermitianTranspose_evaluation γQ hB hQ
          ((MR).iCycles n θ) ((arg) (b₀ i) u₀) (x i)


set_option maxHeartbeats 800000 in
/-- Inverse Hermitian Ext reciprocity on a prescribed projective cycle
evaluates on every sufficiently large actual compact-generator cycle
by the conjugate of the prescribed coefficient evaluation. -/
theorem derivedHermitianExtEvaluation_projective_cycle_eventually (θ : (MR).cycles n) (u₀ : U.V) :
    ∃ s₀ : Finset ι, ∀ s, s₀ ⊆ s → ∀ (z : ((J).cycles n).V) (x : (R.complex.X n).V),
      linearMap ((J).iCycles n) z =
        bernsteinTmul D hD hDfin S hS hSfin r hP hQ (R.complex.X n)
          (compactInclusion D hD hDfin P hP (localUnit D hD s)) x →
      (evExt) ((projectiveHomologyIsoExt (R := ℂ) R ((HQ).obj (op (Ur))) n).hom
        ((MR).homologyπ n θ)) u₀ (linearMap (a).inv (linearMap ((J).homologyπ n) z)) =
      conj (restrictedHermitianFunctorEvaluation (Ur) γQ hB hQ
        (linearMap ((MR).iCycles n θ) x) u₀) := by
  letI : EnoughInjectives (Representations.{u} Q) := enoughInjectives hQ
  let ξ := (projectiveHomologyIsoExt (R := ℂ) R ((HQ).obj (op (Ur))) n).hom ((MR).homologyπ n θ)
  let f := (rec).symm ξ
  obtain ⟨β, hβ, hc⟩ := exists_derivedHermitianExtHomEquiv_inverse_cocycle
    D hD hDfin S hS hSfin r hP hQ γP hC γQ hB lC hlC h₁C lB hlB h₁B (η) X R n U θ
  have hβu : linearMap ((KΓ).homologyπ n) (linearMap β u₀) =
      linearMap (ires).hom (linearMap ((δ).hom.app (op X)) (linearMap f u₀)) := by
    have h := congrArg (fun k ↦ linearMap k u₀) hβ
    convert h using 1 <;> rfl
  have hcu : linearMap ((adj).counit.app ((I).cocomplex.X n))
      (linearMap ((KΓ).iCycles n) (linearMap β u₀)) =
      linearMap (restrictedHermitianTranspose γQ hB hQ ((MR).iCycles n θ)) u₀ := by
    have h := congrArg (fun k : (Ur) ⟶ (I).cocomplex.X n ↦ linearMap k u₀) hc
    convert h using 1 <;> rfl
  obtain ⟨s₀, hs₀⟩ := derivedHermitianComparison_compactGenerator_eventually
    D hD hDfin S hS hSfin r hP hQ γP hC γQ hB lC hlC h₁C lB hlB h₁B
    X R n hLie hCoord (linearMap f u₀) (linearMap β u₀) hβu
  refine ⟨s₀, ?_⟩
  intro s hs z x hz
  have h := hs₀ s hs z x hz
  have hv := congrArg (fun v ↦ restrictedHermitianFunctorEvaluation
    (R.complex.X n) γQ hB hQ v x) hcu
  have he := h.trans (hv.trans
    (restrictedHermitianTranspose_evaluation γQ hB hQ ((MR).iCycles n θ) u₀ x))
  convert he using 1 <;> rfl

set_option maxHeartbeats 800000 in
/-- The same explicit inverse-reciprocity evaluation holds for every
native Ext class constructed from a prescribed closed projective cochain,
including degree zero. -/
theorem derivedHermitianExtEvaluation_extMk_eventually
    (f : R.complex.X n ⟶ (HQ).obj (op (Ur)))
    (hf : R.complex.d (n + 1) n ≫ f = 0) (u₀ : U.V) :
    ∃ s₀ : Finset ι, ∀ s, s₀ ⊆ s → ∀ (z : ((J).cycles n).V) (x : (R.complex.X n).V),
      linearMap ((J).iCycles n) z =
        bernsteinTmul D hD hDfin S hS hSfin r hP hQ (R.complex.X n)
          (compactInclusion D hD hDfin P hP (localUnit D hD s)) x →
      (evExt) (R.extMk f (n + 1) rfl hf) u₀
          (linearMap (a).inv (linearMap ((J).homologyπ n) z)) =
        conj (restrictedHermitianFunctorEvaluation (Ur) γQ hB hQ (linearMap f x) u₀) := by
  let θ := (MR).cyclesMk f (n + 1) (CochainComplex.next ℕ n) hf
  have hθ : (MR).iCycles n θ = f := (MR).i_cyclesMk f (n + 1) (CochainComplex.next ℕ n) hf
  have hκ := projectiveHomologyIsoExt_apply_cycle_linear R ((HQ).obj (op (Ur))) n θ f hθ hf
  obtain ⟨s₀, hs₀⟩ := derivedHermitianExtEvaluation_projective_cycle_eventually
    D hD hDfin S hS hSfin r hP hQ γP hC γQ hB lC hlC h₁C lB hlB h₁B
    hLie hCoord X R n U θ u₀
  refine ⟨s₀, ?_⟩
  intro s hs z x hz
  have h := hs₀ s hs z x hz
  rw [hκ, hθ] at h
  exact h


set_option maxHeartbeats 800000 in
/-- Every actual Bernstein cycle has one finite compact expansion which
computes inverse Hermitian Ext reciprocity for every prescribed projective
cocycle and every vector of the compact module. -/
theorem exists_derivedHermitianExtEvaluation_cycle_expansion (z : ((J).cycles n).V) :
    ∃ s : Finset (CompactHecke.algebra D × (R.complex.X n).V),
      (linearMap ((J).iCycles n) z =
        ∑ p ∈ s, bernsteinTmul D hD hDfin S hS hSfin r hP hQ (R.complex.X n)
          (compactInclusion D hD hDfin P hP p.1) p.2) ∧
      ∀ (θ : (MR).cycles n) (u₀ : U.V),
        (evExt) ((projectiveHomologyIsoExt (R := ℂ) R ((HQ).obj (op (Ur))) n).hom
          ((MR).homologyπ n θ)) u₀ (linearMap (a).inv (linearMap ((J).homologyπ n) z)) =
          ∑ p ∈ s, conj (restrictedHermitianFunctorEvaluation (Ur) γQ hB hQ
            (linearMap ((MR).iCycles n θ) p.2) ((arg) p.1 u₀)) := by
  classical
  obtain ⟨t, ht⟩ := bernsteinCompactGenerator_surjective
    D hD hDfin S hS hSfin r hP hQ (R.complex.X n) (linearMap ((J).iCycles n) z)
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset t
  have hz : linearMap ((J).iCycles n) z =
      ∑ p ∈ s, bernsteinTmul D hD hDfin S hS hSfin r hP hQ (R.complex.X n)
        (compactInclusion D hD hDfin P hP p.1) p.2 := by
    rw [← ht, hs, map_sum]
    rfl
  refine ⟨s, hz, fun θ u₀ ↦ ?_⟩
  exact derivedHermitianExtEvaluation_sum_compact_generators
    D hD hDfin S hS hSfin r hP hQ γP hC γQ hB lC hlC h₁C lB hlB h₁B
    hLie hCoord X R n U θ u₀ s Prod.fst Prod.snd z hz

end ClassicalFPP.PairHecke
