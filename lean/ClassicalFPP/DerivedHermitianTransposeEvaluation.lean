import ClassicalFPP.DerivedHermitianCompactTypeEvaluation
import ClassicalFPP.HermitianExtComplexCocycles
import ClassicalFPP.ZuckermanCocycleRepresentatives

noncomputable section

open CategoryTheory Opposite WithConv
open ClassicalFPP.CompactHecke ClassicalFPP.RationalComodule ClassicalFPP.Representations
open scoped ComplexConjugate

namespace ClassicalFPP.PairHecke

set_option allowUnsafeReducibility true in
attribute [local irreducible] zuckermanFunctor hermitianInductionComparison
  completedRestrictionDualIso derivedHermitianComparisonNatIso hermitianExtTransposeEquiv
  projectiveHomologyIsoExt injectiveHomologyIsoExt zuckermanDerivedHomIso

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
  [EnoughProjectives (Representations.{u} Q)]
  (γP : PairConjugation P) (hC : AlgebraicPointsSeparate C)
  (γQ : PairConjugation Q) (hB : AlgebraicPointsSeparate B)
  (lC : WithConv (C →ₗ[ℂ] ℂ)) (hlC : IsLeftIntegral lC) (h₁C : lC (1 : C) = 1)
  (lB : WithConv (B →ₗ[ℂ] ℂ)) (hlB : IsLeftIntegral lB) (h₁B : lB (1 : B) = 1)
  (hLie : ∀ y, γP.lie y = γQ.lie y)
  (hCoord : ∀ c, r.coordinate (γP.coordinate.equiv c) = γQ.coordinate.equiv (r.coordinate c))
  (X : Representations.{u} Q) (R : ProjectiveResolution X) (n : ℕ)

local notation "Ind" => bernsteinFunctor D hD hDfin S hS hSfin r hP hQ
local notation "DInd" => bernsteinDerived D hD hDfin S hS hSfin r hP hQ n
local notation "HP" => restrictedHermitianDualFunctor γP hC hP
local notation "HQ" => restrictedHermitianDualFunctor γQ hB hQ
local notation "Γ" => zuckermanFunctor (Q := Q) hP r.coordinate.toCoalgHom.toLinearMap
local notation "RΓ" => zuckermanDerived hP hQ r.coordinate.toCoalgHom.toLinearMap n
local notation "η" => hermitianInductionComparison r hP hQ γP hC γQ hB hLie hCoord
  (bernsteinCompletedAdjunction D hD hDfin S hS hSfin r hP hQ)
  (completedRestrictionDualIso D hD hDfin S hS hSfin r hP hQ hC hB)
local notation "δ" => derivedHermitianComparisonNatIso D hD hDfin S hS hSfin r hP hQ
  γP hC γQ hB lC hlC h₁C lB hlB h₁B (η) n
local notation "formMap" => bernsteinDerivedFormMap D hD hDfin S hS hSfin r hP hQ γP hC γQ hB
local notation "I" => restrictedHermitianDual_injectiveResolution γQ hB hQ lB hlB h₁B X R
local notation "IC" => Functor.obj (Functor.mapHomologicalComplex (Γ) (ComplexShape.up ℕ))
  (CategoryTheory.InjectiveResolution.cocomplex (I))
local notation "J" => Functor.obj (Functor.mapHomologicalComplex (Ind) (ComplexShape.down ℕ)) R.complex
local notation "a" => bernsteinDerived_isoResolution D hD hDfin S hS hSfin r hP hQ X R n

variable (U : Representations.{u} P) [FiniteDimensional ℂ U.V]
local notation "Ur" => restrictCompact r U
local notation "N" => injectiveExtCochains (R := ℂ) (I) (Ur)
local notation "M" => ChainComplex.linearYonedaObj R.complex ℂ (Functor.obj (HQ) (op (Ur)))
local notation "q" => zuckermanDerivedHomIso hP hQ r U (Functor.obj (HQ) (op X)) (I) n
local notation "counit" => NatTrans.app (Adjunction.counit (restrictCompactZuckermanAdjunction r hP))
  (HomologicalComplex.X (CategoryTheory.InjectiveResolution.cocomplex (I)) n)

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual induced Hermitian evaluation is the conjugate evaluation of a
projective cocycle representing the Hermitian transpose of its prescribed Ext class. -/
theorem exists_bernsteinDerivedFormMap_compactType_transpose
    (hfull : Function.Surjective P.inclusion) (e : (DInd) ≅ (RΓ))
    (b : X ⟶ (HQ).obj (op X)) (f : U ⟶ (DInd).obj X) :
    letI : EnoughInjectives (Representations.{u} Q) := enoughInjectives hQ
    letI : HasExt.{u} (Representations.{u} Q) :=
      @hasExt_of_enoughInjectives (Representations.{u} Q) _ _
        (inferInstanceAs (LocallySmall.{u} (Representations.{u} Q))) _
    letI : Projective U := projective_of_full_compact_of_integral hfull hC lC hlC h₁C U
    ∃ (β : U ⟶ (IC).cycles n) (α : (N).cycles n) (ψ : (M).cycles n),
      β ≫ (IC).homologyπ n = f ≫ e.hom.app X ≫ (RΓ).map b ≫ ((I).isoRightDerivedObj (Γ) n).hom ∧
      (q).hom (f ≫ e.hom.app X ≫ (RΓ).map b) = (N).homologyπ n α ∧
      hermitianExtTransposeEquiv γQ hB hQ lB hlB h₁B X (Ur) R n
          ((injectiveHomologyIsoExt (R := ℂ) (I) (Ur) n).hom ((N).homologyπ n α)) =
        (projectiveHomologyIsoExt (R := ℂ) R ((HQ).obj (op (Ur))) n).hom ((M).homologyπ n ψ) ∧
      (M).iCycles n ψ = restrictedHermitianTranspose γQ hB hQ
        ((restrictCompactFunctor r).map (β ≫ (IC).iCycles n) ≫ (counit)) ∧
      ∃ s₀ : Finset ι, ∀ s, s₀ ⊆ s → ∀ (u : U.V) (z : ((J).cycles n).V) (x : (R.complex.X n).V),
        linearMap ((J).iCycles n) z = bernsteinTmul D hD hDfin S hS hSfin r hP hQ
          (R.complex.X n) (compactInclusion D hD hDfin P hP (localUnit D hD s)) x →
        restrictedHermitianFunctorEvaluation ((DInd).obj X) γP hC hP
            (linearMap ((formMap) e (δ) b) (linearMap f u))
            (linearMap (a).inv (linearMap ((J).homologyπ n) z)) =
          conj (restrictedHermitianEvaluation (Ur) γQ hB hQ (linearMap ((M).iCycles n ψ) x) u) := by
  letI : EnoughInjectives (Representations.{u} Q) := enoughInjectives hQ
  letI : HasExt.{u} (Representations.{u} Q) :=
    @hasExt_of_enoughInjectives (Representations.{u} Q) _ _
      (inferInstanceAs (LocallySmall.{u} (Representations.{u} Q))) _
  letI : Projective U := projective_of_full_compact_of_integral hfull hC lC hlC h₁C U
  obtain ⟨β, hβ, s₀, hs₀⟩ := exists_bernsteinDerivedFormMap_compactType_eventually
    D hD hDfin S hS hSfin r hP hQ γP hC γQ hB lC hlC h₁C lB hlB h₁B
    X R n hLie hCoord hfull U e b f
  obtain ⟨α, hc, hα⟩ := exists_zuckermanDerivedHomIso_cocycle r hP hQ U
    ((HQ).obj (op X)) (I) n (f ≫ e.hom.app X ≫ (RΓ).map b) β hβ
  obtain ⟨ψ, hψ, ht, hv⟩ := exists_hermitianExtTranspose_complex_cocycle
    γQ hB hQ lB hlB h₁B X (Ur) R n α
  refine ⟨β, α, ψ, hβ, hc, hψ,
    ht.trans (congrArg (restrictedHermitianTranspose γQ hB hQ) hα), s₀, ?_⟩
  intro s hs u z x hz
  have hαv : linearMap ((N).iCycles n α) u =
      linearMap (counit) (linearMap ((IC).iCycles n) (linearMap β u)) :=
    congrArg (fun k : (Ur) ⟶ (I).cocomplex.X n ↦ linearMap k u) hα
  have hv' := congrArg conj (hv x u)
  simp only [Complex.conj_conj] at hv'
  exact (hs₀ s hs u z x hz).trans
    ((congrArg (fun v ↦ restrictedHermitianEvaluation (R.complex.X n) γQ hB hQ v x)
      hαv).symm.trans hv'.symm)

end ClassicalFPP.PairHecke
