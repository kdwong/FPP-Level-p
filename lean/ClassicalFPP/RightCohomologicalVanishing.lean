import ClassicalFPP.RestrictedHermitianDualIrreducibility
import ClassicalFPP.NormalizedCohomologicalHermitianDual
import ClassicalFPP.LeftCohomologicalVanishing
import ClassicalFPP.RightCohomologicalRelativeMultiplicity

noncomputable section

set_option quotPrecheck false
set_option Elab.async false

open CategoryTheory CategoryTheory.Limits Langlands.RealCoveringGroups WithConv
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped ComplexConjugate TensorProduct

namespace ClassicalFPP.Representations

universe u

variable {B g ι : Type u} [CommRing B] [HopfAlgebra ℂ B] [DecidableEq ι]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g} [P.Presentation]
  (γ : PairConjugation P) (hB : AlgebraicPointsSeparate B)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (S : ι → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  (j₀ : ι) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))

local notation "D" => fun X ↦ restrictedHermitianDual X γ hB hP
local notation "ev" => fun X ↦ restrictedHermitianEvaluation X γ hB hP

/-- Evaluation identifies an admissible algebraic joint module with its
double restricted Hermitian dual. -/
def restrictedHermitianBidualIso_of_finiteMultiplicity
    (X : Representations.{u} P)
    (hfin : ∀ (U : Type u) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      (c : TauCeti.Comodule ℂ B U), letI := c; letI := X.coaction
      Module.Finite ℂ (TauCeti.Comodule.Hom ℂ B U X.V)) :
    X ≅ D (D X) := by
  let f : X ⟶ D (D X) := restrictedHermitianTranspose γ hB hP (𝟙 (D X))
  have he (x : X.V) (y : (D X).V) :
      ev (D X) (linearMap f x) y = conj (ev X y x) := by
    simpa only [f, linearMap_id, LinearMap.id_apply] using
      restrictedHermitianTranspose_evaluation γ hB hP (𝟙 (D X)) x y
  let Y := conjugateModule X γ hB
  let l := CompactHecke.localUnit S hS (Singleton.singleton j₀)
  have hl := CompactHecke.integralAtTrivial_left S hS j₀ hj₀
  have h₁ := CompactHecke.integralAtTrivial_one S hS j₀ hj₀
  have hi : Function.Injective (linearMap f) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    by_contra hne
    have hY : ConjugateSpace.of X.V x ≠ 0 := by simpa using hne
    obtain ⟨y, hy⟩ := exists_restrictedDual_evaluation_ne_zero Y.coaction hB l hl h₁ hY
    have hz : conj (ev X y x) = 0 := (he x y).symm.trans (by
      rw [hx]
      change (((D X).restrictedHermitianEvaluation γ hB hP) 0) y = 0
      rw [map_zero] <;> rfl)
    apply hy
    change ev X y x = 0
    exact (star_injective (R := ℂ)) (hz.trans (star_zero ℂ).symm)
  let W := conjugateModule (D X) γ hB
  have hsep (w : W.V)
      (hw : ∀ x : X.V, restrictedDualEvaluation W.coaction hB (linearMap f x) w = 0) :
      w = 0 := by
    obtain ⟨y, rfl⟩ := (ConjugateSpace.of (D X).V).surjective w
    have hy : y = 0 := by
      apply restrictedHermitianEvaluation_injective X γ hB hP
      ext x
      have e : ev (D X) (linearMap f x) y = 0 := hw x
      rw [he] at e
      simpa using e
    rw [hy, map_zero] <;> rfl
  have hfin' (U : Type u) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      (c : TauCeti.Comodule ℂ B U) : letI := c; letI := (D X).coaction
      Module.Finite ℂ (TauCeti.Comodule.Hom ℂ B U (D X).V) :=
    restrictedHermitianDual_finiteMultiplicity γ hB hP S hS hSfin j₀ hj₀ X hfin U c
  have hcut (i : Finset ι) : FiniteDimensional ℂ
      (LinearMap.range (CompactHecke.inverseCut S hS W.coaction i)) :=
    CompactHecke.finite_range_inverseCut_of_finiteMultiplicity S hS hSfin W.coaction
      hB j₀ hj₀ (fun _ _ _ _ c ↦ finite_hom_conjugateModule (D X) hB γ c hfin') i
  exact isoOfBijective f ⟨hi,
    PairHecke.surjective_restrictedDual_of_separating_finiteSupport S hS hSfin hP hB f hsep hcut⟩

end ClassicalFPP.Representations

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]

local notation "A" => ℂ ⊗[ℝ] A₀

/-- For arbitrary coefficients the compact relative complex is supported
in degrees at most twice the middle degree. -/
theorem rightCohomologicalInduction_isZero_above_twice_degree
    (hC : AlgebraicPointsSeparate A) (hB : AlgebraicPointsSeparate B)
    (hCred : IsLinearlyReductive.{u} A) (hBred : IsLinearlyReductive.{u} B)
    (Z : Representations.{u} Q.leviPair) (n : ℕ) (hn : 2 * Q.degree < n) :
    IsZero (Q.rightCohomologicalInduction n Z) := by
  let J := restrictLieFunctor P.k.incl (P.compactLiePair_inclusion hC)
    (P.compactLiePair_adjoint hC)
  have hz : IsZero (J.obj (Q.rightCohomologicalInduction n Z)) := by
    apply isZero_of_finiteCompactHom (P.compactLiePair_full hC)
    intro T _ f
    let e := Q.rightCohomologicalInduction_compactHomIsoRelativeCohomology hC hB hCred hBred T Z n
    have hm : Module.finrank ℂ (P.k ⧸ (Q.compactLeviTangent hC).toSubmodule) < n := by
      rw [Q.finrank_compactLeviTangentQuotient hC]
      exact hn
    let T' := restrictCompact (Q.compactLiePairRestriction hC) T
    letI : FiniteDimensional ℂ T'.V := inferInstanceAs (FiniteDimensional ℂ T.V)
    let Y₀ := (restrictLieFunctor P.k.incl (Q.compactLieAtLeviGroup_inclusion hC)
      (Q.compactLieAtLeviGroup_adjoint hC)).obj (Q.normalizedCoinduced.{u, u, u} Z)
    let Y := (tensorRight (finiteDualModule hB T') hB).obj Y₀
    have hterm := LieCochain.relativePairCochain_isZero (Q.compactLeviTangent hC)
      (Q.compactLieAtLeviGroup hC) (Q.compactLeviTangentPair hC hB)
      (Q.compactLieAtLeviGroup_preservesBracket hC) (Q.compactLeviTangentPair_adjoint hC hB) hB
      (Q.compactLeviTangentPair_inclusion hC hB) (Q.compactLieAtLeviGroup_adjoint_differential hC)
      (Q.compactLeviTangentPair_full hC hB) Y n hm
    have hH := (HomologicalComplex.ExactAt.of_isZero hterm).isZero_homology
    letI := ModuleCat.subsingleton_of_isZero (hH.of_iso e)
    exact Subsingleton.elim f 0
  have he := (IsZero.iff_id_eq_zero (J.obj (Q.rightCohomologicalInduction n Z))).mp hz
  apply (IsZero.iff_id_eq_zero (Q.rightCohomologicalInduction n Z)).mpr
  apply hom_ext
  exact congrArg
    (linearMap (X := J.obj (Q.rightCohomologicalInduction n Z))
      (Y := J.obj (Q.rightCohomologicalInduction n Z))) he

variable {ι κ : Type u} [DecidableEq ι] [DecidableEq κ]
  (hreal : P.AdjointDefinedOverReal)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (D : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
  (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))


include hreal hC hB D hD hDfin S hS hSfin i₀ h₀ j₀ hj₀ in
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 6500 in
set_option backward.isDefEq.respectTransparency false in
/-- Right induction of a restricted Hermitian dual vanishes above the
middle degree, by the duality with normalized left induction. -/
theorem rightCohomologicalInduction_dual_isZero_above_degree
    (Z : Representations.{u} Q.leviPair) (n : ℕ) (hn : Q.degree < n) :
    IsZero (Q.rightCohomologicalInduction n (restrictedHermitianDual Z (Q.leviPairConjugation hreal) hB Q.levi_preservesBracket)) := by
  let L : Representations.{u} P.pairCoordinates :=
    Q.leftCohomologicalInduction D hD hDfin S hS hSfin n Z
  let F : (Representations.{u} P.pairCoordinates)ᵒᵖ ⥤ Representations.{u} P.pairCoordinates :=
    restrictedHermitianDualFunctor (P.pairCoordinatesConjugation hreal) hC P.preservesBracket
  obtain ⟨e⟩ := Q.exists_normalizedLeftDerivedHermitianDualIso hreal
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ n Z
  have hL : IsZero L := Q.leftCohomologicalInduction_isZero_above_degree
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ Z n hn
  have hF : IsZero (F.obj (Opposite.op L)) := F.map_isZero hL.op
  apply hF.of_iso
  exact e.symm


include hreal hC hB D hD hDfin S hS hSfin i₀ h₀ j₀ hj₀ in
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4000 in
/-- The upper bound depends only on finite compact multiplicities of the
inducing module. -/
theorem rightCohomologicalInduction_isZero_above_degree_of_finiteMultiplicity
    (Z : Representations.{u} Q.leviPair)
    (hfin : ∀ (U : Type u) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      (c : TauCeti.Comodule ℂ B U), letI := c; letI := Z.coaction
      Module.Finite ℂ (TauCeti.Comodule.Hom ℂ B U Z.V))
    (n : ℕ) (hn : Q.degree < n) :
    IsZero (Q.rightCohomologicalInduction n Z) := by
  let Z' : Representations.{u} Q.leviPair :=
    restrictedHermitianDual Z (Q.leviPairConjugation hreal) hB Q.levi_preservesBracket
  let Z'' : Representations.{u} Q.leviPair :=
    restrictedHermitianDual Z' (Q.leviPairConjugation hreal) hB Q.levi_preservesBracket
  let F : Representations.{u} Q.leviPair ⥤ Representations.{u} P.pairCoordinates :=
    Q.rightCohomologicalInductionFunctor n
  let e : Z ≅ Z'' := restrictedHermitianBidualIso_of_finiteMultiplicity
    (Q.leviPairConjugation hreal) hB Q.levi_preservesBracket S hS hSfin j₀ hj₀ Z hfin
  have hz : IsZero (Q.rightCohomologicalInduction n Z'') :=
    Q.rightCohomologicalInduction_dual_isZero_above_degree
      hreal hC hB D hD hDfin S hS hSfin i₀ h₀ j₀ hj₀ Z' n hn
  let e' : Q.rightCohomologicalInduction n Z ≅ Q.rightCohomologicalInduction n Z'' :=
    F.mapIso e
  exact hz.of_iso e'

include hreal hC hB D hD hDfin S hS hSfin i₀ h₀ j₀ hj₀ in
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4000 in
/-- Normalized right cohomological induction of a Harish-Chandra
module vanishes above the middle degree. -/
theorem rightCohomologicalInduction_isZero_above_degree_of_HarishChandra
    (Z : Representations.{u} Q.leviPair) (hZ : Z.IsHarishChandra) (n : ℕ) (hn : Q.degree < n) :
    IsZero (Q.rightCohomologicalInduction n Z) := by
  let l := CompactHecke.localUnit S hS (Singleton.singleton j₀)
  have hl := CompactHecke.integralAtTrivial_left S hS j₀ hj₀
  have h₁ := CompactHecke.integralAtTrivial_one S hS j₀ hj₀
  have hfin (U : Type u) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      (c : TauCeti.Comodule ℂ B U) : letI := c; letI := Z.coaction
      Module.Finite ℂ (TauCeti.Comodule.Hom ℂ B U Z.V) :=
    Z.finite_compactHom hZ U c
  exact Q.rightCohomologicalInduction_isZero_above_degree_of_finiteMultiplicity hreal hC hB
    D hD hDfin S hS hSfin i₀ h₀ j₀ hj₀ Z hfin n hn


end ClassicalFPP.ProperThetaStableParabolic
