import ClassicalFPP.PairHermitianMultiplicity
import ClassicalFPP.CompactMultiplicityOneQuotients
import ClassicalFPP.PrescribedBottomLayerHermiticity
import ClassicalFPP.SelectedBottomLayerBoundaryGrading
import ClassicalFPP.ComparisonImageOccurrence
import ClassicalFPP.DegreeZeroSelectedComparison
import ClassicalFPP.NormalizedCohomologicalHermitianDual
import ClassicalFPP.AlgebraicHermitianScalarUniqueness

noncomputable section

-- Omit large cochain types only from the optional library-suggestion statistics.
run_cmd Lean.modifyEnv fun env ↦
  (["derivedOrdinaryComparison_hermitianDualFactorization",
    "derivedOrdinaryComparison_hermitianDualIso",
    "derivedOrdinaryComparison_kernel_eq_annihilator",
    "selectedIsPairSubquotient_derivedOrdinaryComparison",
    "exists_selectedSource_inside_derivedComparisonImage"] : List String).foldl (fun env name ↦
      Lean.LibrarySuggestions.nameDenyListExt.addEntry env name) env

set_option maxHeartbeats 1050000

open CategoryTheory Opposite WithConv Langlands.RealCoveringGroups
open ClassicalFPP.GKModule ClassicalFPP.PairHecke ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.BottomLayerCartan

universe u

/-- A factorization through a dual morphism is carried to the corresponding
factorization for a functor equipped with a natural duality isomorphism. -/
private theorem dualFactorizationOfImage
    {A₁ A₂ A₃ : Type*} [Category* A₁] [Category* A₂] [Category* A₃]
    (F : A₁ ⥤ A₂) (G : A₂ ⥤ A₃) (D₀ : A₂ᵒᵖ ⥤ A₂) (D₁ : A₃ᵒᵖ ⥤ A₃)
    (ψ : G.op ⋙ D₁ ≅ D₀ ⋙ G) {S S' : A₁} {I H : A₂}
    (p : I ⟶ H) [Epi p] (i : H ⟶ F.obj S) (a : I ⟶ F.obj S) (ha : p ≫ i = a)
    (z : S ≅ S') (d : H ≅ D₀.obj (op H)) (c : D₀.obj (op I) ≅ F.obj S')
    (b : I ⟶ D₀.obj (op I)) (hb : b = p ≫ d.hom ≫ D₀.map p.op)
    (he : b ≫ c.hom = a ≫ F.map z.hom) :
    ∃ (e : D₁.obj (op (G.obj H)) ≅ G.obj H)
      (E : D₁.obj (op (G.obj I)) ≅ G.obj (F.obj S)),
      D₁.map (G.map p).op ≫ E.hom = e.hom ≫ G.map i := by
  let J := c ≪≫ F.mapIso z.symm
  have hi : i = d.hom ≫ D₀.map p.op ≫ J.hom := by
    have h : b ≫ c.hom ≫ F.map z.inv = a := by
      rw [← Category.assoc, he, Category.assoc, ← F.map_comp, z.hom_inv_id, F.map_id,
        Category.comp_id]
    rw [hb, Category.assoc, Category.assoc] at h
    exact (cancel_epi p).mp (ha.trans h.symm)
  have hn : D₁.map (G.map p).op ≫ ψ.hom.app (op I) =
      ψ.hom.app (op H) ≫ G.map (D₀.map p.op) := ψ.hom.naturality p.op
  refine ⟨ψ.app (op H) ≪≫ G.mapIso d.symm, ψ.app (op I) ≪≫ G.mapIso J, ?_⟩
  change D₁.map (G.map p).op ≫ ψ.hom.app (op I) ≫ G.map J.hom =
    (ψ.hom.app (op H) ≫ G.map d.inv) ≫ G.map i
  rw [← Category.assoc, hn, Category.assoc, hi, Category.assoc,
    ← G.map_comp d.inv (d.hom ≫ _), d.inv_hom_id_assoc, G.map_comp]
variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B} {d : CompactWeightData P}
  (C : BottomLayerCartan d Q) (δ : CompactType A₀)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "T" => P.compactTypePairLift C.ambientPoints δ
local notation "R" => restrictLieFunctor P.k.incl (P.compactLiePair_inclusion C.ambientPoints)
  (P.compactLiePair_adjoint C.ambientPoints)
local notation "γP" => P.pairCoordinatesConjugation C.realAdjoint
local notation "γL" => Q.leviPairConjugation C.realAdjoint
local notation "Dₐ" => restrictedHermitianDualFunctor γP C.ambientPoints P.preservesBracket

set_option backward.isDefEq.respectTransparency false in
/-- The two maps through the middle compact cohomology of the ordinary
comparison image are Hermitian dual under the ordinary comparison form
and the middle Bernstein–Zuckerman isomorphism. -/
theorem derivedOrdinaryComparison_hermitianDualFactorization
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (Z : GKModule.{u} Q.leviPair) (hZ : Z.IsIrreducible) (hZHC : Z.IsHarishChandra)
    (b : Z.InvariantHermitianForm γL) (hb : b.toForm.Nondegenerate)
    (s : ℂ) (hs : ∀ v, (Q.normalizedLevi Z).action Q.gradingInLevi v = s • v) :
    let Γ := zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
      Q.restriction.toCoalgHom.toLinearMap Q.degree
    let a := Q.normalizedOppositeToCoinduced Z
    let p := Γ.map (intertwinerToImage a)
    let i := Γ.map (Q.ordinaryComparisonImageInclusion Z)
    ∃ (e : (Dₐ).obj (op (Γ.obj (intertwinerImage a))) ≅ Γ.obj (intertwinerImage a))
      (E : (Dₐ).obj (op (Γ.obj (Q.oppositeInducedPair (Q.normalizedLevi Z)))) ≅
        Q.rightCohomologicalInduction Q.degree Z),
      (Dₐ).map p.op ≫ E.hom = e.hom ≫ i := by
  letI := Eₐ.decidable
  letI := Eₗ.decidable
  letI := PairHecke.enoughProjectives Eₗ.summand Eₗ.internal Eₗ.finite Q.ambient_preservesBracket
  letI := PairHecke.enoughProjectives Eₗ.summand Eₗ.internal Eₗ.finite
    (Q.compactOppositeParabolicPair_preservesBracket C.ambientPoints C.leviPoints)
  letI := PairHecke.enoughProjectives Eₗ.summand Eₗ.internal Eₗ.finite
    (Q.compactLieAtLeviGroup_preservesBracket C.ambientPoints)
  let Γ := zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
    Q.restriction.toCoalgHom.toLinearMap Q.degree
  let I := Q.oppositeInducedPair (Q.normalizedLevi Z)
  let Co := Q.normalizedCoinduced.{u, u, u} Z
  let a := Q.normalizedOppositeToCoinduced Z
  let H := intertwinerImage a
  let p := intertwinerToImage a
  let i := Q.ordinaryComparisonImageInclusion Z
  let γ := Q.ambientPairConjugation C.realAdjoint
  let Dₗ := restrictedHermitianDualFunctor γ C.leviPoints Q.ambient_preservesBracket
  let lₗ := CompactHecke.localUnit Eₗ.summand Eₗ.internal (Singleton.singleton Eₗ.trivial)
  let lₐ := CompactHecke.localUnit Eₐ.summand Eₐ.internal (Singleton.singleton Eₐ.trivial)
  have hlₗ := CompactHecke.integralAtTrivial_left Eₗ.summand Eₗ.internal Eₗ.trivial Eₗ.trivial_eq
  have h₁ₗ := CompactHecke.integralAtTrivial_one Eₗ.summand Eₗ.internal Eₗ.trivial Eₗ.trivial_eq
  have hlₐ := CompactHecke.integralAtTrivial_left Eₐ.summand Eₐ.internal Eₐ.trivial Eₐ.trivial_eq
  have h₁ₐ := CompactHecke.integralAtTrivial_one Eₐ.summand Eₐ.internal Eₐ.trivial Eₐ.trivial_eq
  have hfin (U : Type u) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      (c : TauCeti.Comodule ℂ B U) : letI := c; letI := Z.coaction; Module.Finite ℂ (Hom ℂ B U Z.V) :=
    Z.finite_compactHom hZHC U c
  have hfinH := Q.normalizedOppositeComparisonImage_finiteCompactMultiplicity
    Z C.ambientPoints C.leviPoints s hs hfin
  have hH : H.IsIrreducible :=
    Q.normalizedOppositeComparisonImage_isIrreducible_of_scalar Z C.ambientPoints s hs hZ
  have hchosenInducedForm := Q.exists_normalizedOppositeAlgebraicHermitian_with_counit Z C.realAdjoint b
  obtain ⟨bI, hcoeff, _⟩ := hchosenInducedForm
  have hchosenImageForm := Q.exists_ordinaryComparisonImageForm_of_counit Z C.leviPoints C.realAdjoint b bI hcoeff
  obtain ⟨bH, heq⟩ := hchosenImageForm
  let j := compactLieInducedGenerator Q.oppositeParabolic (Q.normalizedOppositeAction Z)
  have hbH : bH.toForm ≠ 0 := by
    intro hz
    letI : Nontrivial Z.V := hZ.1
    obtain ⟨v, hv⟩ := exists_ne (0 : Z.V)
    apply hv
    apply hb.1 v
    intro w
    have he := (heq (j v) (j w)).trans ((hcoeff v (j w)).trans
      (congrArg (b.toForm v) (Q.comparisonCounit_generator (Q.normalizedLevi Z) w)))
    simpa only [hz, LinearMap.zero_apply] using he.symm
  have hnd := bH.nondegenerate_of_irreducible_pair C.leviPoints Q.ambient_preservesBracket hH hbH
  let eH := InvariantHermitianForm.dualIso_of_finiteMultiplicity H γ C.leviPoints Q.ambient_preservesBracket
    Eₗ.summand Eₗ.internal Eₗ.finite Eₗ.trivial Eₗ.trivial_eq bH hnd hfinH
  let eZ := InvariantHermitianForm.dualIso_of_finiteMultiplicity Z γL C.leviPoints Q.levi_preservesBracket
    Eₗ.summand Eₗ.internal Eₗ.finite Eₗ.trivial Eₗ.trivial_eq b hb hfin
  have hchosenRightIso := Q.exists_normalizedRightHermitianComparison_of_counit C.realAdjoint C.leviPoints Z b bI hcoeff
  obtain ⟨eI, heI⟩ := hchosenRightIso
  have hbI : bI.toDualMorphism C.leviPoints Q.ambient_preservesBracket =
      p ≫ eH.hom ≫ (Dₗ).map p.op := by
    refine Eq.trans ?_ (bH.toDualMorphism_pullback p C.leviPoints Q.ambient_preservesBracket)
    apply hom_ext
    apply LinearMap.ext
    intro w
    apply restrictedHermitianEvaluation_injective I γ C.leviPoints Q.ambient_preservesBracket
    apply LinearMap.ext
    intro v
    exact (bI.toDualMorphism_evaluation C.leviPoints Q.ambient_preservesBracket v w).trans
      ((heq v w).symm.trans ((bH.pullback p).toDualMorphism_evaluation
        C.leviPoints Q.ambient_preservesBracket v w).symm)
  letI : Epi p := epi_of_surjective p (intertwinerToImage_surjective a)
  obtain ⟨ε⟩ := Q.compactLeviDeterminantLine_nonempty_scalarEquiv C.ambientPoints
  have hambientIso := Q.exists_bernsteinZuckermanMiddle_ambientNatIso
    Eₐ.summand Eₐ.internal Eₐ.finite Eₗ.summand Eₗ.internal Eₗ.finite C.ambientPoints C.leviPoints
    Eₐ.trivial Eₐ.trivial_eq Eₗ.trivial Eₗ.trivial_eq ε
  obtain ⟨e, _⟩ := hambientIso
  let η := PairHecke.bernsteinDerivedHermitianDualNatIso Eₐ.summand Eₐ.internal Eₐ.finite
    Eₗ.summand Eₗ.internal Eₗ.finite Q.compactPairRestriction P.preservesBracket Q.ambient_preservesBracket
      γP C.ambientPoints γ C.leviPoints lₐ hlₐ h₁ₐ lₗ hlₗ h₁ₗ
      (fun _ ↦ rfl) (fun a ↦ (Q.compactLeviCoordinateConjugation_apply C.realAdjoint a).symm) Q.degree
  let ψ := Functor.isoWhiskerRight (NatIso.op e) (Dₐ) ≪≫ η
  exact dualFactorizationOfImage Q.normalizedCoinductionFunctor Γ Dₗ (Dₐ) ψ
    (S := Z) (I := I) (H := H) p i a rfl eZ eH eI
    (bI.toDualMorphism C.leviPoints Q.ambient_preservesBracket) hbI heI

/-- In particular, the middle compact cohomology of the ordinary
comparison image is isomorphic to its restricted Hermitian dual. -/
theorem derivedOrdinaryComparison_hermitianDualIso
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (Z : GKModule.{u} Q.leviPair) (hZ : Z.IsIrreducible) (hZHC : Z.IsHarishChandra)
    (b : Z.InvariantHermitianForm γL) (hb : b.toForm.Nondegenerate)
    (s : ℂ) (hs : ∀ v, (Q.normalizedLevi Z).action Q.gradingInLevi v = s • v) :
    let Γ := zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
      Q.restriction.toCoalgHom.toLinearMap Q.degree
    let J := Γ.obj (intertwinerImage (Q.normalizedOppositeToCoinduced Z))
    Nonempty ((Dₐ).obj (op J) ≅ J) := by
  have hdualFactor := C.derivedOrdinaryComparison_hermitianDualFactorization Eₐ Eₗ Z hZ hZHC b hb s hs
  obtain ⟨e, _, _⟩ := hdualFactor
  exact ⟨e⟩

/-- In the middle cohomology of the ordinary comparison image, the kernel
of the map to right induction is the annihilator of the image of the map
from middle cohomology of the opposite inducing module. -/
theorem derivedOrdinaryComparison_kernel_eq_annihilator
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (Z : GKModule.{u} Q.leviPair) (hZ : Z.IsIrreducible) (hZHC : Z.IsHarishChandra)
    (b : Z.InvariantHermitianForm γL) (hb : b.toForm.Nondegenerate)
    (s : ℂ) (hs : ∀ v, (Q.normalizedLevi Z).action Q.gradingInLevi v = s • v) :
    let Γ := zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
      Q.restriction.toCoalgHom.toLinearMap Q.degree
    let a := Q.normalizedOppositeToCoinduced Z
    let J := Γ.obj (intertwinerImage a)
    let I := Γ.obj (Q.oppositeInducedPair (Q.normalizedLevi Z))
    let p := Γ.map (intertwinerToImage a)
    let i := Γ.map (Q.ordinaryComparisonImageInclusion Z)
    ∃ e : (Dₐ).obj (op J) ≅ J, ∀ x : J.V, linearMap i x = 0 ↔
      ∀ y : I.V, restrictedHermitianEvaluation J γP C.ambientPoints P.preservesBracket
        (linearMap e.inv x) (linearMap p y) = 0 := by
  let Γ := zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
    Q.restriction.toCoalgHom.toLinearMap Q.degree
  let a := Q.normalizedOppositeToCoinduced Z
  let J := Γ.obj (intertwinerImage a)
  let I := Γ.obj (Q.oppositeInducedPair (Q.normalizedLevi Z))
  let p := Γ.map (intertwinerToImage a)
  let i := Γ.map (Q.ordinaryComparisonImageInclusion Z)
  have hdualKernelFactor := C.derivedOrdinaryComparison_hermitianDualFactorization Eₐ Eₗ Z hZ hZHC b hb s hs
  obtain ⟨e, E, h⟩ := hdualKernelFactor
  refine ⟨e, fun x ↦ ?_⟩
  let u := linearMap e.inv x
  have hx : linearMap e.hom u = x :=
    LinearMap.congr_fun (congrArg linearMap e.inv_hom_id) x
  have hi : linearMap E.hom (linearMap ((Dₐ).map p.op) u) = linearMap i x :=
    (LinearMap.congr_fun (congrArg linearMap h) u).trans (congrArg (linearMap i) hx)
  have hzero (y : I.V) :
      restrictedHermitianEvaluation I γP C.ambientPoints P.preservesBracket 0 y = 0 :=
    LinearMap.congr_fun
      (restrictedHermitianEvaluation I γP C.ambientPoints P.preservesBracket).map_zero y
  constructor
  · intro hz y
    have he := injective_of_mono E.hom
      (hi.trans (hz.trans (map_zero (linearMap E.hom)).symm))
    exact (restrictedHermitianDualFunctor_evaluation γP C.ambientPoints P.preservesBracket
      p u y).symm.trans ((congrArg
        (fun z ↦ restrictedHermitianEvaluation I γP C.ambientPoints P.preservesBracket z y) he).trans
          (hzero y))
  · intro hz
    have he : linearMap ((Dₐ).map p.op) u = 0 := by
      apply restrictedHermitianEvaluation_injective I γP C.ambientPoints P.preservesBracket
      apply LinearMap.ext
      intro y
      exact (restrictedHermitianDualFunctor_evaluation γP C.ambientPoints P.preservesBracket
        p u y).trans ((hz y).trans (hzero y).symm)
    exact hi.symm.trans ((congrArg (linearMap E.hom) he).trans (map_zero (linearMap E.hom)))

/-- The actual selected constituent is already a subquotient of the
right compact cohomology of the irreducible ordinary comparison image.
The prescribed compact type detects the subquotient through the map
from that cohomology to right cohomological induction. -/
theorem selectedIsPairSubquotient_derivedOrdinaryComparison
    (X : HarishChandraAction P V) (hX : X.IsIrreducible) (hocc : δ.Occurs X.compactAction)
    (Z : GKModule.{u} Q.leviPair) (hZ : Z.IsIrreducible) (F : BottomLayerSubquotient Q Z X)
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (param : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z param)
    (τ : LeviCompactType B) (ξ : C.Weight)
    (hδ : d.IsHighestWeight δ (ξ + C.noncompactShift))
    (hτ : C.IsLeviHighestWeight τ ξ) (hτocc : τ.Occurs Z.coaction)
    (hq : letI := δ.action; letI := F.source.coaction; letI := X.compactAction
      Function.Bijective (postcompose (U := Fin δ.dim → ℂ)
        (toComoduleHom (morphism_intertwines F.quotient)))) :
    GKModule.IsSubquotient X.toGKModule
      ((zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
        Q.restriction.toCoalgHom.toLinearMap Q.degree).obj
          (intertwinerImage (Q.normalizedOppositeToCoinduced Z))) := by
  let Γ := zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
    Q.restriction.toCoalgHom.toLinearMap Q.degree
  let a := Γ.map (Q.ordinaryComparisonImageInclusion Z)
  have hocc' := C.exists_compactLiftHom_of_occurs δ X.toGKModule hocc
  have ha := (C.derivedIrreducibleOrdinaryComparison_compactHom_surjective Eₐ Eₗ Z hZ param hχ
    (ξ C.compactGrading + Q.determinantTrace Q.gradingInLevi)
    (C.normalizedLevi_grading_of_occurring_highestWeight Z param hχ τ ξ hτ hτocc)).2 δ τ ξ hδ hτ hτocc
  exact isPairSubquotient_of_compactHom_surjective P.k.incl
    (P.compactLiePair_inclusion C.ambientPoints) (P.compactLiePair_adjoint C.ambientPoints)
    T a F.inclusion F.quotient F.injective hX hocc' ha
    (C.compactLift_postcompose_bijective δ F.quotient hq).surjective

/-- The prescribed quotient has a single realization inside the derived
comparison image. Its source has the same multiplicity spaces as the
original source at every matched determinant shift. -/
theorem exists_selectedSource_inside_derivedComparisonImage
    (X : HarishChandraAction P V) (hX : X.IsIrreducible) (hocc : δ.Occurs X.compactAction)
    (Z : GKModule.{u} Q.leviPair) (F : BottomLayerSubquotient Q Z X)
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (param : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z param)
    (τ : LeviCompactType B) (ξ : C.Weight)
    (hδ : d.IsHighestWeight δ (ξ + C.noncompactShift))
    (hτ : C.IsLeviHighestWeight τ ξ) (hτocc : τ.Occurs Z.coaction)
    (hq : letI := δ.action; letI := F.source.coaction; letI := X.compactAction
      Function.Bijective (postcompose (U := Fin δ.dim → ℂ)
        (toComoduleHom (morphism_intertwines F.quotient)))) :
    let Γ := zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
      Q.restriction.toCoalgHom.toLinearMap Q.degree
    let f := Γ.map (Q.normalizedOppositeToCoinduced Z)
    let J := intertwinerImage f
    let a : J ⟶ Q.rightCohomologicalInduction Q.degree Z :=
      ofMap (linearImage f).inclusion (linearImage f).inclusion_intertwines
    ∃ (N : GKModule.{u} P.pairCoordinates) (k : N ⟶ J) (c : N ⟶ F.source),
      Function.Injective (linearMap k) ∧ Function.Injective (linearMap c) ∧
      k ≫ a = c ≫ F.inclusion ∧ Function.Surjective (linearMap (c ≫ F.quotient)) ∧
      Function.Bijective (fun n : T ⟶ (R).obj N ↦ n ≫ (R).map (c ≫ F.quotient)) ∧
      ∀ (κ : CompactType A₀) (σ : LeviCompactType B) (ζ : C.Weight),
        d.IsHighestWeight κ (ζ + C.noncompactShift) →
        C.IsLeviHighestWeight σ ζ → σ.Occurs Z.coaction →
        Function.Bijective (fun n : P.compactTypePairLift C.ambientPoints κ ⟶ (R).obj N ↦
          n ≫ (R).map c) := by
  let Γ := zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
    Q.restriction.toCoalgHom.toLinearMap Q.degree
  let f := Γ.map (Q.normalizedOppositeToCoinduced Z)
  let J := intertwinerImage f
  let a : J ⟶ Q.rightCohomologicalInduction Q.degree Z :=
    ofMap (linearImage f).inclusion (linearImage f).inclusion_intertwines
  obtain ⟨N, k, c, hk, hc, he, hN⟩ :=
    exists_intersection_restrictLieHom_bijective P.k.incl
      (P.compactLiePair_inclusion C.ambientPoints) (P.compactLiePair_adjoint C.ambientPoints)
      a F.inclusion Subtype.val_injective F.injective
  have hall (κ : CompactType A₀) (σ : LeviCompactType B) (ζ : C.Weight)
      (hκ : d.IsHighestWeight κ (ζ + C.noncompactShift))
      (hσ : C.IsLeviHighestWeight σ ζ) (hσocc : σ.Occurs Z.coaction) :=
    hN (P.compactTypePairLift C.ambientPoints κ)
      (C.comparisonImage_compactHom_bijective_of_highestWeight
        Eₐ Eₗ Z param hχ κ σ ζ hκ hσ hσocc).surjective
  have hcomp : Function.Bijective (fun n : T ⟶ (R).obj N ↦
      n ≫ (R).map (c ≫ F.quotient)) := by
    simpa only [Function.comp_def, Functor.map_comp, ← Category.assoc] using
      (C.compactLift_postcompose_bijective δ F.quotient hq).comp (hall δ τ ξ hδ hτ hτocc)
  refine ⟨N, k, c, hk, hc, he, surjective_of_nonzero_of_irreducible (c ≫ F.quotient)
    (show X.toGKModule.IsIrreducible from hX) ?_, hcomp, hall⟩
  have hlift := C.exists_compactLiftHom_of_occurs δ X.toGKModule hocc
  obtain ⟨j, hj⟩ := hlift
  obtain ⟨n, hn⟩ := hcomp.surjective j
  intro hzero
  apply hj
  change n ≫ (R).map (c ≫ F.quotient) = j at hn
  exact hn.symm.trans (by rw [hzero, Functor.map_zero, Limits.comp_zero])

/-- The prescribed irreducible constituent is a subquotient of the
nondegenerate Hermitian quotient retaining all matched multiplicities. -/
theorem exists_hermitianBottomLayerModule_with_selectedSubquotient
    (X : HarishChandraAction P V) (hX : X.IsIrreducible) (hocc : δ.Occurs X.compactAction)
    (Z : GKModule.{u} Q.leviPair) (F : BottomLayerSubquotient Q Z X)
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (param : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z param)
    (b : Z.InvariantHermitianForm γL) (hb : b.toForm.Nondegenerate)
    (τ : LeviCompactType B) (ξ : C.Weight)
    (hδ : d.IsHighestWeight δ (ξ + C.noncompactShift))
    (hτ : C.IsLeviHighestWeight τ ξ) (hτocc : τ.Occurs Z.coaction)
    (hd : C.compactDominant (ξ + C.noncompactShift))
    (φ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ) :
    ∃ (N : GKModule.{u} P.pairCoordinates) (H : N.InvariantHermitianForm γP),
      H.toForm.Nondegenerate ∧ GKModule.IsSubquotient X.toGKModule N ∧
      (∀ (κ : CompactType A₀) (σ : LeviCompactType B) (ζ : C.Weight),
        σ.Occurs Z.coaction → C.IsLeviHighestWeight σ ζ → C.compactDominant (ζ + C.noncompactShift) →
        d.IsHighestWeight κ (ζ + C.noncompactShift) →
        let Tκ := P.compactTypePairLift C.ambientPoints κ
        Nonempty ((Tκ ⟶ (R).obj N) ≃ₗ[ℂ]
          (Tκ ⟶ (R).obj (Q.rightCohomologicalInduction Q.degree Z)))) := by
  letI := Eₐ.decidable
  letI := Eₗ.decidable
  letI := PairHecke.enoughProjectives Eₗ.summand Eₗ.internal Eₗ.finite Q.ambient_preservesBracket
  letI := PairHecke.enoughProjectives Eₗ.summand Eₗ.internal Eₗ.finite
    (Q.compactOppositeParabolicPair_preservesBracket C.ambientPoints C.leviPoints)
  letI := PairHecke.enoughProjectives Eₗ.summand Eₗ.internal Eₗ.finite
    (Q.compactLieAtLeviGroup_preservesBracket C.ambientPoints)
  have hchosenHermitianQuotient := Q.exists_bottomLayerComparison_radicalQuotient
    Eₐ.summand Eₐ.internal Eₐ.finite Eₗ.summand Eₗ.internal Eₗ.finite
    C.ambientPoints C.leviPoints Eₐ.trivial Eₐ.trivial_eq Eₗ.trivial Eₗ.trivial_eq
    Z C.realAdjoint b φ C param hχ hb
  obtain ⟨Y, N, i, q, H, hi, _, hH, _, hmatched⟩ := hchosenHermitianQuotient
  obtain ⟨_, _, _, _, hqδ, hiδ, _, _, _⟩ := hmatched τ ξ δ hτocc hτ hd hδ
  obtain ⟨S, k, c, hk, _, _, hcast⟩ :=
    exists_intersection_restrictLieHom_bijective P.k.incl
      (P.compactLiePair_inclusion C.ambientPoints) (P.compactLiePair_adjoint C.ambientPoints)
      i F.inclusion hi F.injective
  have hocc' := C.exists_compactLiftHom_of_occurs δ X.toGKModule hocc
  letI : FiniteDimensional ℂ (T).V := Module.Finite.equiv ULift.moduleEquiv.symm
  letI : Projective T := projective_of_full_compact (P.compactLiePair_full C.ambientPoints)
    C.ambient_isLinearlyReductive T
  have hsurj : Function.Surjective (linearMap (c ≫ F.quotient)) := by
    obtain ⟨f, hf⟩ := hocc'
    letI : Epi ((R).map F.quotient) := epi_of_surjective _ F.surjective
    obtain ⟨g, hg⟩ := Projective.factors f ((R).map F.quotient)
    obtain ⟨u, hu⟩ := (hcast T hiδ.surjective).surjective g
    change u ≫ (R).map c = g at hu
    have he : u ≫ (R).map (c ≫ F.quotient) = f := by
      rw [Functor.map_comp, ← Category.assoc, hu, hg]
    apply surjective_of_nonzero_of_irreducible (c ≫ F.quotient)
      (show X.toGKModule.IsIrreducible from hX)
    intro hz
    apply hf
    simpa only [hz, Functor.map_zero, Limits.comp_zero] using he.symm
  refine ⟨N, H, hH, ?_, ?_⟩
  · exact isPairSubquotient_quotient_of_restrictLieHom_injective P.k.incl
      (P.compactLiePair_inclusion C.ambientPoints) (P.compactLiePair_adjoint C.ambientPoints)
      T k (c ≫ F.quotient) q hk hsurj hX hocc' hqδ.injective
  · intro κ σ ζ ho ht hd' hκ
    let Tκ := P.compactTypePairLift C.ambientPoints κ
    obtain ⟨_, _, _, _, hqκ, hiκ, _, _, _⟩ := hmatched σ ζ κ ho ht hd' hκ
    let π : (Tκ ⟶ (R).obj Y) →ₗ[ℂ] (Tκ ⟶ (R).obj N) :=
      { toFun := fun f ↦ f ≫ (R).map q
        map_add' := fun f g ↦ by simp
        map_smul' := fun a f ↦ by simp }
    let ι : (Tκ ⟶ (R).obj Y) →ₗ[ℂ] (Tκ ⟶ (R).obj (Q.rightCohomologicalInduction Q.degree Z)) :=
      { toFun := fun f ↦ f ≫ (R).map i
        map_add' := fun f g ↦ by simp
        map_smul' := fun a f ↦ by simp }
    exact ⟨(LinearEquiv.ofBijective π hqκ).symm.trans (LinearEquiv.ofBijective ι hiκ)⟩

end ClassicalFPP.BottomLayerCartan
