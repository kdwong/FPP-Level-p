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
open ClassicalFPP.Representations ClassicalFPP.PairHecke ClassicalFPP.RationalComodule TauCeti.Comodule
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
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {d : CompactWeightData P}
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
    (Z : Representations.{u} Q.leviPair) (hZ : Z.IsIrreducible) (hZHC : Z.IsHarishChandra)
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
    (Z : Representations.{u} Q.leviPair) (hZ : Z.IsIrreducible) (hZHC : Z.IsHarishChandra)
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
    (Z : Representations.{u} Q.leviPair) (hZ : Z.IsIrreducible) (hZHC : Z.IsHarishChandra)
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

end ClassicalFPP.BottomLayerCartan
