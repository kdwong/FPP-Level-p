import ClassicalFPP.RightBottomLayerMultiplicity
import ClassicalFPP.CompactTypePairLift
import ClassicalFPP.AlgebraicKnappStein
import ClassicalFPP.RationalCompactCompleteReducibility
import ClassicalFPP.PrescribedAmbientMultiplicity
import ClassicalFPP.SelectedCompactTypeHom
import ClassicalFPP.OppositeComparisonImageIrreducible

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 650000

open CategoryTheory ClassicalFPP.GKModule ClassicalFPP.RationalComodule TauCeti.Comodule
open Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (Z : GKModule.{u} Q.leviPair)

local notation "R" => zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
  Q.restriction.toCoalgHom.toLinearMap Q.degree
local notation "RK" => zuckermanDerived (P.compactLiePair_preservesBracket hC)
  (Q.compactLieAtLeviGroup_preservesBracket hC) Q.restriction.toCoalgHom.toLinearMap Q.degree
local notation "ResK" => restrictLieFunctor P.k.incl
  (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)
local notation "ResM" => restrictLieFunctor P.k.incl
  (Q.compactLieAtLeviGroup_inclusion hC) (Q.compactLieAtLeviGroup_adjoint hC)
local notation "I" => Q.oppositeInducedPair (Q.normalizedLevi Z)
local notation "W" => Q.rightCohomologicalInduction Q.degree Z
local notation "a" => Q.normalizedOppositeToCoinduced Z
local notation "f" => (R).map (a)
local notation "Y" => intertwinerImage (f)
local notation "S" => Q.oppositeInducedCompactSubmodule hC Z
local notation "β" => Q.rightCohomologicalInductionBottomLayerMap hC Z hB
local notation "J₀" => intertwinerImage (a)

/-- The inclusion of the ordinary comparison image, before applying
the compact derived functor. -/
abbrev ordinaryComparisonImageInclusion : (J₀) ⟶ Q.normalizedCoinduced Z :=
  ofMap (linearImage (a)).inclusion (linearImage (a)).inclusion_intertwines

/-- The derived map from the ordinary comparison image contains the
entire compact multiplicity of each type in the right bottom layer. -/
theorem derivedOrdinaryComparisonImage_compactHom_surjective
    (T : GKModule.{u} (P.compactLiePair hC))
    (hs : ∀ k : T ⟶ (ResK).obj (W),
      ∃ l : T ⟶ (RK).obj (S).asGKModule, l ≫ (β) = k) :
    Function.Surjective (fun k : T ⟶ (ResK).obj ((R).obj (J₀)) ↦
      k ≫ (ResK).map ((R).map (Q.ordinaryComparisonImageInclusion Z))) := by
  let E := Q.zuckermanDerived_compactLieIso hC hB Q.degree
  let j : (S).asGKModule ⟶ (ResM).obj (I) := ofMap (S).inclusion (S).inclusion_intertwines
  let p := intertwinerToImage (a)
  let i := Q.ordinaryComparisonImageInclusion Z
  have hp : p ≫ i = (a) := hom_ext rfl
  have he : E.inv.app (I) ≫ (ResK).map (f) =
      (RK).map ((ResM).map (a)) ≫ E.inv.app _ := (E.inv.naturality (a)).symm
  intro k
  obtain ⟨l, hl⟩ := hs k
  refine ⟨l ≫ (RK).map j ≫ E.inv.app (I) ≫ (ResK).map ((R).map p), ?_⟩
  have hfac : (RK).map j ≫ E.inv.app (I) ≫ (ResK).map ((R).map (p ≫ i)) = (β) := by
    rw [hp, he, ← Category.assoc, ← Functor.map_comp] <;> rfl
  refine Eq.trans ?_ hl
  change (l ≫ (RK).map j ≫ E.inv.app (I) ≫ (ResK).map ((R).map p)) ≫
    (ResK).map ((R).map i) = l ≫ (β)
  rw [← hfac]
  simp only [Functor.map_comp, Category.assoc] <;> rfl

/-- The actual right bottom-layer map factors through the image of the
derived normalized parabolic comparison. -/
theorem exists_bottomLayerMap_factorization_through_comparisonImage :
    let i : (Y) ⟶ (W) := ofMap (linearImage (f)).inclusion (linearImage (f)).inclusion_intertwines
    ∃ p : (RK).obj (S).asGKModule ⟶ (ResK).obj (Y),
      p ≫ (ResK).map i = (β) := by
  let i : (Y) ⟶ (W) := ofMap (linearImage (f)).inclusion (linearImage (f)).inclusion_intertwines
  let j : (S).asGKModule ⟶ (ResM).obj (I) := ofMap (S).inclusion (S).inclusion_intertwines
  let E := Q.zuckermanDerived_compactLieIso hC hB Q.degree
  let p := intertwinerToImage (f)
  have hp : p ≫ i = (f) := hom_ext rfl
  have he : E.inv.app (I) ≫ (ResK).map (f) =
      (RK).map ((ResM).map (a)) ≫ E.inv.app _ := (E.inv.naturality (a)).symm
  refine ⟨(RK).map j ≫ E.inv.app (I) ≫ (ResK).map p, ?_⟩
  have hfac : (RK).map j ≫ E.inv.app (I) ≫ (ResK).map (p ≫ i) = (β) := by
    refine (congrArg (fun u ↦ (RK).map j ≫ E.inv.app (I) ≫ (ResK).map u) hp).trans ?_
    refine (congrArg (fun u ↦ (RK).map j ≫ u) he).trans ?_
    rw [← Category.assoc, ← Functor.map_comp] <;> rfl
  refine Eq.trans ?_ hfac
  simp only [Category.assoc, Functor.map_comp] <;> rfl

/-- If the bottom-layer map is onto a compact multiplicity space, the
comparison image inclusion is bijective on that multiplicity space. -/
theorem comparisonImage_compactHom_bijective_of_bottomLayer_surjective
    (T : GKModule.{u} (P.compactLiePair hC))
    (hs : ∀ k : T ⟶ (ResK).obj (W),
      ∃ l : T ⟶ (RK).obj (S).asGKModule, l ≫ (β) = k) :
    let i : (Y) ⟶ (W) := ofMap (linearImage (f)).inclusion (linearImage (f)).inclusion_intertwines
    Function.Bijective (fun k : T ⟶ (ResK).obj (Y) ↦ k ≫ (ResK).map i) := by
  let i : (Y) ⟶ (W) := ofMap (linearImage (f)).inclusion (linearImage (f)).inclusion_intertwines
  have hComparisonSurj := Q.exists_bottomLayerMap_factorization_through_comparisonImage hC hB Z
  obtain ⟨p, hp⟩ := hComparisonSurj
  constructor
  · intro k₁ k₂ hab
    apply hom_ext
    apply LinearMap.ext
    intro v
    apply Subtype.val_injective
    exact LinearMap.congr_fun (congrArg linearMap hab) v
  · intro k
    obtain ⟨l, hl⟩ := hs k
    exact ⟨l ≫ p, (Category.assoc l p ((ResK).map i)).trans
      ((congrArg (fun u ↦ l ≫ u) hp).trans hl)⟩

/-- Surjectivity on the prescribed compact multiplicity space ensures
that the type already occurs in the derived comparison image. -/
theorem comparisonImage_occurs_of_bottomLayer_surjective
    (δ : CompactType A₀) (hδ : δ.Occurs (W).coaction)
    (hs : ∀ k : P.compactTypePairLift hC δ ⟶ (ResK).obj (W),
      ∃ l : P.compactTypePairLift hC δ ⟶ (RK).obj (S).asGKModule, l ≫ (β) = k) :
    δ.Occurs (Y).coaction := by
  let T := P.compactTypePairLift hC δ
  letI := δ.action
  letI := (W).coaction
  letI := (Y).coaction
  let ψ (U : GKModule.{u} P.pairCoordinates) :
      letI := U.coaction
      (T ⟶ (ResK).obj U) ≃ₗ[ℂ] Hom ℂ (ℂ ⊗[ℝ] A₀) (Fin δ.dim → ℂ) U.V := by
    letI := U.coaction
    letI := T.coaction
    let U₀ := (ResK).obj U
    letI := U₀.coaction
    let e : T.V ≃ₗ[ℂ] (Fin δ.dim → ℂ) := ULift.moduleEquiv
    let d : U₀.V ≃ₗ[ℂ] U.V := LinearEquiv.refl ℂ _
    have hd : d.toLinearMap.rTensor (ℂ ⊗[ℝ] A₀) ∘ₗ U₀.coact = U.coact ∘ₗ d.toLinearMap := by
      change (LinearMap.id : U.V →ₗ[ℂ] U.V).rTensor (ℂ ⊗[ℝ] A₀) ∘ₗ U.coact =
        U.coact ∘ₗ LinearMap.id
      rw [LinearMap.rTensor_id, LinearMap.id_comp, LinearMap.comp_id]
    exact (fullCompactHomEquiv (P.compactLiePair_full hC) T U₀).trans
      (linearEquivComoduleHomCongr e d (transportHom δ.action e).map_coact hd)
  obtain ⟨m, hm⟩ := hδ
  let i : (Y) ⟶ (W) := ofMap (linearImage (f)).inclusion (linearImage (f)).inclusion_intertwines
  have hsurj := (Q.comparisonImage_compactHom_bijective_of_bottomLayer_surjective hC hB Z T hs).2
  obtain ⟨j, hj⟩ := hsurj ((ψ (W)).symm m)
  change j ≫ (ResK).map i = (ψ (W)).symm m at hj
  refine ⟨ψ (Y) j, fun hz ↦ hm ?_⟩
  have hj₀ : j = 0 := (ψ (Y)).injective
    ((show ψ (Y) j = 0 from Hom.ext fun v ↦ LinearMap.congr_fun hz v).trans (ψ (Y)).map_zero.symm)
  rw [hj₀, Limits.zero_comp] at hj
  exact congrArg Hom.toLinearMap ((ψ (W)).symm.injective (hj.symm.trans (ψ (W)).symm.map_zero.symm))

end ClassicalFPP.ProperThetaStableParabolic


namespace ClassicalFPP.BottomLayerCartan

open ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
  {Q : ProperThetaStableParabolic P B} (C : BottomLayerCartan D Q)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "R" => zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
  Q.restriction.toCoalgHom.toLinearMap Q.degree
local notation:max "J" Z:arg => intertwinerImage ((R).map (Q.normalizedOppositeToCoinduced Z))

set_option maxHeartbeats 1200000 in
private theorem shiftedBottomLayer_surjective
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (Z : GKModule.{u} Q.leviPair)
    (lam : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    (δ : CompactType A₀) (τ : LeviCompactType B) (ξ : C.Weight)
    (hδ : D.IsHighestWeight δ (ξ + C.noncompactShift))
    (hτ : C.IsLeviHighestWeight τ ξ) (hτocc : τ.Occurs Z.coaction) :
    Function.Surjective (((linearCoyoneda ℂ _).obj (Opposite.op
      (P.compactTypePairLift C.ambientPoints δ))).map
        (Q.rightCohomologicalInductionBottomLayerMap C.ambientPoints Z C.leviPoints)) := by
  letI := Eₐ.decidable
  letI := Eₗ.decidable
  let hC := C.ambientPoints
  let hB := C.leviPoints
  let T := P.compactTypePairLift hC δ
  let e : ULift.{u} (Fin δ.dim → ℂ) ≃ₗ[ℂ] (Fin δ.dim → ℂ) := ULift.moduleEquiv
  letI : FiniteDimensional ℂ T.V := Module.Finite.equiv e.symm
  obtain ⟨v, hv, hcart, hpos⟩ := P.compactTypePairLift_highest hC D δ _ hδ
  obtain ⟨ε⟩ := Q.compactLeviDeterminantLine_nonempty_scalarEquiv hC
  letI := C.rightBottomLayer_compactHom_map_isIso Eₐ.summand Eₐ.internal Eₐ.finite
    Eₗ.summand Eₗ.internal Eₗ.finite Eₐ.trivial Eₐ.trivial_eq Eₗ.trivial Eₗ.trivial_eq
    ε Z lam hχ τ ξ hτ hτocc T (P.compactTypePairLift_irreducible hC δ) v hv hcart hpos
  exact (ConcreteCategory.bijective_of_isIso (((linearCoyoneda ℂ _).obj (Opposite.op T)).map
    (Q.rightCohomologicalInductionBottomLayerMap hC Z hB))).surjective

/-- Each determinant-shifted compact multiplicity is in the image of
right compact cohomology applied to the irreducible ordinary comparison
module. The ordinary module is independent of the chosen compact type. -/
theorem derivedIrreducibleOrdinaryComparison_compactHom_surjective
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (Z : GKModule.{u} Q.leviPair) (hZ : Z.IsIrreducible)
    (lam : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    (s : ℂ) (hs : ∀ v, (Q.normalizedLevi Z).action Q.gradingInLevi v = s • v) :
    let H := intertwinerImage (Q.normalizedOppositeToCoinduced Z)
    let ResK := restrictLieFunctor P.k.incl (P.compactLiePair_inclusion C.ambientPoints)
      (P.compactLiePair_adjoint C.ambientPoints)
    H.IsIrreducible ∧ ∀ (δ : CompactType A₀) (τ : LeviCompactType B) (ξ : C.Weight),
      D.IsHighestWeight δ (ξ + C.noncompactShift) → C.IsLeviHighestWeight τ ξ → τ.Occurs Z.coaction →
      Function.Surjective (fun k : P.compactTypePairLift C.ambientPoints δ ⟶ (ResK).obj ((R).obj H) ↦
        k ≫ (ResK).map ((R).map (Q.ordinaryComparisonImageInclusion Z))) := by
  refine ⟨Q.normalizedOppositeComparisonImage_isIrreducible_of_scalar Z C.ambientPoints s hs hZ, ?_⟩
  intro δ τ ξ hδ hτ hτocc
  exact Q.derivedOrdinaryComparisonImage_compactHom_surjective C.ambientPoints C.leviPoints Z
    (P.compactTypePairLift C.ambientPoints δ) (C.shiftedBottomLayer_surjective Eₐ Eₗ Z lam hχ δ τ ξ hδ hτ hτocc)

/-- Inclusion of the comparison image retains the entire compact
multiplicity space of every dominant determinant shift. -/
theorem comparisonImage_compactHom_bijective_of_highestWeight
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (Z : GKModule.{u} Q.leviPair)
    (lam : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    (δ : CompactType A₀) (τ : LeviCompactType B) (ξ : C.Weight)
    (hδ : D.IsHighestWeight δ (ξ + C.noncompactShift))
    (hτ : C.IsLeviHighestWeight τ ξ) (hτocc : τ.Occurs Z.coaction) :
    let ResK := restrictLieFunctor P.k.incl (P.compactLiePair_inclusion C.ambientPoints)
      (P.compactLiePair_adjoint C.ambientPoints)
    let f := (R).map (Q.normalizedOppositeToCoinduced Z)
    let i : J Z ⟶ Q.rightCohomologicalInduction Q.degree Z :=
      ofMap (linearImage f).inclusion (linearImage f).inclusion_intertwines
    Function.Bijective (fun k : P.compactTypePairLift C.ambientPoints δ ⟶ (ResK).obj (J Z) ↦
      k ≫ ResK.map i) := by
  exact Q.comparisonImage_compactHom_bijective_of_bottomLayer_surjective
    C.ambientPoints C.leviPoints Z (P.compactTypePairLift C.ambientPoints δ)
    (C.shiftedBottomLayer_surjective Eₐ Eₗ Z lam hχ δ τ ξ hδ hτ hτocc)

/-- The full multiplicity of a shifted compact type in the comparison
image equals the corresponding compact Levi multiplicity. -/
theorem exists_comparisonImageMultiplicityEquiv_leviMultiplicity
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (Z : GKModule.{u} Q.leviPair)
    (lam : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    (δ : CompactType A₀) (τ : LeviCompactType B) (ξ : C.Weight)
    (hδ : D.IsHighestWeight δ (ξ + C.noncompactShift))
    (hτ : C.IsLeviHighestWeight τ ξ) (hτocc : τ.Occurs Z.coaction) :
    letI := δ.action; letI := (J Z).coaction; letI := τ.action; letI := Z.coaction
    Nonempty (Hom ℂ A (Fin δ.dim → ℂ) (J Z).V ≃ₗ[ℂ] Hom ℂ B (Fin τ.dim → ℂ) Z.V) := by
  let hC := C.ambientPoints
  let T := P.compactTypePairLift hC δ
  let ResK := restrictLieFunctor P.k.incl (P.compactLiePair_inclusion hC)
    (P.compactLiePair_adjoint hC)
  let W := Q.rightCohomologicalInduction Q.degree Z
  let f := (R).map (Q.normalizedOppositeToCoinduced Z)
  let i : J Z ⟶ W := ofMap (linearImage f).inclusion (linearImage f).inclusion_intertwines
  let p : (T ⟶ (ResK).obj (J Z)) →ₗ[ℂ] (T ⟶ (ResK).obj W) :=
    { toFun := fun k ↦ k ≫ ResK.map i
      map_add' := fun _ _ ↦ by rw [Preadditive.add_comp]
      map_smul' := fun _ _ ↦ by rw [Linear.smul_comp] <;> rfl }
  have hbij : Function.Bijective p :=
    C.comparisonImage_compactHom_bijective_of_highestWeight Eₐ Eₗ Z lam hχ δ τ ξ hδ hτ hτocc
  letI := Eₐ.decidable
  letI := Eₗ.decidable
  have hAmbientPair := C.exists_ambientMultiplicityEquiv_leviMultiplicity
    Eₐ.summand Eₐ.internal Eₐ.finite Eₗ.summand Eₗ.internal Eₗ.finite Eₐ.trivial Eₐ.trivial_eq
    Eₗ.trivial Eₗ.trivial_eq Z lam hχ δ τ ξ hδ hτ hτocc
  obtain ⟨eZ⟩ := hAmbientPair
  exact ⟨(C.compactLiftHomEquiv δ (J Z)).symm.trans
    ((LinearEquiv.ofBijective p hbij).trans ((C.compactLiftHomEquiv δ W).trans eZ))⟩

/-- If the comparison image is irreducible, the prescribed multiplicity
identifies that image with the selected constituent. -/
theorem exists_selectedComparisonImageIso_of_irreducible
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (Z : GKModule.{u} Q.leviPair) (hJ : (J Z).IsIrreducible)
    (lam : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    {V : Type u} [AddCommGroup V] [Module ℂ V] (X : HarishChandraAction P V)
    (δ : CompactType A₀) (τ : LeviCompactType B) (ξ : C.Weight)
    (hδ : D.IsHighestWeight δ (ξ + C.noncompactShift))
    (hτ : C.IsLeviHighestWeight τ ξ) (hτocc : τ.Occurs Z.coaction)
    (hselect : ∀ Y : GKModule.{u} P.pairCoordinates, Y.IsIrreducible →
      GKModule.IsSubquotient Y (Q.rightCohomologicalInduction Q.degree Z) →
      δ.Occurs Y.coaction → Nonempty (X.toGKModule ≅ Y)) :
    Nonempty (X.toGKModule ≅ J Z) := by
  let f := (R).map (Q.normalizedOppositeToCoinduced Z)
  let i : J Z ⟶ Q.rightCohomologicalInduction Q.degree Z :=
    ofMap (linearImage f).inclusion (linearImage f).inclusion_intertwines
  apply hselect (J Z) hJ ⟨J Z, i, 𝟙 (J Z), Subtype.val_injective, fun x ↦ ⟨x, rfl⟩⟩
  letI := δ.action; letI := (J Z).coaction; letI := τ.action; letI := Z.coaction
  have hComparisonEquiv := C.exists_comparisonImageMultiplicityEquiv_leviMultiplicity
    Eₐ Eₗ Z lam hχ δ τ ξ hδ hτ hτocc
  obtain ⟨e⟩ := hComparisonEquiv
  obtain ⟨g, hg⟩ := hτocc
  refine ⟨e.symm g, fun h ↦ hg ?_⟩
  have he : e.symm g = 0 := Hom.ext (fun u ↦ LinearMap.congr_fun h u)
  have hg₀ : g = 0 := e.symm.injective (he.trans e.symm.map_zero.symm)
  exact congrArg Hom.toLinearMap hg₀

/-- The comparison-image identification transports entire compact
multiplicity spaces to the selected ambient irreducible. -/
theorem selected_shifted_multiplicity_eq_of_comparisonImageIso
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (Z : GKModule.{u} Q.leviPair)
    (lam : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    {V : Type u} [AddCommGroup V] [Module ℂ V] (X : HarishChandraAction P V)
    (e : X.toGKModule ≅ J Z)
    (δ : CompactType A₀) (τ : LeviCompactType B) (ξ : C.Weight)
    (hδ : D.IsHighestWeight δ (ξ + C.noncompactShift))
    (hτ : C.IsLeviHighestWeight τ ξ) (hτocc : τ.Occurs Z.coaction) :
    letI := δ.action; letI := X.compactAction; letI := τ.action; letI := Z.coaction
    Module.finrank ℂ (Hom ℂ B (Fin τ.dim → ℂ) Z.V) =
      Module.finrank ℂ (Hom ℂ A (Fin δ.dim → ℂ) V) := by
  letI := δ.action; letI := X.compactAction; letI := (J Z).coaction
  letI := τ.action; letI := Z.coaction
  let p := postcompose (U := Fin δ.dim → ℂ) (toComoduleHom (morphism_intertwines e.hom))
  have hp : Function.Bijective p :=
    ⟨postcompose_injective _ (injective_of_mono e.hom),
      postcompose_surjective C.ambient_isLinearlyReductive _ (surjective_of_epi e.hom)⟩
  have hComparisonDim := C.exists_comparisonImageMultiplicityEquiv_leviMultiplicity
    Eₐ Eₗ Z lam hχ δ τ ξ hδ hτ hτocc
  obtain ⟨eZ⟩ := hComparisonDim
  exact ((LinearEquiv.ofBijective p hp).trans eZ).finrank_eq.symm

/-- A matched compact type occurring in normalized cohomological induction
already occurs in the image of the canonical derived comparison. -/
theorem comparisonImage_occurs_of_highestWeight
    (Eₐ : FiniteCoalgebraDecomposition (ℂ ⊗[ℝ] A₀)) (Eₗ : FiniteCoalgebraDecomposition B)
    (Z : GKModule.{u} Q.leviPair)
    (lam : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    (δ : CompactType A₀) (τ : LeviCompactType B) (ξ : C.Weight)
    (hδ : D.IsHighestWeight δ (ξ + C.noncompactShift))
    (hτ : C.IsLeviHighestWeight τ ξ) (hτocc : τ.Occurs Z.coaction)
    (hδocc : δ.Occurs (Q.rightCohomologicalInduction Q.degree Z).coaction) :
    δ.Occurs (intertwinerImage
      ((zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
        Q.restriction.toCoalgHom.toLinearMap Q.degree).map
          (Q.normalizedOppositeToCoinduced Z))).coaction := by
  exact Q.comparisonImage_occurs_of_bottomLayer_surjective C.ambientPoints C.leviPoints Z δ hδocc
    (C.shiftedBottomLayer_surjective Eₐ Eₗ Z lam hχ δ τ ξ hδ hτ hτocc)

end ClassicalFPP.BottomLayerCartan
