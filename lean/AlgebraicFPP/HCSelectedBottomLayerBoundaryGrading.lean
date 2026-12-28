import ClassicalFPP.SelectedBottomLayerBoundaryGrading
import AlgebraicFPP.HCForms
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCSelectedCompactTypeHom

noncomputable section

open CategoryTheory Opposite Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

universe u

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  (C : BottomLayerCartan D Q)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "hC" => C.ambientPoints
local notation "hB" => C.leviPoints
local notation "tGrading" => C.tangent C.compactGrading
local notation "R" => restrictLieFunctor P.k.incl (P.compactLiePair_inclusion hC)
  (P.compactLiePair_adjoint hC)

set_option maxHeartbeats 1500000 in
/-- Every compact highest weight of the selected constituent has real
grading at least the determinant-shifted inducing grading. With
equality, it comes from an occurring Levi highest weight. -/
theorem selected_highestWeight_grading_bound_and_inverse_at_equality_hc
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (Z : Representations.{u} Q.leviPair) {X : Langlands.HarishChandra.HC.{u} ρX.pair}
    (F : ABPTV.BottomLayerSubquotient Q Z X)
    (s : ℂ) (hs : ∀ z, (Q.normalizedLevi Z).action Q.gradingInLevi z = s • z)
    (δ : CompactType A₀) (η : C.Weight) (hδ : D.IsHighestWeight δ η)
    (hocc : δ.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction) :
    s.re ≤ (η C.compactGrading).re + (Q.compactRadicalTrace hC hB tGrading).re ∧
      ((η C.compactGrading).re + (Q.compactRadicalTrace hC hB tGrading).re ≤ s.re →
        ∃ τ ξ, τ.Occurs Z.coaction ∧ C.IsLeviHighestWeight τ ξ ∧ η = ξ + C.noncompactShift) := by
  letI := Eₐ.decidable
  letI := Eₗ.decidable
  let I := Q.rightCohomologicalInduction Q.degree Z
  let T := P.compactTypePairLift hC δ
  let e : T.V ≃ₗ[ℂ] (Fin δ.dim → ℂ) := ULift.moduleEquiv
  letI : FiniteDimensional ℂ T.V := Module.Finite.equiv e.symm
  have hcompactMap := C.exists_selectedCompactTypeHom_hc Z F δ hocc
  obtain ⟨k, hk⟩ := hcompactMap
  obtain ⟨v, hv, hcart, hpos⟩ := P.compactTypePairLift_highest hC D δ η hδ
  have hT := P.compactTypePairLift_irreducible hC δ
  have hdetLine := Q.compactOppositeDeterminantScalarEquiv_nonempty hC hB
  obtain ⟨φ⟩ := hdetLine
  let ε := Q.compactLeviOppositeDualDeterminant hC hB φ
  refine ⟨le_of_not_gt (fun h ↦ hk ?_), fun hgr ↦ ?_⟩
  · exact C.rightCohomologicalInduction_compactHom_eq_zero_of_grading_lt
      Eₐ.summand Eₐ.internal Eₐ.finite Eₗ.summand Eₗ.internal Eₗ.finite
      Eₐ.trivial Eₐ.trivial_eq Eₗ.trivial Eₗ.trivial_eq ε
      Z s hs η h T hT v hv hcart hpos k
  · letI : EnoughProjectives (Representations.{u} (Q.compactLieAtLeviGroup hC)) :=
      PairHecke.enoughProjectives Eₗ.summand Eₗ.internal Eₗ.finite
        (Q.compactLieAtLeviGroup_preservesBracket hC)
    have hshiftedTypeData :=
      C.compactPair_exists_determinantUntwistedLeviType T hT η v hv hcart hpos
    obtain ⟨τ, ξ, hτ, hshift, _⟩ := hshiftedTypeData
    have hcompactInducing := C.exists_compactBottomLayer_inducingMultiplicityEquiv
      Eₐ.summand Eₐ.internal Eₐ.finite Eₗ.summand Eₗ.internal Eₗ.finite
      Eₐ.trivial Eₐ.trivial_eq Eₗ.trivial Eₗ.trivial_eq φ Z τ ξ hτ T hT v hv
      (fun H ↦ hshift ▸ hcart H) hpos
    obtain ⟨E⟩ := hcompactInducing
    have hmiddleCoefficient := Q.exists_bernsteinZuckermanMiddle_compactCoefficientNatIso
      Eₐ.summand Eₐ.internal Eₐ.finite Eₗ.summand Eₗ.internal Eₗ.finite
      hC hB Eₐ.trivial Eₐ.trivial_eq Eₗ.trivial Eₗ.trivial_eq ε
    obtain ⟨J, _⟩ := hmiddleCoefficient
    let G := (linearCoyoneda ℂ _).obj (op T)
    let b := Q.rightCohomologicalInductionBottomLayerMap hC Z hB
    haveI : IsIso (G.map b) :=
      C.rightBottomLayer_compactHom_map_isIso_of_grading_le
        Eₐ.summand Eₐ.internal Eₐ.finite Eₗ.summand Eₗ.internal Eₗ.finite
        Eₐ.trivial Eₐ.trivial_eq Eₗ.trivial Eₗ.trivial_eq ε
        Z s hs η hgr T hT v hv hcart hpos
    let E₀ := G.mapIso (J.app (Q.oppositeInducedCompactSubmodule hC Z).asGK) ≪≫ asIso (G.map b)
    let E₁ := E₀.symm.toLinearEquiv.trans E
    let _ := τ.action
    let _ := Z.coaction
    refine ⟨τ, ξ, ⟨E₁ k, fun hz ↦ hk ?_⟩, hτ, hshift⟩
    apply E₁.injective
    exact (Hom.ext (LinearMap.congr_fun hz)).trans E₁.map_zero.symm

/-- At the least grading, the normalized compact highest weights of
the selected constituent recover their inducing highest weights. -/
theorem selected_highestWeight_inverse_of_prescribed_grading_bound_hc
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (Z : Representations.{u} Q.leviPair) {X : Langlands.HarishChandra.HC.{u} ρX.pair} (F : ABPTV.BottomLayerSubquotient Q Z X)
    (lam : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    (τ : LeviCompactType B) (ξ : C.Weight)
    (hτ : C.IsLeviHighestWeight τ ξ) (hτocc : τ.Occurs Z.coaction)
    (μ : C.Weight) (hshift : μ = ξ + C.noncompactShift)
    (δ : CompactType A₀) (η : C.Weight)
    (hδ : D.IsHighestWeight δ η) (hocc : δ.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction)
    (hgrade : (η C.compactGrading).re ≤ (μ C.compactGrading).re) :
    ∃ σ ζ, σ.Occurs Z.coaction ∧ C.IsLeviHighestWeight σ ζ ∧ η = ζ + C.noncompactShift := by
  have hs := C.normalizedLevi_grading_of_occurring_highestWeight Z lam hχ τ ξ hτ hτocc
  apply (C.selected_highestWeight_grading_bound_and_inverse_at_equality_hc Eₐ Eₗ Z F _ hs δ η hδ hocc).2
  rw [C.determinantTrace_eq_compactRadicalTrace_add_noncompactShift]
  rw [hshift, LinearMap.add_apply, Complex.add_re] at hgrade
  simp only [Complex.add_re]
  linarith



/-- An occurring ambient type with the prescribed \(\lambda_a\) projection
comes from an occurring Levi type. The Levi projection of the unshifted
highest weight is the prescribed translated \(\lambda_a\). -/
theorem selected_highestWeight_inverse_of_same_lambdaA_hc
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (Z : Representations.{u} Q.leviPair) {X : Langlands.HarishChandra.HC.{u} ρX.pair} (F : ABPTV.BottomLayerSubquotient Q Z X)
    (lam : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    (τ : LeviCompactType B) (ξ : C.Weight)
    (hτ : C.IsLeviHighestWeight τ ξ) (hτocc : τ.Occurs Z.coaction)
    (μ : C.Weight) (hshift : μ = ξ + C.noncompactShift)
    (δ : CompactType A₀) (η «λ» : C.Weight)
    (hδ : D.IsHighestWeight δ η) (hocc : δ.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction)
    (hμ : C.IsLambdaA μ «λ») (hη : C.IsLambdaA η «λ»)
    (hq : C.ContainsLambdaAParabolic «λ») :
    ∃ σ ζ, σ.Occurs Z.coaction ∧ C.IsLeviHighestWeight σ ζ ∧
      η = ζ + C.noncompactShift ∧
      C.IsLeviLambdaA ζ («λ» - Q.rhoU.comp C.includeCompact) := by
  have hgr := C.grading_eq_of_same_lambdaA μ η «λ» hμ hη hq
  have hprojectedTypeData :=
    C.selected_highestWeight_inverse_of_prescribed_grading_bound_hc Eₐ Eₗ Z F lam hχ τ ξ
      hτ hτocc μ hshift δ η hδ hocc (by rw [hgr])
  obtain ⟨σ, ζ, hσ, hζ, he⟩ := hprojectedTypeData
  exact ⟨σ, ζ, hσ, hζ, he, C.isLeviLambdaA_of_weightShift η ζ «λ» hη hq he⟩

private theorem selected_nilradicalSubquotient_transfer_of_compactBound_hc
    (Z : Representations.{u} Q.leviPair) (hZ : Z.IsIrreducible) {X : Langlands.HarishChandra.HC.{u} ρX.pair}
    (F : ABPTV.BottomLayerSubquotient Q Z X)
    (δ : CompactType A₀) (τ : LeviCompactType B) (hτocc : τ.Occurs Z.coaction)
    (bound : C.Weight → Prop)
    (hbound : ∀ (σ : CompactType A₀) η,
      σ.Occurs (Q.rightCohomologicalInduction Q.degree Z).coaction →
      D.IsHighestWeight σ η → bound η)
    (hexclusion : ∀ M : Representations.{u} P.pairCoordinates,
      (∀ (σ : CompactType A₀) η, σ.Occurs M.coaction → D.IsHighestWeight σ η → bound η) →
      ¬ δ.Occurs M.coaction →
      ¬ τ.Occurs (Q.nilradicalCohomology hB M Q.noncompactRadicalDegree).coaction)
    (hm : letI := δ.action
      letI := F.source.coaction
      letI := (Q.rightCohomologicalInduction Q.degree Z).coaction
      letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
      Function.Surjective (postcompose (U := Fin δ.dim → ℂ)
        (toComoduleHom (morphism_intertwines F.inclusion))) ∧
      Function.Injective (postcompose (U := Fin δ.dim → ℂ)
        (toComoduleHom (morphism_intertwines F.quotient))))
    (hsub : Representations.IsSubquotient Z
      (Q.nilradicalCohomology hB (Q.rightCohomologicalInduction Q.degree Z) Q.noncompactRadicalDegree)) :
    Representations.IsSubquotient Z (Q.nilradicalCohomology hB (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) Q.noncompactRadicalDegree) := by
  let I := Q.rightCohomologicalInduction Q.degree Z
  let K := (linearKernel F.quotient).asGK
  let L := (linearImage F.inclusion).quotientGK
  let i := kernelInclusion F.quotient
  let p := cokernelProjection F.inclusion
  have hinflate (σ : CompactType A₀) {U W : Representations.{u} P.pairCoordinates}
      (a : U ⟶ W) (ha : Function.Injective (linearMap a)) (ho : σ.Occurs U.coaction) :
      σ.Occurs W.coaction := by
    letI := σ.action
    letI := U.coaction
    letI := W.coaction
    obtain ⟨f, hf⟩ := ho
    refine ⟨(toComoduleHom (morphism_intertwines a)).comp f, fun hz ↦ hf (LinearMap.ext (fun v ↦ ?_))⟩
    apply ha
    exact (LinearMap.congr_fun hz v).trans (map_zero (linearMap a)).symm
  have hlift (σ : CompactType A₀) {U W : Representations.{u} P.pairCoordinates}
      (a : U ⟶ W) (ha : Function.Surjective (linearMap a)) (ho : σ.Occurs W.coaction) :
      σ.Occurs U.coaction := by
    letI := σ.action
    letI := U.coaction
    letI := W.coaction
    obtain ⟨f, hf⟩ := ho
    have hsourceSurj := postcompose_surjective C.ambient_isLinearlyReductive
      (toComoduleHom (morphism_intertwines a)) ha f
    obtain ⟨g, hg⟩ := hsourceSurj
    refine ⟨g, fun hz ↦ hf ?_⟩
    have hg₀ : g = 0 := Hom.ext (LinearMap.congr_fun hz)
    rw [hg₀, map_zero] at hg
    exact congrArg Hom.toLinearMap hg.symm
  have hKbound : ∀ (σ : CompactType A₀) η, σ.Occurs K.coaction →
      D.IsHighestWeight σ η → bound η :=
    fun σ η ho hη ↦ hbound σ η
      (hinflate σ F.inclusion F.injective (hinflate σ i (kernelInclusion_injective _) ho)) hη
  have hLbound : ∀ (σ : CompactType A₀) η, σ.Occurs L.coaction →
      D.IsHighestWeight σ η → bound η :=
    fun σ η ho hη ↦ hbound σ η (hlift σ p (cokernelProjection_surjective _) ho) hη
  have hKabs : ¬ δ.Occurs K.coaction := by
    letI := δ.action
    letI := K.coaction
    letI := F.source.coaction
    letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
    let j := toComoduleHom (morphism_intertwines i)
    let q := toComoduleHom (morphism_intertwines F.quotient)
    rintro ⟨f, hf⟩
    have hkill : postcompose q (j.comp f) = 0 := by
      ext v
      exact DFunLike.congr_fun (congrArg linearMap (kernelInclusion_comp F.quotient)) (f v)
    have hj : j.comp f = 0 := hm.2 (hkill.trans (map_zero (postcompose q)).symm)
    apply hf
    refine LinearMap.ext fun v ↦ ?_
    apply kernelInclusion_injective F.quotient
    exact (DFunLike.congr_fun hj v).trans (map_zero (linearMap i)).symm
  have hLabs : ¬ δ.Occurs L.coaction := by
    letI := δ.action
    letI := I.coaction
    letI := L.coaction
    letI := F.source.coaction
    rintro ⟨f, hf⟩
    let p₀ := toComoduleHom (morphism_intertwines p)
    let i₀ := toComoduleHom (morphism_intertwines F.inclusion)
    have hquotientSurj := postcompose_surjective C.ambient_isLinearlyReductive p₀
      (cokernelProjection_surjective F.inclusion) f
    obtain ⟨g, hg⟩ := hquotientSurj
    obtain ⟨a, ha⟩ := hm.1 g
    rw [← ha] at hg
    change p₀.comp (i₀.comp a) = f at hg
    rw [← Hom.comp_assoc] at hg
    have hzero : p₀.comp i₀ = 0 := by
      ext v
      exact DFunLike.congr_fun (congrArg linearMap (comp_cokernelProjection F.inclusion)) v
    rw [hzero, Hom.zero_comp] at hg
    exact hf (congrArg Hom.toLinearMap hg.symm)
  have hK := hexclusion K hKbound hKabs
  have hL := hexclusion L hLbound hLabs
  letI := τ.action
  let U := ULift.{u} (Fin τ.dim → ℂ)
  let eU : U ≃ₗ[ℂ] (Fin τ.dim → ℂ) := ULift.moduleEquiv
  letI : FiniteDimensional ℂ U := Module.Finite.equiv eU.symm
  letI : TauCeti.Comodule ℂ B U := transport τ.action eU
  let down := transportHom τ.action eU
  let up := comoduleInverse eU down.map_coact
  have hvanish (M : Representations.{u} P.pairCoordinates)
      (ho : ¬ τ.Occurs (Q.nilradicalCohomology hB M Q.noncompactRadicalDegree).coaction) :
      letI := ((Q.nilradicalCohomologyFunctor hB Q.noncompactRadicalDegree).obj M).coaction
      ∀ f : Hom ℂ B U
        ((Q.nilradicalCohomologyFunctor hB Q.noncompactRadicalDegree).obj M).V, f = 0 := by
    have hcohomologyFunctor := Q.nilradicalCohomologyFunctor_obj_iso hB M Q.noncompactRadicalDegree
    obtain ⟨e⟩ := hcohomologyFunctor
    letI := (Q.nilradicalCohomology hB M Q.noncompactRadicalDegree).coaction
    letI := ((Q.nilradicalCohomologyFunctor hB Q.noncompactRadicalDegree).obj M).coaction
    refine fun f ↦ ?_
    by_contra hf
    apply ho
    refine ⟨(toComoduleHom (morphism_intertwines e.inv)).comp (f.comp up), fun hz ↦ hf ?_⟩
    refine Hom.ext fun v ↦ ?_
    apply injective_of_mono e.inv
    have hv := LinearMap.congr_fun hz (eU v)
    change linearMap e.inv (f (eU.symm (eU v))) = 0 at hv
    rw [eU.symm_apply_apply] at hv
    exact hv.trans (map_zero (linearMap e.inv)).symm
  refine Q.nilradicalSubquotient_transfer hB (U := U) C.levi_isLinearlyReductive
      F.inclusion F.quotient F.injective F.surjective Q.noncompactRadicalDegree
      (hvanish L hL) (hvanish K hK) hZ ?_ hsub
  let _ := Z.coaction
  obtain ⟨f, hf⟩ := hτocc
  refine ⟨f.comp down, fun hz ↦ hf (LinearMap.ext fun v ↦ ?_)⟩
  obtain ⟨a, rfl⟩ := eU.surjective v
  exact DFunLike.congr_fun hz a

/-- Under the lower cost bound in the induced representation, full
prescribed compact multiplicity suffices for the selected quotient
to retain the inducing Levi subquotient in transverse cohomology. -/
theorem selected_nilradicalSubquotient_transfer_of_costBound_hc
    (Z : Representations.{u} Q.leviPair) (hZ : Z.IsIrreducible) {X : Langlands.HarishChandra.HC.{u} ρX.pair}
    (F : ABPTV.BottomLayerSubquotient Q Z X)
    (δ : CompactType A₀) (μ lambdaA : C.Weight)
    (hδ : D.IsHighestWeight δ μ) («hλ» : C.IsLambdaA μ lambdaA)
    (hq : C.ContainsLambdaAParabolic lambdaA)
    (τ : LeviCompactType B) (ξ : C.Weight)
    (hτ : C.IsLeviHighestWeight τ ξ) (hτocc : τ.Occurs Z.coaction)
    (hshift : μ = ξ + C.noncompactShift)
    (hbound : ∀ (σ : CompactType A₀) η,
      σ.Occurs (Q.rightCohomologicalInduction Q.degree Z).coaction →
      D.IsHighestWeight σ η → D.cost μ ≤ D.cost η)
    (hm : letI := δ.action
      letI := F.source.coaction
      letI := (Q.rightCohomologicalInduction Q.degree Z).coaction
      letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
      Function.Surjective (postcompose (U := Fin δ.dim → ℂ)
        (toComoduleHom (morphism_intertwines F.inclusion))) ∧
      Function.Injective (postcompose (U := Fin δ.dim → ℂ)
        (toComoduleHom (morphism_intertwines F.quotient))))
    (hsub : Representations.IsSubquotient Z
      (Q.nilradicalCohomology hB (Q.rightCohomologicalInduction Q.degree Z) Q.noncompactRadicalDegree)) :
    Representations.IsSubquotient Z (Q.nilradicalCohomology hB (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) Q.noncompactRadicalDegree) := by
  exact C.selected_nilradicalSubquotient_transfer_of_compactBound_hc Z hZ F δ τ hτocc
    (fun η ↦ D.cost μ ≤ D.cost η) hbound
    (fun M hb ha ↦ C.prescribedLeviCohomology_not_occurs_of_pairCostBound M
      C.ambient_isLinearlyReductive C.levi_isLinearlyReductive δ μ lambdaA
      hb ha hδ «hλ» hq τ ξ hτ hshift) hm hsub

/-- Every compact type in the selected constituent has grading at
least that of the shift of any occurring compact Levi type. -/
theorem selected_occurring_grading_ge_hc
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (Z : Representations.{u} Q.leviPair) {X : Langlands.HarishChandra.HC.{u} ρX.pair} (F : ABPTV.BottomLayerSubquotient Q Z X)
    (lam : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    (τ : LeviCompactType B) (ξ : C.Weight)
    (hτ : C.IsLeviHighestWeight τ ξ) (hτocc : τ.Occurs Z.coaction)
    (δ : CompactType A₀) (η : C.Weight) (hδ : D.IsHighestWeight δ η)
    (hocc : δ.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction) :
    ((ξ + C.noncompactShift) C.compactGrading).re ≤ (η C.compactGrading).re := by
  have hs := C.normalizedLevi_grading_of_occurring_highestWeight Z lam hχ τ ξ hτ hτocc
  have h := (C.selected_highestWeight_grading_bound_and_inverse_at_equality_hc
    Eₐ Eₗ Z F _ hs δ η hδ hocc).1
  rw [C.determinantTrace_eq_compactRadicalTrace_add_noncompactShift] at h
  simp only [LinearMap.add_apply, Complex.add_re] at h ⊢
  linarith

/-- The occurrence and full multiplicity of a compact Levi type in
transverse cohomology give the multiplicity of its determinant shift
in the selected constituent when the projected shift defines a
parabolic contained in the given one. -/
theorem selected_shifted_multiplicity_le_of_compatibleLambdaA_hc
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (Z : Representations.{u} Q.leviPair) {X : Langlands.HarishChandra.HC.{u} ρX.pair} (F : ABPTV.BottomLayerSubquotient Q Z X)
    (lam : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    (hsub : Representations.IsSubquotient Z
      (Q.nilradicalCohomology hB (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) Q.noncompactRadicalDegree))
    (τ : LeviCompactType B) (ξ «λ» : C.Weight)
    (hτ : C.IsLeviHighestWeight τ ξ) (hτocc : τ.Occurs Z.coaction)
    («hλ» : C.IsLambdaA (ξ + C.noncompactShift) «λ») (hq : C.ContainsLambdaAParabolic «λ»)
    (δ : CompactType A₀) (hδ : D.IsHighestWeight δ (ξ + C.noncompactShift)) :
    letI := τ.action; letI := Z.coaction; letI := δ.action; letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
    Module.finrank ℂ (Hom ℂ B (Fin τ.dim → ℂ) Z.V) ≤
      Module.finrank ℂ (Hom ℂ A (Fin δ.dim → ℂ) X.obj.V) := by
  let H := Q.nilradicalCohomology hB (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) Q.noncompactRadicalDegree
  letI := τ.action
  letI := Z.coaction
  letI := δ.action
  letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
  letI := H.coaction
  letI : Module.Finite ℂ (Hom ℂ A (Fin δ.dim → ℂ) X.obj.V) :=
    (ABPTV.admissible (P := P) ρX X) δ.dim δ.action δ.simple
  have hgradedMultiplicity := C.prescribedLeviCohomologyMultiplicity_subquotient_of_pairGradingBound
    (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) C.ambient_isLinearlyReductive C.levi_isLinearlyReductive
    δ (ξ + C.noncompactShift) «λ»
    (fun σ η ho hη ↦ C.selected_occurring_grading_ge_hc Eₐ Eₗ Z F lam hχ τ ξ hτ hτocc σ η hη ho)
    hδ «hλ» hq τ ξ hτ rfl
  obtain ⟨W, q, hsurj⟩ := hgradedMultiplicity
  let _ := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
  letI : AddCommGroup (Hom ℂ A (Fin δ.dim → ℂ) (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).V) :=
    Module.addCommMonoidToAddCommGroup ℂ
  letI : Module.Finite ℂ (Hom ℂ A (Fin δ.dim → ℂ) (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).V) :=
    (ABPTV.admissible (P := P) ρX X) δ.dim δ.action δ.simple
  letI : Module.Finite ℂ W := Module.Finite.of_injective W.subtype Subtype.val_injective
  letI : AddCommGroup (Hom ℂ B (Fin τ.dim → ℂ) H.V) := Module.addCommMonoidToAddCommGroup ℂ
  letI : Module.Finite ℂ (Hom ℂ B (Fin τ.dim → ℂ) H.V) :=
    Module.Finite.of_surjective q hsurj
  obtain ⟨S, i, p, hi, hp'⟩ := hsub
  letI := S.coaction
  let j₀ := postcompose (U := Fin τ.dim → ℂ) (toComoduleHom (morphism_intertwines i))
  let q₀ := postcompose (U := Fin τ.dim → ℂ) (toComoduleHom (morphism_intertwines p))
  have hj₀ : Function.Injective j₀ := postcompose_injective _ hi
  letI : Module.Finite ℂ (Hom ℂ B (Fin τ.dim → ℂ) S.V) :=
    Module.Finite.of_injective j₀ hj₀
  have hq₀ : Function.Surjective q₀ := postcompose_surjective C.levi_isLinearlyReductive _ hp'
  exact (LinearMap.finrank_le_finrank_of_surjective hq₀).trans
    ((LinearMap.finrank_le_finrank_of_injective hj₀).trans
      ((LinearMap.finrank_le_finrank_of_surjective hsurj).trans (Submodule.finrank_le W)))

/-- The occurrence and full multiplicity of a compact Levi type in
transverse cohomology give the multiplicity of its determinant shift
in the selected constituent, for weights with the prescribed projection. -/
theorem selected_shifted_multiplicity_le_of_leviLambdaA_hc
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (Z : Representations.{u} Q.leviPair) {X : Langlands.HarishChandra.HC.{u} ρX.pair} (F : ABPTV.BottomLayerSubquotient Q Z X)
    (lam : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    (hsub : Representations.IsSubquotient Z
      (Q.nilradicalCohomology hB (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) Q.noncompactRadicalDegree))
    (τ : LeviCompactType B) (ξ «λ» : C.Weight)
    (hτ : C.IsLeviHighestWeight τ ξ) (hτocc : τ.Occurs Z.coaction)
    (hξ : C.IsLeviLambdaA ξ («λ» - Q.rhoU.comp C.includeCompact))
    («hλ» : C.Dominant (fun _ ↦ True) «λ») (hq : C.ContainsLambdaAParabolic «λ»)
    (δ : CompactType A₀) (hδ : D.IsHighestWeight δ (ξ + C.noncompactShift)) :
    letI := τ.action; letI := Z.coaction; letI := δ.action; letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
    Module.finrank ℂ (Hom ℂ B (Fin τ.dim → ℂ) Z.V) ≤
      Module.finrank ℂ (Hom ℂ A (Fin δ.dim → ℂ) X.obj.V) :=
  C.selected_shifted_multiplicity_le_of_compatibleLambdaA_hc Eₐ Eₗ Z F lam hχ hsub τ ξ «λ» hτ hτocc
    (C.isLambdaA_of_leviLambdaA_of_weightShift ξ _ «λ» hξ rfl «hλ» hq).1 hq δ hδ

open scoped Classical in
/-- The multiplicity comparison for a compatible projected parameter
allows the full positive system to vary with the compact highest weight. -/
theorem selected_shifted_multiplicity_le_of_compatibleProjection_hc
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (Z : Representations.{u} Q.leviPair) (hZ : Z.IsIrreducible) {X : Langlands.HarishChandra.HC.{u} ρX.pair}
    (F : ABPTV.BottomLayerSubquotient Q Z X)
    (hsub : Representations.IsSubquotient Z
      (Q.nilradicalCohomology hB (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) Q.noncompactRadicalDegree))
    (τ : LeviCompactType B) (ξ ν : C.Weight)
    (hτ : C.IsLeviHighestWeight τ ξ) (hτocc : τ.Occurs Z.coaction)
    (hν : C.IsCompatibleLambdaA (ξ + C.noncompactShift) ν)
    (δ : CompactType A₀) (hδ : D.IsHighestWeight δ (ξ + C.noncompactShift)) :
    letI := τ.action; letI := Z.coaction; letI := δ.action; letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
    Module.finrank ℂ (Hom ℂ B (Fin τ.dim → ℂ) Z.V) ≤
      Module.finrank ℂ (Hom ℂ A (Fin δ.dim → ℂ) X.obj.V) := by
  obtain ⟨H, hreg, hc, hd, hp, hq⟩ := hν
  let E := C.fullCartanAtPositiveElement (C.includeCompact H) hreg
  have had (α : Q.C.h.root) (h : 0 < (α.1 (C.includeCompact H)).re) :
      0 ≤ (α.1 Q.grading).re := hq α (hp.1.2 α ((E.rootBase_isPos_iff α).mpr h))
  let Q' := C.originalParabolicAtPositiveElement H hreg had
  let C' := C.originalBottomLayerCartanAtPositiveElement H hreg had hc
  letI : (C.originalParabolicAtPositiveElement H hreg had).ambientPair.Presentation :=
    (inferInstance : Q.ambientPair.Presentation)
  let F' : ABPTV.BottomLayerSubquotient Q' Z X := ⟨F.source, F.inclusion, F.quotient, F.injective, F.surjective⟩
  have hρ : C'.rho (fun _ ↦ True) = (fullHalfSumFor (Q := Q) E.rootBase).comp C.includeCompact := by
    rw [← C'.rho_comp_includeCompact]
    exact congrArg (fun ρ : Module.Dual ℂ Q.C.h ↦ ρ.comp C.includeCompact)
      (C.fullCartanAtPositiveElement_rho (C.includeCompact H) hreg)
  have «hλ» : C'.IsLambdaA (ξ + C'.noncompactShift) ν := by
    refine ⟨⟨hd.1, fun α _ hα ↦ hd.2 α hα⟩, ?_⟩
    rw [hρ]
    exact ⟨⟨hp.1.1, fun α _ hα ↦ hp.1.2 α hα⟩,
      fun β hβ ↦ hp.2 β ⟨hβ.1, fun α hα ↦ hβ.2 α trivial hα⟩⟩
  obtain ⟨ψ, hψ⟩ := C'.exists_infinitesimalCharacter_of_leviIrreducible Z hZ
  obtain ⟨lam, hlam⟩ := Q'.exists_leviInfinitesimalParameter Z ψ hψ
  exact C'.selected_shifted_multiplicity_le_of_compatibleLambdaA_hc Eₐ Eₗ Z F' lam hlam hsub
    τ ξ ν hτ hτocc «hλ» hq δ hδ

/-- Full multiplicity of the prescribed compact type gives the transfer to
the selected constituent, with the grading bound from the actual
middle-degree induction. -/
theorem selected_nilradicalSubquotient_transfer_of_inductionGrading_hc
    (Z : Representations.{u} Q.leviPair) (hZ : Z.IsIrreducible) {X : Langlands.HarishChandra.HC.{u} ρX.pair}
    (F : ABPTV.BottomLayerSubquotient Q Z X)
    (δ : CompactType A₀) (μ lambdaA : C.Weight)
    (hδ : D.IsHighestWeight δ μ) («hλ» : C.IsLambdaA μ lambdaA)
    (hq : C.ContainsLambdaAParabolic lambdaA)
    (τ : LeviCompactType B) (ξ : C.Weight)
    (hτ : C.IsLeviHighestWeight τ ξ) (hτocc : τ.Occurs Z.coaction)
    (hshift : μ = ξ + C.noncompactShift)
    (param : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z param)
    (hm : letI := δ.action
      letI := F.source.coaction
      letI := (Q.rightCohomologicalInduction Q.degree Z).coaction
      letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
      Function.Surjective (postcompose (U := Fin δ.dim → ℂ)
        (toComoduleHom (morphism_intertwines F.inclusion))) ∧
      Function.Injective (postcompose (U := Fin δ.dim → ℂ)
        (toComoduleHom (morphism_intertwines F.quotient))))
    (hsub : Representations.IsSubquotient Z
      (Q.nilradicalCohomology hB (Q.rightCohomologicalInduction Q.degree Z) Q.noncompactRadicalDegree)) :
    Representations.IsSubquotient Z (Q.nilradicalCohomology hB (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) Q.noncompactRadicalDegree) := by
  have hbound := C.rightInduction_occurring_grading_ge Z param hχ
    τ ξ μ hτ hτocc hshift Q.degree
  exact C.selected_nilradicalSubquotient_transfer_of_compactBound_hc Z hZ F δ τ hτocc
    (fun η ↦ (μ C.compactGrading).re ≤ (η C.compactGrading).re) hbound
    (fun M hb ha ↦ C.prescribedLeviCohomology_not_occurs_of_pairGradingBound M
      C.ambient_isLinearlyReductive C.levi_isLinearlyReductive δ μ lambdaA
      hb ha hδ «hλ» hq τ ξ hτ hshift) hm hsub

end ClassicalFPP.BottomLayerCartan
