import ClassicalFPP.DegreeZeroSelectedComparison
import AlgebraicFPP.HCForms
import AlgebraicFPP.HCBottomLayer

/-! The selected comparison when the compact nilradical has dimension zero. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti.Comodule
open ClassicalFPP.Representations ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "r" => Q.compactPairRestriction
local notation "Res" => restrictCompactFunctor (r)
local notation "Γ" => zuckermanFunctor (Q := Q.ambientPair) P.preservesBracket
  Q.restriction.toCoalgHom.toLinearMap

end ClassicalFPP.ProperThetaStableParabolic

namespace ClassicalFPP.Representations

universe u

variable {A B g : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
  (r : GKCoordinates.CompactRestriction P Q)

local notation "Res" => restrictCompactFunctor r
local notation:max "Γ" hP:arg => zuckermanFunctor (Q := Q) hP r.coordinate.toCoalgHom.toLinearMap

end ClassicalFPP.Representations

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "r" => Q.compactPairRestriction
local notation "Res" => restrictCompactFunctor (r)
local notation "Γ" => zuckermanFunctor (Q := Q.ambientPair) P.preservesBracket
  Q.restriction.toCoalgHom.toLinearMap

local notation "R₀" => zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
  Q.restriction.toCoalgHom.toLinearMap 0

local notation "Rmid" => zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
  Q.restriction.toCoalgHom.toLinearMap Q.degree

/-- In compact degree zero, when the prescribed type occurs in the
canonical comparison image, the selected realization can use the whole
comparison image. Every bottom-layer vector in the comparison image
then passes through the same inclusion and the same selected quotient. -/
theorem exists_degreeZeroSelectedComparisonImage_hc
    (hC : AlgebraicPointsSeparate A) (hconn : ∀ e : A, e * e = e → e = 0 ∨ e = 1)
    (hdeg : Q.degree = 0) (Z : Representations.{u} Q.leviPair) (hZ : Z.IsIrreducible)
    (s : ℂ) (hs : ∀ v, (Q.normalizedLevi Z).action Q.gradingInLevi v = s • v)
    (X : Langlands.HarishChandra.HC.{u} ρX.pair)
    (δ : CompactType A₀)
    (hocc : δ.Occurs (intertwinerImage ((Rmid).map (Q.normalizedOppositeToCoinduced Z))).coaction)
    (hselect : ∀ Y : Representations.{u} P.pairCoordinates, Y.IsIrreducible →
      Representations.IsSubquotient Y (Q.rightCohomologicalInduction Q.degree Z) →
      δ.Occurs Y.coaction → Nonempty ((ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) ≅ Y)) :
    ∃ S : ABPTV.BottomLayerSubquotient Q Z X,
      LinearMap.range (linearMap S.inclusion) =
        LinearMap.range (linearMap ((Rmid).map (Q.normalizedOppositeToCoinduced Z))) ∧
      Function.Injective (linearMap S.quotient) := by
  let a := (Rmid).map (Q.normalizedOppositeToCoinduced Z)
  let H := intertwinerImage a
  have hH : H.IsIrreducible := by
    change (intertwinerImage ((Rmid).map (Q.normalizedOppositeToCoinduced Z))).IsIrreducible
    exact (congrArg (fun n ↦ (intertwinerImage
      ((zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
        Q.restriction.toCoalgHom.toLinearMap n).map
          (Q.normalizedOppositeToCoinduced Z))).IsIrreducible) hdeg).mpr
      (Q.degreeZeroComparisonImage_isIrreducible hC hconn hdeg Z hZ s hs)
  let m : H ⟶ Q.rightCohomologicalInduction Q.degree Z :=
    ofMap (linearImage a).inclusion (linearImage a).inclusion_intertwines
  have hm : Function.Injective (linearMap m) := Subtype.val_injective
  obtain ⟨e⟩ := hselect H hH ⟨H, m, 𝟙 H, hm, fun _ ↦ ⟨_, rfl⟩⟩ hocc
  let S : ABPTV.BottomLayerSubquotient Q Z X := ⟨H, m, e.inv, hm, surjective_of_epi e.inv⟩
  refine ⟨S, ?_, injective_of_mono e.inv⟩
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨z, rfl⟩ := intertwinerToImage_surjective a w
    exact ⟨z, rfl⟩
  · rintro ⟨w, rfl⟩
    exact ⟨linearMap (intertwinerToImage a) w, rfl⟩

end ClassicalFPP.ProperThetaStableParabolic

namespace ClassicalFPP.Representations.InvariantHermitianForm

open WithConv

universe u

variable {A B g : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
  (r : GKCoordinates.CompactRestriction P Q) {γP : PairConjugation P} {γQ : PairConjugation Q}
  {Y : Representations.{u} P}

end ClassicalFPP.Representations.InvariantHermitianForm

namespace ClassicalFPP.ProperThetaStableParabolic

open private map_action_eq_smul postcompose_coaction from ClassicalFPP.DegreeZeroSelectedComparison

open WithConv

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (Z : Representations.{u} Q.leviPair)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "L" => Q.normalizedLevi Z
local notation "I" => Q.oppositeInducedPair (L)
local notation "j" => compactLieInducedGenerator Q.oppositeParabolic (Q.normalizedOppositeAction Z)
local notation "a" => Q.normalizedOppositeToCoinduced Z
local notation "R" => zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
  Q.restriction.toCoalgHom.toLinearMap
local notation "Res" => restrictCompactFunctor Q.compactPairRestriction

variable (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

local notation "K" => Q.compactLieAtLeviGroup hC
local notation "ResK" => restrictLieFunctor P.k.incl
  (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)
local notation "ResM" => restrictLieFunctor P.k.incl
  (Q.compactLieAtLeviGroup_inclusion hC) (Q.compactLieAtLeviGroup_adjoint hC)
local notation "ResB" => restrictCompactFunctor (Q.compactLiePairRestriction hC)
local notation "RK" => zuckermanDerived (P.compactLiePair_preservesBracket hC)
  (Q.compactLieAtLeviGroup_preservesBracket hC) Q.restriction.toCoalgHom.toLinearMap
local notation "S" => Q.oppositeInducedCompactSubmodule hC Z

/-- In compact degree zero the selected constituent carries one form
realizing the full inducing form through the actual bottom-layer image. -/
theorem exists_degreeZeroSelectedForm_hc
    (hconn : ∀ e : A, e * e = e → e = 0 ∨ e = 1) (hdeg : Q.degree = 0)
    (hZ : Z.IsIrreducible) (s : ℂ) (hs : ∀ v, (L).action Q.gradingInLevi v = s • v)
    (X : Langlands.HarishChandra.HC.{u} ρX.pair) (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible)
    (δ : CompactType A₀)
    (hocc : δ.Occurs (intertwinerImage ((R Q.degree).map (a))).coaction)
    (hselect : ∀ Y : Representations.{u} P.pairCoordinates, Y.IsIrreducible →
      Representations.IsSubquotient Y (Q.rightCohomologicalInduction Q.degree Z) →
      δ.Occurs Y.coaction → Nonempty ((ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) ≅ Y))
    (hreal : P.AdjointDefinedOverReal) :
    ∃ (S₀ : ABPTV.BottomLayerSubquotient Q Z X) (J : Z.V →ₗ[ℂ] X.obj.V),
      Function.Injective (linearMap S₀.quotient) ∧ Function.Injective J ∧
      LinearMap.range J = ((ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).action (Q.grading : 𝔤)).eigenspace s ∧
      J.rTensor B ∘ₗ (L).coact = ((Res).obj (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X)).coact.comp J ∧
      (∀ v, J v ∈ S₀.bottomLayerImage hC hB) ∧
      ∀ (b : Z.InvariantHermitianForm (Q.leviPairConjugation hreal)), b.toForm.Nondegenerate →
        ∃ H : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).InvariantHermitianForm (P.pairCoordinatesConjugation hreal),
          H.toForm.Nondegenerate ∧ ∀ v w, H.toForm (J v) (J w) = b.toForm v w := by
  let f := (R Q.degree).map (a)
  let Y := intertwinerImage f
  let i : Y ⟶ Q.rightCohomologicalInduction Q.degree Z :=
    ofMap (linearImage f).inclusion (linearImage f).inclusion_intertwines
  have hi : Function.Injective (linearMap i) := Subtype.val_injective
  have hY : Y.IsIrreducible := by
    change (intertwinerImage ((R Q.degree).map (a))).IsIrreducible
    exact (congrArg (fun n ↦ (intertwinerImage ((R n).map (a))).IsIrreducible) hdeg).mpr
      (Q.degreeZeroComparisonImage_isIrreducible hC hconn hdeg Z hZ s hs)
  obtain ⟨e⟩ := hselect Y hY ⟨Y, i, 𝟙 Y, hi, fun _ ↦ ⟨_, rfl⟩⟩ hocc
  let S₀ : ABPTV.BottomLayerSubquotient Q Z X := ⟨Y, i, e.inv, hi, surjective_of_epi e.inv⟩
  obtain ⟨e₀, J₀, hj, hrange, hcol, hbottom, hcoeff⟩ :=
    Q.exists_degreeZeroComparisonImageEmbedding Z hC hB hconn hdeg s hs
  let J := (linearMap e.inv).comp J₀
  refine ⟨S₀, J, injective_of_mono e.inv, (injective_of_mono e.inv).comp hj, ?_, ?_, ?_, fun b hb ↦ ?_⟩
  · apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      have hv : J₀ v ∈ (Y.action (Q.grading : 𝔤)).eigenspace s := hrange ▸ ⟨v, rfl⟩
      apply Module.End.mem_eigenspace_iff.mpr
      exact map_action_eq_smul e.inv (Q.grading : 𝔤) (v := J₀ v) (Module.End.mem_eigenspace_iff.mp hv)
    · intro v hv
      have hv' : linearMap e.hom v ∈ (Y.action (Q.grading : 𝔤)).eigenspace s := by
        apply Module.End.mem_eigenspace_iff.mpr
        exact map_action_eq_smul e.hom (Q.grading : 𝔤) (v := v) (Module.End.mem_eigenspace_iff.mp hv)
      obtain ⟨w, hw⟩ := hrange.symm ▸ hv'
      exact ⟨w, (congrArg (linearMap e.inv) hw).trans
        (LinearMap.congr_fun (congrArg linearMap e.hom_inv_id) v)⟩
  · exact postcompose_coaction ((Res).map e.inv) (L).coaction J₀ hcol
  · intro v
    exact Submodule.mem_map.mpr ⟨J₀ v, hbottom v, rfl⟩
  obtain ⟨H₀, hH₀⟩ := Q.exists_ordinaryComparisonImageForm Z hB hreal b
  have hcoord : Function.Bijective Q.restriction :=
    ⟨Q.restriction_injective_of_degree_zero hC hconn hdeg, Q.restriction_surjective⟩
  let HY : Y.InvariantHermitianForm (P.pairCoordinatesConjugation hreal) :=
    InvariantHermitianForm.ofBijectiveCompactRestriction Q.compactPairRestriction hcoord
      (γQ := Q.ambientPairConjugation hreal)
      (fun _ ↦ rfl) (fun c ↦ (Q.compactLeviCoordinateConjugation_apply hreal c).symm)
      (H₀.pullback e₀.hom)
  let H := HY.pullback e.hom
  have he (v : Z.V) : linearMap e.hom (J v) = J₀ v :=
    LinearMap.congr_fun (congrArg linearMap e.inv_hom_id) (J₀ v)
  have hJ (v w : Z.V) : H.toForm (J v) (J w) = b.toForm v w := by
    change H₀.toForm (linearMap e₀.hom (linearMap e.hom (J v)))
      (linearMap e₀.hom (linearMap e.hom (J w))) = b.toForm v w
    rw [he, he, hcoeff, hcoeff]
    exact hH₀ v w
  have hH : H.toForm ≠ 0 := by
    intro hz
    letI := hZ.1
    obtain ⟨v, hv⟩ := exists_ne (0 : Z.V)
    apply hv
    apply hb.1 v
    intro w
    rw [← hJ, hz, LinearMap.zero_apply, LinearMap.zero_apply]
  exact ⟨H, InvariantHermitianForm.nondegenerate_of_irreducible_pair
    hC P.preservesBracket (show (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible from hX) H hH, hJ⟩

end ClassicalFPP.ProperThetaStableParabolic
