import ClassicalFPP.SelectedRelativeIrreducible
import ClassicalFPP.SectionFiveQuaternionicLemma51Transfer

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable {p q : ℕ}
local notation "ε" => signaturePlaneSign (Fin (p + 1)) (Fin (q + 1))
local notation "hε" => signaturePlaneSign_square (Fin (p + 1)) (Fin (q + 1))
local notation "P" => originalQuaternionicSymplecticCartanPair (p + 1) (q + 1)
local notation "D" => originalQuaternionicCompactWeightData (p + 1) (q + 1)
local notation "B" => quaternionicSiegelCompactLeviCoordinateAlgebra (p + 1) (q + 1)
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
private local instance : CommRing B := inferInstance
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification

variable (α : Weight (p + 1)) (β : Weight (q + 1)) (hα : Antitone α) (hβ : Antitone β)
  (i₀ : Fin (p + 1) ⊕ Fin (q + 1))
  {V : Type} [AddCommGroup V] [Module ℂ V]
  (X : HarishChandraAction (originalQuaternionicSymplecticCartanPair (p + 1) (q + 1)) V)
  (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (p + 1) (q + 1)))
  (hX : X.IsIrreducible)
  (hlow : (originalQuaternionicCompactWeightData (p + 1) (q + 1)).IsLowest X.compactAction δ)
  (hδ : (originalQuaternionicCompactWeightData (p + 1) (q + 1)).IsHighestWeight δ
    (originalQuaternionicRowWeight (p + 1) (q + 1) α β))

local notation "h23" => theorem23 (originalQuaternionicSymplecticCartanPair (p + 1) (q + 1))
local notation "C" => quaternionicSiegelBottomLayerCartan α β hα hβ i₀
local notation "I" => quaternionicSiegelBottomLayerInput α β hα hβ i₀ X δ hX hlow hδ
local notation "Q" => quaternionicSiegelProperParabolic (p + 1) (q + 1) α β hα hβ i₀
local notation "Z" => (I).selectedLevi h23
local notation "χ" => (Q).determinantPairCharacter
local notation "κ" => parabolicCharacterWeight (C) (χ)
local notation "T" => pairCharacterTwist (χ) (Z).inducing
local notation "Y" => quaternionicSelectedTwistedSiegelModule α β hα hβ i₀ X δ hX hlow hδ h23
local notation "Γ" => quaternionicSiegelUnitaryConjugation (p + 1) (q + 1) α β hα hβ i₀

/-- Lemma 5.1 when both rows are nonempty, for the actual selected Siegel representation. The form is chosen
before the signature context, the directions, and the permitted reversals. -/
theorem original_lemma51_positive_ranks (H : X.InvariantHermitianForm) (hH : H.Nondegenerate) :
    (∀ value ∈ sites α β, 1 / 2 ≤ content (sites α β) value) ∧
    ∃ K : (Y).InvariantHermitianForm Γ, K.toForm.Nondegenerate ∧
      QuaternionicLemma51Transfer α β hα hβ i₀ X δ hX hlow hδ h23 H K := by
  refine ⟨fun _ hB ↦ content_ge_half hα hβ hB, ?_⟩
  let hf := (BottomLayerInput.selectedLevi_hermiticity (I) h23).mp ⟨H, hH⟩
  let f := hf.choose
  have hfnondeg := hf.choose_spec
  let hK := exists_quaternionicSelectedTwistedSiegel_form α β hα hβ i₀ X δ hX hlow hδ h23 f
  let K := hK.choose
  have hKform := hK.choose_spec
  refine ⟨K, hKform.symm ▸ hfnondeg, ?_⟩
  intro F hγ hcompact
  let HY : (Y).InvariantHermitianForm F.conjugation := hγ.symm ▸ K
  have hforget {γ γ' : PairConjugation (originalQuaternionicSiegelPair (p + 1) (q + 1))}
      (he : γ = γ') (form : (Y).InvariantHermitianForm γ') :
      (he.symm ▸ form : (Y).InvariantHermitianForm γ).toForm = form.toForm := by cases he; rfl
  have hHY : HY.toForm = K.toForm := hforget hγ K
  have hform : ∀ x y : (Z).inducing.V, HY.toForm x y = f.toForm x y := by
    intro x y
    exact congrArg (fun form ↦ form x y) (hHY.trans hKform)
  have htransfer (a : Weight (p + 1)) (b : Weight (q + 1)) (ha : Antitone a) (hb : Antitone b)
      (hmin : ∃ σ : LeviCompactType B, (C).IsLeviLowest (T) σ
        (quaternionicUnitaryCoordinateWeight (p + 1) (q + 1) (quaternionicUnitaryWeight a b)))
      (direction : UnitaryDirection) (i : Fin (p + 1)) (j : Fin (q + 1))
      (hpos : F.PositiveOnModule (Y) HY (quaternionicUnitaryWeight a b))
      (hwit : F.DirectionalWitnessOnModule (Y) HY (quaternionicUnitaryWeight a b) direction i j)
      (hc : 1 < content (sites a b) (if direction = .plus then site b j else site a i)) :
      IndefiniteOn H.toForm (X.firstNoncompactLevel D) :=
    quaternionicSiegel_unitary_directional_transfer p q α β hα hβ i₀ X (I) h23
      a b ha hb hmin H hH f hfnondeg F hcompact HY hform direction i j hpos hwit hc
  constructor
  · have hcoords :
        Sum.elim (fun i : Fin (p + 1) ↦ (α i : ℂ) + ((p + 1) + 1 : ℕ))
          (fun j : Fin (q + 1) ↦ (β j : ℂ) + ((q + 1) + 1 : ℕ)) =
        Sum.elim (fun i : Fin (p + 1) ↦ ((quaternionicUnitaryWeight α β).top i : ℂ))
          (fun j : Fin (q + 1) ↦ ((quaternionicUnitaryWeight α β).bottom j : ℂ)) :=
      funext fun i ↦ by cases i <;> simp [quaternionicUnitaryWeight, Nat.cast_add, add_assoc] <;> ring
    have hw := congrArg (fun z ↦ originalQuaternionicCoordinateWeight (p + 1) (q + 1) z) hcoords
    have hmin : (C).IsLeviLowest (T) (characterTwistLeviType (χ).value (Z).lowestType)
        (quaternionicUnitaryCoordinateWeight (p + 1) (q + 1) (quaternionicUnitaryWeight α β)) :=
      (congrArg ((C).IsLeviLowest (T) (characterTwistLeviType (χ).value (Z).lowestType)) hw).mp
        (quaternionicSelectedSiegel_twisted_lowest α β hα hβ i₀ X δ hX hlow hδ h23)
    intro direction i j hpos hwit hc
    exact htransfer α β hα hβ ⟨_, hmin⟩ direction i j hpos hwit hc
  · intro M hM hrev d k hd hk hweight e
    refine ⟨F.actualModule_reversal_pairIso_iff (Y) hrev d k hd hk e, ?_⟩
    intro hx
    let hreversal := F.actualModule_permitted_reversal (Y) HY M hM hrev d k hd hk hx e
    let e' := hreversal.choose
    have hr := hreversal.choose_spec
    have hκ := hr.1.1
    have hsitesU : unitaryShiftedSites (d.reversed k).lowestWeight =
        unitaryShiftedSites (quaternionicUnitaryWeight α β) :=
      (unitaryParallelogram_reversed_shiftedSites d k hd hk).trans
        (congrArg unitaryShiftedSites hweight).symm
    let hrows := quaternionicUnitaryWeight_rows_of_shiftedSites α β (d.reversed k).lowestWeight hκ hsitesU
    let a := hrows.choose
    let b := hrows.choose_spec.choose
    have ha := hrows.choose_spec.choose_spec.1
    have hb := hrows.choose_spec.choose_spec.2.1
    have hw : quaternionicUnitaryWeight a b = (d.reversed k).lowestWeight := hrows.choose_spec.choose_spec.2.2.1
    have hsites := hrows.choose_spec.choose_spec.2.2.2
    let θ := quaternionicSiegelLeviType (p + 1) (q + 1) (F.compactType (d.reversed k).lowestWeight hκ)
    have ho : θ.Occurs (T).coaction :=
      (quaternionicSiegelLeviType_occurs (p + 1) (q + 1) α β hα hβ i₀ _ (T)).mpr hr.1.2.1
    have hh := quaternionicSiegelLeviType_highest (p + 1) (q + 1) α β hα hβ i₀ (C)
      (F.compactType (d.reversed k).lowestWeight hκ) (d.reversed k).lowestWeight (hcompact _ hκ)
    have hh' : (C).IsLeviHighestWeight θ
        (quaternionicUnitaryCoordinateWeight (p + 1) (q + 1) (quaternionicUnitaryWeight a b)) :=
      (congrArg (fun μ ↦ (C).IsLeviHighestWeight θ
        (quaternionicUnitaryCoordinateWeight (p + 1) (q + 1) μ)) hw).mpr hh
    have hmin := quaternionicSiegel_lowest_of_preserved_sites p q α β hα hβ i₀ X (I) h23 rfl
      H hH f hfnondeg a b ha hb hsites θ ho hh'
    refine ⟨e', a, b, ha, hb, hw, hsites, hmin.2, ?_⟩
    intro direction i j hpos hwit hc
    exact htransfer a b ha hb ⟨θ, hmin.1⟩ direction i j
      ((congrArg (fun μ ↦ F.PositiveOnModule (Y) HY μ) hw).mpr (hr.2.1.mp hpos))
      ((congrArg (fun μ ↦ F.DirectionalWitnessOnModule (Y) HY μ direction i j) hw).mpr ((hr.2.2 direction i j).mp hwit)) hc


end ClassicalFPP.SectionFive
