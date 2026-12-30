import ClassicalFPP.SectionFourTrivialPrescribedOppositeIso
import ClassicalFPP.AlgebraicKnappStein
import ClassicalFPP.SectionFourTrivialAssociatedOppositeTransport
import ClassicalFPP.SectionFourTrivialOppositeFlagCoordinates
import ClassicalFPP.SectionFourTrivialSplitMixedNormalization

noncomputable section

set_option quotPrecheck false

open CategoryTheory Representation LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

set_option maxHeartbeats 850000
set_option maxRecDepth 2200

variable {n m R j b : ℕ}

local notation "I" => @lemma47SplitBlockAxes R j b
local notation "J" => Lemma47SplitBlock R j b
local notation "Ax" => Fin n ⊕ Fin n
local notation "G" => LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "C" => compactSymplecticCoordinateAlgebra n
local notation:max "B" a:arg => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a
local notation "P" => originalSymplecticCartanPair n
local notation "κ" => complexPointHom C
local notation:max "ρ" c:arg => ((pointRepresentation c).comp κ)
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation:max "L" a:arg => lemma47SplitLeviPair a
local notation:max "q" a:arg => lemma47OriginalSplitParabolicLie n a
local notation:max "p" a:arg => lemma47OriginalSplitLeviProjection n a
local notation:max "N" a:arg => lemma47SplitNormalizedData a

private local instance : IsKilling ℝ G := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] G) := isKilling_complexification

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (d : Lemma47SplitBlock R j b → ℝ)
    (hd : ∀ i, 0 < d i) (he : Function.Injective d) (S : Finset (Fin b))

local notation "x" => lemma47SplitAxis I e d
local notation "E" => S.map (plateauTrivialLineAxis e)
local notation "slen" => (complementaryWallTimes x E).card
local notation:max "χ" t:arg => lemma47SplitDeterminantParameters x d t

variable
    (s : ComplementaryWallSequence (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) (S.map (plateauTrivialLineAxis e)))
    (href : ∀ u v : Fin n ⊕ Fin n,
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) v →
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) v)
    (Z : Representations (lemma47SplitLeviPair (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)))

local notation:max "T" t:arg => ((N x).parameterFunctor (χ t) (P).preservesBracket).obj Z
local notation:max "Std" t:arg v:arg a:arg =>
  prescribedComplementaryStandardModule e d hd he S s href Z t v a

variable (U : Z.V ≃ₗ[ℂ] Z.V)
    (hU : ∀ (X Y : lemma47OriginalSplitLeviLie n
        (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)) (v : Z.V),
      X.val = complexificationLieEquiv (originalSymplecticCartanPair n).theta Y.val →
        U (Z.action X v) = Z.action Y (U v))
    (hUc : Z.coact.comp U.toLinearMap =
      (U.toLinearMap.rTensor (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate
        (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d))).comp Z.coact)

section PairingTransport

variable {A g K gReal : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g]
    [LieAlgebra ℂ g] [Group K] {AP : GKCoordinates A g} [AP.Presentation]
    (points : K →* WithConv (A →ₐ[ℂ] ℂ))

local notation:max "ρ₀" action:arg => ((pointRepresentation action).comp points)

private def compactPointEquivOfPairIso {X Y : Representations AP} (D : X ≅ Y) :
    Representation.Equiv (ρ₀ X.coaction) (ρ₀ Y.coaction) := by
  let f := Representations.restrictMorphism points D.hom
  let g := Representations.restrictMorphism points D.inv
  have hfg : g.comp f = IntertwiningMap.id _ := by
    rw [← Representations.restrictMorphism_comp, D.hom_inv_id, Representations.restrictMorphism_id]
  have hgf : f.comp g = IntertwiningMap.id _ := by
    rw [← Representations.restrictMorphism_comp, D.inv_hom_id, Representations.restrictMorphism_id]
  let F : X.V ≃ₗ[ℂ] Y.V :=
    { f.toLinearMap with
      invFun := g
      left_inv := fun z ↦ DFunLike.congr_fun hfg z
      right_inv := fun z ↦ DFunLike.congr_fun hgf z }
  exact Representation.Equiv.mk F f.isIntertwining'

private theorem exists_mixedPairing_of_oppositeIso
    (ι : gReal → g) {X W Y : Representations AP}
    (D : W ≅ Y) (A : W.V →ₗ⋆[ℂ] X.V →ₗ[ℂ] ℂ)
    (f : Representation.Equiv (ρ₀ X.coaction) (ρ₀ W.coaction))
    (H : X.V →ₗ⋆[ℂ] X.V →ₗ[ℂ] ℂ)
    (hA : A.SeparatingLeft) (hH : H.IsSymm) (hp : ∀ u ≠ 0, 0 < (H u u).re)
    (hf : ∀ u z, A (f u) z = H u z)
    (hK : ∀ k y u, A (ρ₀ W.coaction k y) (ρ₀ X.coaction k u) = A y u)
    (hL : ∀ a y u, A (W.action (ι a) y) u + A y (X.action (ι a) u) = 0) :
    ∃ (B₀ : Y.V →ₗ⋆[ℂ] X.V →ₗ[ℂ] ℂ)
      (f' : Representation.Equiv (ρ₀ X.coaction) (ρ₀ Y.coaction))
      (H₀ : X.V →ₗ⋆[ℂ] X.V →ₗ[ℂ] ℂ),
      B₀.SeparatingLeft ∧ H₀.IsSymm ∧ (∀ u ≠ 0, 0 < (H₀ u u).re) ∧
      (∀ u z, B₀ (f' u) z = H₀ u z) ∧
      (∀ k y u, B₀ (ρ₀ Y.coaction k y) (ρ₀ X.coaction k u) = B₀ y u) ∧
      ∀ a y u, B₀ (Y.action (ι a) y) u + B₀ y (X.action (ι a) u) = 0 := by
  let F := compactPointEquivOfPairIso points D
  let B₀ := A.comp F.symm.toLinearEquiv.toLinearMap
  refine ⟨B₀, f.trans F, H, ?_, hH, hp, ?_, ?_, ?_⟩
  · intro y hy
    have hy₀ : F.symm y = 0 := hA (F.symm y) hy
    exact F.symm.injective (hy₀.trans F.symm.toLinearEquiv.map_zero.symm)
  · intro u z
    change A (F.symm (F (f u))) z = H u z
    rw [F.symm_apply_apply, hf]
  · intro k y u
    have hF : F.symm (ρ₀ Y.coaction k y) = ρ₀ W.coaction k (F.symm y) :=
      F.symm.toIntertwiningMap.isIntertwining _ _ k y
    change A (F.symm (ρ₀ Y.coaction k y)) (ρ₀ X.coaction k u) = A (F.symm y) u
    rw [hF]
    exact hK k (F.symm y) u
  · intro a y u
    let a₀ := ι a
    have hF : F.symm (Y.action a₀ y) = W.action a₀ (F.symm y) :=
      (Representations.morphism_intertwines D.inv).1 a₀ y
    change A (F.symm (Y.action a₀ y)) u + A (F.symm y) (X.action a₀ u) = 0
    rw [hF]
    exact hL a (F.symm y) u

end PairingTransport
set_option backward.isDefEq.respectTransparency.types false
set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

open private prescribedComplementaryNativeStage from
  ClassicalFPP.SectionFourTrivialPrescribedStageModules

set_option allowUnsafeReducibility true in
attribute [local reducible] prescribedComplementaryNativeStage prescribedComplementaryStandardModule
  prescribedFineDeterminantGrades prescribedComplementaryFlags prescribedFineCoefficient
set_option maxHeartbeats 1530000


include U hU hUc in
/-- The invariant mixed pairing on the prescribed opposite stage is
obtained from the pairing on the same parabolic at the negative
parameter by conjugation with the compact Cartan point. -/
theorem exists_prescribedComplementaryMixedPairing
    (b₀ : Z.V →ₗ⋆[ℂ] Z.V →ₗ[ℂ] ℂ)
    (hs : b₀.IsSymm) (hb : ∀ z ≠ 0, 0 < (b₀ z z).re)
    (hskew : ∀ (Y : lemma47SplitParabolicMatrixLie (S := ℝ) x) u v,
      b₀ (Z.action (p x (lemma47SplitRealParabolicTangent x Y)) u) v +
        b₀ u (Z.action (p x (lemma47SplitRealParabolicTangent x Y)) v) = 0)
    (t : J → ℂ) (v : ℂ) (ht : ∀ i, conj (plateauTrivialLineParameters S t v i) =
      plateauTrivialLineParameters S t v i) :
    let X := Std t v none
    let Y := Std t v (.some (Fin.last slen))
    ∃ (B₀ : Y.V →ₗ⋆[ℂ] X.V →ₗ[ℂ] ℂ)
      (f : Representation.Equiv (ρ X.coaction) (ρ Y.coaction))
      (H₀ : X.V →ₗ⋆[ℂ] X.V →ₗ[ℂ] ℂ),
      B₀.SeparatingLeft ∧ H₀.IsSymm ∧ (∀ u ≠ 0, 0 < (H₀ u u).re) ∧
      (∀ u z, B₀ (f u) z = H₀ u z) ∧
      (∀ k y u, B₀ (ρ Y.coaction k y) (ρ X.coaction k u) = B₀ y u) ∧
      ∀ (a : G) y u, B₀ (Y.action ((1 : ℂ) ⊗ₜ[ℝ] a) y) u +
        B₀ y (X.action ((1 : ℂ) ⊗ₜ[ℝ] a) u) = 0 := by
  intro X Y
  let t' := plateauTrivialLineParameters S t v
  refine (exists_prescribedComplementaryOppositeIso e d hd he S s href Z U hU hUc t v).elim
    fun D ↦ ?_
  refine (exists_splitStandard_algebraicMixedNormalization x d Z b₀ t' ht hs hb hskew).elim
    fun A hA ↦ ?_
  refine hA.elim fun f hf ↦ hf.elim fun H hH ↦ ?_
  exact exists_mixedPairing_of_oppositeIso κ (fun a : G ↦ (1 : ℂ) ⊗ₜ[ℝ] a)
    (X := T t') (W := T (-t')) (Y := Y) D A f H hH.1 hH.2.1 hH.2.2.1
    hH.2.2.2.1 hH.2.2.2.2.1 hH.2.2.2.2.2

end ClassicalFPP.SectionFour
