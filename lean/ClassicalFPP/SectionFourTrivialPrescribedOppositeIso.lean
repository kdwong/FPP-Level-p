import AlgebraicFPP.Symplectic.AssociatedFibreIso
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

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000
set_option cleanup.letToHave false
set_option maxRecDepth 2200

private theorem composite_coaction {A B V W : Type}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (c : V →ₗ[ℂ] V ⊗[ℂ] A) (d : W →ₗ[ℂ] W ⊗[ℂ] B)
    (U : V ≃ₗ[ℂ] V) (F : V ≃ₗ[ℂ] W) (g : A →ₗ[ℂ] B)
    (hU : c.comp U.toLinearMap = (U.toLinearMap.rTensor A).comp c)
    (hF : d.comp F.toLinearMap = (TensorProduct.map F.toLinearMap g).comp c) :
    d.comp (U.trans F).toLinearMap =
      (TensorProduct.map (U.trans F).toLinearMap g).comp c := by
  change (d.comp F.toLinearMap).comp U.toLinearMap = _
  rw [hF, LinearMap.comp_assoc, hU, ← LinearMap.comp_assoc,
    show U.toLinearMap.rTensor A = TensorProduct.map U.toLinearMap LinearMap.id from rfl,
    ← TensorProduct.map_comp, LinearMap.comp_id] <;> rfl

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

set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
include U hU hUc in
set_option maxHeartbeats 830000 in
private theorem exists_associatedOppositeIso (y : Fin n → ℝ)
    (hpart : ∀ i j : Ax, w y i = w y j ↔ w x i = w x j)
    (D : AssociatedFineCoefficient (n := n) (m := m) (R := R) (j := j) (b := b) e d y hpart Z)
    (hy : y = -x) (t' : J → ℂ) :
    let V : Representations.{0} (P).pairCoordinates := T (-t')
    let W : Representations.{0} (P).pairCoordinates :=
      ((N y).parameterFunctor (lemma47AssociatedDeterminantParameters e y t')
        (P).preservesBracket).obj D.inducing
    Nonempty (V ≅ W) := by
  subst y
  let a := lemma47AssociatedDeterminantParameters e (-x) t'
  let H := U.trans D.equiv
  let r := lemma47SplitOppositeParabolicEquiv x
  have hZ (Y : q (-x)) (z : Z.V) :
      H (Z.action (p x (r Y)) z) = D.inducing.action (p (-x) Y) (H z) := by
    change D.equiv (U (Z.action (p x (r Y)) z)) = _
    have h := hU (p x (r Y)) (samePartitionLeviHom x (-x) hpart (p (-x) Y)) z
      (lemma47SplitOpposite_projection x Y)
    rw [h]
    exact D.lie (p (-x) Y) (U z)
  have hK : D.inducing.coact.comp H.toLinearMap =
      (TensorProduct.map H.toLinearMap D.compact.toBialgHom.toAlgHom.toLinearMap).comp Z.coact :=
    composite_coaction Z.coact D.inducing.coact U D.equiv
      D.compact.toBialgHom.toAlgHom.toLinearMap hUc D.coact
  exact (N x).parameterIso_of_matched_fibres
    (N (-x)) (P).preservesBracket (χ (-t')) Z a D.inducing
    (compactCoordinateAlgebraicPointsSeparate n) (originalCartanCompactPoint n)
    (originalCartanCompactPoint_central n) D.compact.toLinearEquiv
    (congrArg (fun f ↦ f.toCoalgHom.toLinearMap) D.restriction)
    r (fun Y' ↦ originalCartanCompactPoint_adjoint n Y'.val) H rfl rfl
    (fun Y' ↦ congrArg₂ (· + ·) (lemma47SplitOpposite_halfDensity x Y')
      (lemma47SplitOpposite_parameter e d t' Y')) hZ hK

open private prescribedComplementaryNativeStage from
  ClassicalFPP.SectionFourTrivialPrescribedStageModules

set_option allowUnsafeReducibility true in
attribute [local reducible] prescribedComplementaryNativeStage prescribedComplementaryStandardModule
  lemma47AssociatedDeterminantParameters prescribedFineDeterminantGrades prescribedComplementaryFlags

include U hU hUc in
set_option maxHeartbeats 540000 in
private theorem at_associated_stage (stage : Option (Fin (slen + 1)))
    (hy : prescribedComplementaryFlags e d S s stage = -x)
    (hg : prescribedFineDeterminantGrades e d S s stage =
      lemma47AssociatedDeterminantGrades e (prescribedComplementaryFlags e d S s stage))
    (t : J → ℂ) (v : ℂ) :
    Nonempty (T (-(plateauTrivialLineParameters S t v)) ≅ Std t v stage) := by
  let y := prescribedComplementaryFlags e d S s stage
  let D := prescribedFineCoefficient e d hd he S s href Z stage
  let param := plateauTrivialLineParameters S t v
  let W (u : J → ℝ) := ((N y).parameterFunctor (lemma47SplitDeterminantParameters y u param)
    (P).preservesBracket).obj D.inducing
  change Nonempty (T (-param) ≅ W (prescribedFineDeterminantGrades e d S s stage))
  refine (congrArg (fun u ↦ Nonempty (T (-param) ≅ W u)) hg).mpr ?_
  exact exists_associatedOppositeIso e d Z U hU hUc y
    (prescribedComplementaryFlags_associated e d S s href stage) D hy param

set_option maxHeartbeats 540000 in

include U hU hUc in
/-- The last member of the prescribed sequence is the Hermitian-dual
standard module, expressed on its original opposite flag. -/
theorem exists_prescribedComplementaryOppositeIso (t : J → ℂ) (v : ℂ) :
    Nonempty (T (-(plateauTrivialLineParameters S t v)) ≅ Std t v (.some (Fin.last slen))) :=
  at_associated_stage e d hd he S s href Z U hU hUc (.some (Fin.last slen))
    s.descendingFlag_last rfl t v

end ClassicalFPP.SectionFour
