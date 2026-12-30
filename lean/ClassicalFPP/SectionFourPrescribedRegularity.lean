import ClassicalFPP.SectionFourPrescribedRayOrder
import ClassicalFPP.SplitKnappSteinFamily

noncomputable section

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 400000
set_option maxRecDepth 3000

namespace ClassicalFPP.SectionFour
open OrdinaryInduction
attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification


variable {n : ℕ}
local notation "Ax" => Fin n ⊕ Fin n
local notation "w" => splitDiagonalWeights (R := ℝ) («I» := Fin n)
local notation:max "B" a:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a)
local notation:max "res" a:arg => lemma47SplitCompactComplexRestriction a
local notation:max "l" a:arg => lemma47OriginalSplitLeviLie n a
local notation:max "par" a:arg => lemma47OriginalSplitParabolicLie n a
local notation:max "L" a:arg => lemma47SplitLeviPair a
local notation "P₀" => originalSymplecticCartanPair n

local notation "A₀" => (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n)
local notation "E" => symplecticComplexification (I := Fin n)
local notation "P" => (originalSymplecticCartanPair n).pairCoordinates
set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation


variable {m R j b : ℕ}
local notation "J" => Lemma47SplitBlock R j b
local notation "I" => (@lemma47SplitBlockAxes R j b)
local notation "axes" e:max S:max => (Finset.map (plateauTrivialLineAxis e) S)
local notation "slopes" e:max S:max => (trivialLineMovingGrading (axes e S))
local notation "orig" e:max d:max => (lemma47SplitAxis I e d)
local notation "Refines" e:max d:max S:max => (∀ a c : Ax,
  w (slopes e S) a < w (slopes e S) c → w (orig e d) a < w (orig e d) c)


variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (d : Lemma47SplitBlock R j b → ℝ)
    (hd : ∀ i, 0 < d i) (he : Function.Injective d) (S : Finset (Fin b))
    (s : ComplementaryWallSequence (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)
      (S.map (plateauTrivialLineAxis e)))
    (href : ∀ u v : Fin n ⊕ Fin n,
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) v →
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) v)
    (Z : Representations.{0} (lemma47SplitLeviPair (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)))
    (t : Lemma47SplitBlock R j b → ℂ) (ht : ∀ i, conj (t i) = t i)

local notation "x" => (orig e d)
local notation "N" => (complementaryWallTimes x (axes e S)).card
local notation "Flag" => Option (Fin (N + 1))
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "o" => (⟨0, le_refl (0 : ℝ)⟩ : Ray)
local notation "g" => prescribedComplementaryFlags e d S s
local notation "Cf" => prescribedFineCoefficient e d hd he S s href Z
local notation "part" => prescribedComplementaryFlags_associated e d S s href
local notation "Std" => prescribedComplementaryStandardModule e d hd he S s href Z t
local notation "ev" => prescribedComplementaryNativeEvaluation e d hd he S s href Z t

local notation "u" => prescribedSplitExponent e S t
local notation "c₀" => orig e (fun i ↦ (t i).re)
local notation "z₀" => slopes e S
local notation "lastFlag" => (some (Fin.last N) : Flag)
local notation "fstFlag" => (some 0 : Flag)
local notation "D₀" => prescribedSplitSeries e d hd he S s href Z t ht

include hd he ht in
/-- The discrete coefficient can be transported to every flag,
including the opposite flag. -/
theorem prescribed_normalized_values
    (hIntegrals : SplitFlagSeries.NormalizedStandardIntegralsStatement)
    (hZ : DiscreteSplitFibre x (L x) (res x) LieHom.id Z) :
    Nonempty (D₀).NormalizedValues :=
  hIntegrals D₀
    (lemma47SplitCompactComplexRestriction_surjective x)
    (fun a ↦ SplitFibre.Discrete.transport («x» := x) (d := g a)
      (Z := Z) (U := (Cf a).inducing) hZ (Cf a).equiv.symm ((Cf a).identifies e d))

variable {e d hd he S s href Z t ht}
    (ord : PrescribedRayOrder e d S t)
    (K : (prescribedSplitSeries e d hd he S s href Z t ht).NormalizedValues)

local notation "reg" => K.family.regular

include ord in
/-- All comparisons from the original chamber have nonnegative
crossed coroots. This includes roots on which the parameter is zero. -/
theorem PrescribedRayOrder.initial (v : Ray) (a : Flag) : reg v none a :=
  K.forward v none a fun i j hij _ ↦ le_of_not_gt fun h ↦ hij.not_ge (ord.fine v j i h).le

include ord in
theorem PrescribedRayOrder.adjacent (v : Ray) (k : Fin N) :
    reg v (some k.castSucc) (some k.succ) :=
  K.forward v _ _ fun a b h h' ↦ (ord.strict s v k a b h h').le

include ord in
theorem PrescribedRayOrder.terminal (v : Ray) (a : Flag) : reg v a lastFlag :=
  K.forward v a lastFlag fun i j _ h ↦ le_of_not_gt fun h' ↦
    ((prescribed_flag_opposition e d S s j i).mp h).not_ge (ord.fine v j i h').le

/-- The first comparison is constant in the compact realization
since all crossed roots annihilate the moving determinant. -/
theorem prescribed_initial_compact (v v' : Ray) (h : reg v none fstFlag)
    (h' : reg v' none fstFlag) :
    letI := ((D₀).standard v none).coaction
    letI := ((D₀).standard v' none).coaction
    letI := ((D₀).standard v fstFlag).coaction
    letI := ((D₀).standard v' fstFlag).coaction
    ∀ (i : TauCeti.Comodule.Hom ℂ A₀ ((D₀).standard v none).V ((D₀).standard v' none).V)
      (j : TauCeti.Comodule.Hom ℂ A₀ ((D₀).standard v fstFlag).V ((D₀).standard v' fstFlag).V),
      (∀ y, (D₀).evaluation v' none (i y) = (D₀).evaluation v none y) →
      (∀ y, (D₀).evaluation v' fstFlag (j y) = (D₀).evaluation v fstFlag y) →
      ∀ y, Representations.linearMap (K.family.operator v' none fstFlag h') (i y) =
        j (Representations.linearMap (K.family.operator v none fstFlag h) y) := by
  intro i j hi hj
  exact K.compactInvariant v v' none fstFlag h h'
    (fun a b hab hba ↦ (neg_sub _ _).symm.trans ((congrArg Neg.neg
      (prescribed_initial_difference e d S s href t v v' a b hab hba)).trans (neg_sub _ _))) i j
    (fun y ↦ congrArg ((D₀).fibre none) (hi y))
    (fun y ↦ congrArg ((D₀).fibre fstFlag) (hj y))

end ClassicalFPP.SectionFour
