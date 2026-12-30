import ClassicalFPP.SectionFiveQuaternionicOrdinaryCanonicalLineAction
import ClassicalFPP.SectionFiveQuaternionicOrdinarySymmetricCoordinates
import ClassicalFPP.SectionFiveQuaternionicOrdinarySymmetricScalar
import ClassicalFPP.SymmetricHomogeneousLieCoordinates

/-! The full normalized inducing coefficient in its prescribed line coordinates. -/

noncomputable section
open Matrix LieAlgebra ClassicalFPP.SectionFour
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.Representations

universe u
variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g} [P.Presentation]

/-- The symmetric coordinate equivalence carries a character twist to
the same scalar twist of the symmetric differential. -/
theorem symmetricHomogeneousCoordinatesEquiv_twist_action
    (U : Representations.{u} P) [FiniteDimensional ℂ U.V]
    {W : Type*} [AddCommGroup W] [Module ℂ W] (e : U.V ≃ₗ[ℂ] W)
    (k : ℕ) (χ : PairCharacter P) (X : g) (v : (symmetricHomogeneous U k).V) :
    let C := symmetricHomogeneousCoordinatesEquiv U e k
    C ((pairCharacterTwist χ (symmetricHomogeneous U k)).action X v) =
      symmetricPowerDerivation (e.conj (U.action X)) k (C v) + χ.differential X • C v := by
  intro C
  rw [pairCharacterTwist_action, map_add, map_smul]
  exact congrArg (fun w ↦ w + χ.differential X • C v)
    (symmetricHomogeneousCoordinatesEquiv_action U e k X v)

end ClassicalFPP.Representations

namespace ClassicalFPP.SectionFive

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

variable (s m : ℕ) (i : Fin s)
local notation "d" => quaternionicResidualRegularParameters s
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "L" => quaternionicResidualOrdinaryLevi s m d
local notation "U" => quaternionicResidualOrdinaryFibreDefiningModule s m d (d i)
local notation "E" => quaternionicResidualRegularFibreCoordinates s m i
local notation "e₂" => LinearEquiv.finTwoArrow ℂ ℂ
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m d).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m d
private local instance : FiniteDimensional ℂ (U).V :=
  quaternionicResidualOrdinaryFibreDefiningModule_finite s m d (d i)

/-- In the prescribed ordered pair of complex coordinates, the full
defining Lie action is the positive canonical Levi block. -/
theorem quaternionicResidualRegularFibre_conj_action (X : L) :
    (E).conj ((U).action X) = (e₂).conj
      (Matrix.toLinAlgEquiv' (quaternionicResidualOrdinaryPositiveLineMatrix s m i X)) := by
  apply LinearMap.ext
  intro z
  have h := quaternionicResidualRegularFibreCoordinates_levi_action s m i X ((E).symm z)
  simp only [(E).apply_symm_apply] at h
  change (E) ((U).action X ((E).symm z)) =
    (e₂) ((quaternionicResidualOrdinaryPositiveLineMatrix s m i X).mulVec ((e₂).symm z))
  refine h.trans ?_
  simp [quaternionicResidualOrdinaryPositiveLineMatrix, Matrix.mulVec, Fin.sum_univ_two, mul_comm]

/-- On every actual Levi element, the normalized line coefficient is
the symmetric differential of its raw positive defining block plus
$(x-k/2)$ times the trace of that block. This is the degree compensation
in the literal coefficient $\sigma_k\operatorname{Nrd}^x$. -/
theorem quaternionicResidualOrdinaryNormalizedSymmetricLineCoordinates_action
    (k : ℕ) (x : ℝ) (X : L)
    (v : (quaternionicResidualOrdinaryNormalizedSymmetricLine s m i k x).V) :
    let C := quaternionicResidualOrdinarySymmetricLineCoordinates s m i k
    let A := quaternionicResidualOrdinaryPositiveLineMatrix s m i X
    C ((quaternionicResidualOrdinaryNormalizedSymmetricLine s m i k x).action X v) =
      symmetricPowerDerivation ((e₂).conj (Matrix.toLinAlgEquiv' A)) k (C v) +
        (((x : ℂ) - (k : ℂ) / 2) * A.trace) • C v := by
  intro C A
  let χ := quaternionicResidualOrdinaryLineParameter s m i (x - (k : ℝ) / 2)
  have h : C ((quaternionicResidualOrdinaryNormalizedSymmetricLine s m i k x).action X v) =
      symmetricPowerDerivation ((E).conj ((U).action X)) k (C v) + χ.differential X • C v :=
    Representations.symmetricHomogeneousCoordinatesEquiv_twist_action U E k χ X v
  have hχ : χ.differential X = ((x : ℂ) - (k : ℂ) / 2) * A.trace := by
    have h₀ := quaternionicResidualOrdinaryLineParameter_differential
      s m i (x - (k : ℝ) / 2) X
    rw [quaternionicResidualRegularFibreTrace_matrix s m i X,
      quaternionicResidualRegularFibreLieHom_canonical s m i X] at h₀
    simpa only [χ, A, Complex.ofReal_sub, Complex.ofReal_div,
      Complex.ofReal_natCast, Complex.ofReal_ofNat] using h₀
  exact h.trans (congrArg₂ (fun u w ↦ u + w)
    (congrArg (fun T : Module.End ℂ (ℂ × ℂ) ↦ symmetricPowerDerivation T k (C v))
      (quaternionicResidualRegularFibre_conj_action s m i X))
    (congrArg (fun c : ℂ ↦ c • C v) hχ))

end ClassicalFPP.SectionFive
