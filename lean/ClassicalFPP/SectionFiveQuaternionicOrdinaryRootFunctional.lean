import ClassicalFPP.SectionFiveQuaternionicOrdinaryLeviCartan
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCoefficientFunctional

/-! The distinguished normalized coefficient on positive Cartan weight spaces. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing
universe u

private theorem positive_two_by_two_entries
    (a b c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hab : a - b = -1) (hc : 0 < c.re)
    (he : ⁅!![a, 0; 0, b], A⁆ = c • A) :
    A 0 0 = 0 ∧ A 1 1 = 0 ∧ A 0 1 = 0 := by
  have hne : c ≠ 0 := fun h ↦ by simpa [h] using hc
  have h00 : 0 = c * A 0 0 := by
    simpa [Ring.lie_def, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, mul_comm] using
      congrArg (fun B : Matrix (Fin 2) (Fin 2) ℂ ↦ B 0 0) he
  have h11 : 0 = c * A 1 1 := by
    simpa [Ring.lie_def, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, mul_comm] using
      congrArg (fun B : Matrix (Fin 2) (Fin 2) ℂ ↦ B 1 1) he
  have h01 : a * A 0 1 - A 0 1 * b = c * A 0 1 := by
    simpa [Ring.lie_def, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using
      congrArg (fun B : Matrix (Fin 2) (Fin 2) ℂ ↦ B 0 1) he
  have hcoef : a - b - c ≠ 0 := by
    intro h
    have hz : c = -1 := by linear_combination hab - h
    have hr := hc
    rw [hz] at hr
    norm_num at hr
  refine ⟨(mul_eq_zero.mp h00.symm).resolve_left hne,
    (mul_eq_zero.mp h11.symm).resolve_left hne, ?_⟩
  apply (mul_eq_zero.mp (show (a - b - c) * A 0 1 = 0 from ?_)).resolve_left hcoef
  linear_combination h01

private theorem map_weight_bracket
    {g l : Type*} [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    (f : g →ₗ⁅ℂ⁆ l) {H X : g} {c : ℂ} (he : ⁅H, X⁆ = c • X) :
    ⁅f H, f X⁆ = c • f X :=
  (f.map_lie H X).symm.trans ((congrArg f he).trans (f.map_smul c X))

private theorem character_zero_of_weight
    {g : Type*} [LieRing g] [LieAlgebra ℂ g] (D : g →ₗ⁅ℂ⁆ ℂ)
    {H X : g} {c : ℂ} (hc : c ≠ 0) (he : ⁅H, X⁆ = c • X) : D X = 0 := by
  have h := map_weight_bracket D he
  have hz : c * D X = 0 := h.symm.trans (sub_eq_zero.mpr (mul_comm _ _))
  exact (mul_eq_zero.mp hz).resolve_left hc

/-- The Lie coefficient $X \mapsto F(Xv)$ for normalized inflation. -/
def ordinaryInflationCoefficientFunctional
    {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [P.Presentation] {M : GKCoordinates B l} [M.Presentation]
    (N : OrdinaryInduction.NormalizedData P M) (Z : Representations.{u} M)
    (F : Module.Dual ℂ Z.V) (v : Z.V) : N.parabolicData.parabolic →ₗ[ℂ] ℂ :=
  F.comp (((N).inflationFunctor.obj Z).action.toLinearMap.flip v)

/-- Evaluation of a functional on the actual normalized inflated action. -/
theorem ordinaryInflationFunctional_apply
    {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [P.Presentation] {M : GKCoordinates B l} [M.Presentation]
    (N : OrdinaryInduction.NormalizedData P M) (Z : Representations.{u} M)
    (F : Module.Dual ℂ Z.V) (X : N.parabolicData.parabolic) (v : Z.V) :
    F (((N).inflationFunctor.obj Z).action X v) =
      F (Z.action (N.parabolicData.projection X) v) + N.halfDensity.differential X * F v := by
  calc
    _ = F (Z.action (N.parabolicData.projection X) v + N.halfDensity.differential X • v) :=
      congrArg F (pairCharacterTwist_action N.halfDensity
        ((Representations.restrictLieFunctor N.parabolicData.projection
          N.parabolicData.projection_inclusion N.parabolicData.projection_adjoint).obj Z) X v)
    _ = _ := (F.map_add _ _).trans
      (congrArg (fun z : ℂ ↦ F (Z.action (N.parabolicData.projection X) v) + z) (F.map_smul _ v))

variable (s m : ℕ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "G" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "h" => quaternionicOrdinaryFullCartan s m
local notation "T" => quaternionicOrdinaryFullCartanParameter s m (quaternionicOrdinaryChamberCoordinates s m)
local notation "d" => quaternionicResidualRegularParameters s
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "L" => quaternionicResidualOrdinaryLevi s m d
local notation "R" => quaternionicResidualOrdinaryRelativeData s m d
local notation "N" => quaternionicResidualOrdinaryNormalizedData s m d
local notation "C" => quaternionicResidualOrdinaryPositiveCartan s m

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
attribute [local irreducible] quaternionicResidualOrdinarySymmetricCoefficient
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ G := isKilling_complexification
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance

set_option allowUnsafeReducibility true in
attribute [local reducible] quaternionicResidualOrdinaryPositiveCartan quaternionicOrdinaryPositiveCartan
attribute [local irreducible] quaternionicOrdinaryFullCartan
set_option allowUnsafeReducibility true in
private local instance : (quaternionicResidualOrdinaryLeviPair s m d).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m d
attribute [local irreducible] quaternionicResidualOrdinaryFullCoefficientCoordinates

private theorem normalized_parabolic : (N).parabolicData.parabolic =
    quaternionicResidualOrdinaryParabolic s m d := rfl
attribute [local irreducible] quaternionicResidualOrdinaryNormalizedData

/-- The prescribed positive algebra lies in the actual normalized parabolic. -/
theorem quaternionicOrdinaryPositiveBorel_le_normalizedParabolic :
    positiveRootSubalgebra (C).h (C).positiveElement ≤ (N).parabolicData.parabolic := by
  rw [normalized_parabolic]
  exact quaternionicOrdinaryPositiveBorel_le_parabolic s m

theorem quaternionicOrdinaryNormalizedFirstCoefficient_root
    (lam : Weight s) (x : Fin s → ℝ) (μ : Module.Dual ℂ h)
    (hμ : 0 < (μ T).re) (X : (N).parabolicData.parabolic)
    (hX : X.val ∈ rootSpace h (μ : h → ℂ))
    (v : (quaternionicResidualOrdinarySymmetricCoefficient s m lam).V) :
    let Z' := pairCharacterTwist (quaternionicResidualOrdinaryLeviParameters s m lam x)
      (quaternionicResidualOrdinarySymmetricCoefficient s m lam)
    quaternionicResidualOrdinaryFirstCoefficient s m lam
      (((N).inflationFunctor.obj Z').action X v) = 0 := by
  intro Z'
  let K := quaternionicOrdinaryCartanLift s m T
  have hbr : ⁅K, X⁆ = μ T • X :=
    Subtype.ext (IsKilling.lie_eq_smul_of_mem_rootSpace hX T)
  have hproj : ⁅quaternionicOrdinaryLeviCartanLift s m T,
      (N).parabolicData.projection X⁆ = μ T • (N).parabolicData.projection X := by
    exact (congrArg (fun H : L ↦ ⁅H, (N).parabolicData.projection X⁆)
      (quaternionicOrdinaryProjection_cartan s m T)).symm.trans
        (map_weight_bracket (N).parabolicData.projection hbr)
  have hentries (i : Fin s) :
      let A := quaternionicResidualOrdinaryPositiveLineMatrix s m i ((N).parabolicData.projection X)
      A 0 0 = 0 ∧ A 1 1 = 0 ∧ A 0 1 = 0 := by
    intro A
    let f := quaternionicResidualRegularFibreLieHom s m i
    have hT : f (quaternionicOrdinaryLeviCartanLift s m T) =
        !![(quaternionicOrdinaryChamberCoordinates s m (.inr (.inl i)) : ℂ), 0;
          0, (quaternionicOrdinaryChamberCoordinates s m (.inr (.inr i)) : ℂ)] :=
      (quaternionicResidualRegularFibreLieHom_canonical s m i _).trans
        ((quaternionicOrdinaryLeviCartanLift_positiveLineMatrix s m T i).trans
          (congrArg (fun z : Fin m ⊕ (Fin s ⊕ Fin s) → ℂ ↦
            !![z (.inr (.inl i)), 0; 0, z (.inr (.inr i))])
            (quaternionicOrdinaryCartanCoordinates_parameter s m _)))
    have hA : f ((N).parabolicData.projection X) = A :=
      quaternionicResidualRegularFibreLieHom_canonical s m i _
    have he := (congrArg₂ (fun K Y : Matrix (Fin 2) (Fin 2) ℂ ↦ ⁅K, Y⁆) hT hA).symm.trans
      ((map_weight_bracket f hproj).trans (congrArg (fun Y : Matrix (Fin 2) (Fin 2) ℂ ↦ μ T • Y) hA))
    apply positive_two_by_two_entries _ _ (μ T) A ?_ hμ he
    simp only [quaternionicOrdinaryChamberCoordinates, quaternionicOrdinaryChamberMagnitudes,
      Sum.elim_inr, Sum.elim_inl]
    push_cast
    ring
  have hz := quaternionicResidualOrdinaryFirstCoefficient_action s m lam x
    ((N).parabolicData.projection X) (fun i ↦ (hentries i).2.2) v
  change quaternionicResidualOrdinaryFirstCoefficient s m lam (Z'.action _ v) = _ at hz
  simp only [(hentries _).1, (hentries _).2.1, mul_zero, add_zero,
    Finset.sum_const_zero, zero_mul] at hz
  have hd : (N).halfDensity.differential X = 0 := by
    exact character_zero_of_weight (N).halfDensity.differential
      (fun e ↦ by simpa [e] using hμ) hbr
  exact (ordinaryInflationFunctional_apply N Z'
    (quaternionicResidualOrdinaryFirstCoefficient s m lam) X v).trans
      ((congrArg₂ (fun a b : ℂ ↦ a + b * quaternionicResidualOrdinaryFirstCoefficient s m lam v)
        hz hd).trans (by ring))


end ClassicalFPP.SectionFive
