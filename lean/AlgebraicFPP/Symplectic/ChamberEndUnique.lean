import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.ChamberEndSplit
/-! The split action and the uniqueness of the coefficient at the end wall. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped TensorProduct BigOperators Quaternion DirectSum Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option maxRecDepth 4000
set_option maxHeartbeats 980000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive.Chamber
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n m : ℕ}
local notation "sz" => (n + 1)
local notation "R[" r "]" => quaternionicCompactCoordinateAlgebra r
local notation "globalCoordinates" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (sz + m) sz
local notation "Ray" => Set.Ici (0 : ℝ)

set_option allowUnsafeReducibility true in
attribute [local reducible] quaternionicChamberDegrees
variable {lam : Weight (n + 1)}

private local instance chamberLocalTensorGroup (degrees : Weight sz) :
    AddCommGroup (⨂[ℂ] j : Fin sz, Sym[ℂ]^(degrees j) (ℂ × ℂ)) :=
  Module.addCommMonoidToAddCommGroup ℂ

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
local notation "regPrm" => quaternionicResidualRegularParameters sz
local notation "B₀" => quaternionicResidualOrdinaryCompactCoordinates sz m regPrm
private local instance : CommRing B₀ := inferInstance
private local instance : Algebra ℂ B₀ := inferInstance
private local instance : Module ℂ B₀ := Algebra.toModule
private local instance : HopfAlgebra ℂ B₀ := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair sz m regPrm).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation sz m regPrm


attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation


private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

variable (F : QuaternionicDeformationParameters (n + 1) m lam) (t : Set.Ici (0 : ℝ))
local notation "chamberFamily" => quaternionicChamberStandardFamily sz m lam F.exponentsAt

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option allowUnsafeReducibility true in
attribute [local reducible] quaternionicChamberStandardFamily quaternionicChamberStandardModule
  quaternionicResidualOrdinaryStandardModule CartanPair.parameterMemberEval CartanPair.ordinaryMemberEvaluation

private theorem coefficient_of_counit
    {l k V W Y D : Type} [LieRing l] [LieAlgebra ℂ l]
    [LieRing k] [LieAlgebra ℂ k] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup Y] [Module ℂ Y] [AddCommMonoid D] [Module ℂ D]
    (q : LieSubalgebra ℂ l) (i : k →ₗ⁅ℂ⁆ l)
    (hspan : q.toSubmodule ⊔ i.range.toSubmodule = ⊤)
    (ρ : k →ₗ⁅ℂ⁆ Module.End ℂ V) (d : q →ₗ⁅ℂ⁆ Module.End ℂ W)
    (T : Y →ₗ[ℂ] envelopingCoinduced q d) (E : W ≃ₗ[ℂ] D)
    (b : Y →ₗ[ℂ] (UniversalEnvelopingAlgebra ℂ l →ₗ[ℂ] D))
    (hb : ∀ y u, E (T y u) = b y u)
    (e : Y →ₗ[ℂ] W)
    (hT : ∀ y, EnvelopingCoinduction.counit q d (T y) = e y)
    (f f' : V →ₗ[ℂ] Y)
    (hf : ∀ X w, T (f (ρ X w)) = EnvelopingCoinduction.action q d (i X) (T (f w)))
    (hf' : ∀ X w, T (f' (ρ X w)) = EnvelopingCoinduction.action q d (i X) (T (f' w)))
    (he : ∀ w, E (e (f w)) = E (e (f' w))) (v : V) : b (f v) = b (f' v) := by
  have h := coinduced_intertwiner_eq_of_counit q i hspan ρ d (T.comp f) (T.comp f') hf hf'
    (fun w ↦ (hT (f w)).trans ((E.injective (he w)).trans (hT (f' w)).symm)) v
  apply LinearMap.ext
  intro u
  exact (hb _ u).symm.trans ((congrArg (fun z : envelopingCoinduced q d ↦ E (z u)) h).trans (hb _ u))

section Restricted
open TauCeti.Comodule
variable {A₀ B g₀ l : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]

variable (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation]
    (M : GKCoordinates B l) [M.Presentation]
    (N : OrdinaryInduction.NormalizedData P.pairCoordinates M)


variable
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} M)
    {h : Type} [LieRing h] [LieAlgebra ℂ h] (Q : LieSubalgebra ℂ h)
    (i : h →ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] g₀)) (j : Q →ₗ⁅ℂ⁆ N.parabolicData.parabolic)
    (hj : ∀ X, (j X).val = i X.val)

local notation "S" => P.ordinaryMember M N χ Z
local notation "W" => pairCharacterTwist χ (N.inflationFunctor.obj Z)
local notation "ev" => N.parameterEvaluation P.preservesBracket χ Z
local notation "ρ" => (S).action.comp i
local notation "σ" => (W).action.comp j

include hj in
private theorem coefficient_of_restriction
    {k V D : Type} [LieRing k] [LieAlgebra ℂ k] [AddCommGroup V] [Module ℂ V]
    [AddCommMonoid D] [Module ℂ D] (p : k →ₗ⁅ℂ⁆ h)
    (hspan : Q.toSubmodule ⊔ p.range.toSubmodule = ⊤)
    (π : k →ₗ⁅ℂ⁆ Module.End ℂ V)
    (E : Z.V ≃ₗ[ℂ] D)
    (b : (S).V →ₗ[ℂ] (UniversalEnvelopingAlgebra ℂ h →ₗ[ℂ] D))
    (hb : ∀ y u, E (P.restrictedInductionLift M N χ Z Q i j hj y u) = b y u)
    (f f' : V →ₗ[ℂ] (S).V)
    (hf : ∀ X w, f (π X w) = (S).action (i (p X)) (f w))
    (hf' : ∀ X w, f' (π X w) = (S).action (i (p X)) (f' w))
    (heq : ∀ w, E ((ev) (f w)) = E ((ev) (f' w))) (v : V) : b (f v) = b (f' v) :=
  coefficient_of_counit Q p hspan π (σ) (P.restrictedInductionLift M N χ Z Q i j hj)
    E b hb (ev) (P.restrictedInductionLift_counit M N χ Z Q i j hj) f f'
    (fun X w ↦ (congrArg (P.restrictedInductionLift M N χ Z Q i j hj) (hf X w)).trans
      (P.restrictedInductionLift_action M N χ Z Q i j hj (p X) (f w)))
    (fun X w ↦ (congrArg (P.restrictedInductionLift M N χ Z Q i j hj) (hf' X w)).trans
      (P.restrictedInductionLift_action M N χ Z Q i j hj (p X) (f' w)))
    heq v

end Restricted

theorem hEndPositiveCompactCoefficientUnique
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (a : QuaternionicOrdinaryChamber sz)
    (ρ : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V)
    (f f' : V →ₗ[ℂ] (chamberFamily t.val a).V)
    (hf : ∀ X v, f (ρ X v) = (chamberFamily t.val a).action
      (quaternionicFirstEndInclusion sz m (Nat.succ_pos n) ((endPositiveCompactInclusion m) X)) (f v))
    (hf' : ∀ X v, f' (ρ X v) = (chamberFamily t.val a).action
      (quaternionicFirstEndInclusion sz m (Nat.succ_pos n) ((endPositiveCompactInclusion m) X)) (f' v))
    (he : ∀ v, quaternionicChamberEvaluation sz m lam (F.exponentsAt t.val) a (f v) =
      quaternionicChamberEvaluation sz m lam (F.exponentsAt t.val) a (f' v)) :
    ∀ v, quaternionicChamberCoefficientRestriction sz m lam F.exponentsAt t.val a
        (quaternionicFirstEndInclusion sz m (Nat.succ_pos n)) (f v) =
      quaternionicChamberCoefficientRestriction sz m lam F.exponentsAt t.val a
        (quaternionicFirstEndInclusion sz m (Nat.succ_pos n)) (f' v) := by
  exact coefficient_of_restriction (originalQuaternionicSymplecticCartanPair (sz + m) sz)
    (quaternionicResidualOrdinaryLeviPair sz m regPrm)
    (quaternionicResidualOrdinaryNormalizedData sz m regPrm)
    (quaternionicResidualOrdinaryStandardParameters sz m (quaternionicChamberDegrees a lam)
      (quaternionicChamberExponents a (F.exponentsAt t.val)))
    (quaternionicResidualOrdinarySymmetricCoefficient sz m (quaternionicChamberDegrees a lam))
    (quaternionicResidualOrdinaryParabolic 1 m (quaternionicResidualRegularParameters 1))
    (quaternionicFirstEndLieHom n m) (quaternionicFirstEndNormalizedParabolicHom n m)
    (quaternionicFirstEndNormalizedParabolicHom_val n m)
    (endPositiveCompactInclusion m) hEndPositiveCompactSpan ρ
    (quaternionicChamberFibreCoordinates sz m lam a)
    (quaternionicChamberCoefficientRestriction sz m lam F.exponentsAt t.val a
      (quaternionicFirstEndInclusion sz m (Nat.succ_pos n)))
    (hEndCoefficientCoinduction F t a) f f' hf hf' he

private theorem fixed_coefficient_of_compact
      {k V E D : Type} [LieRing k] [LieAlgebra ℂ k]
      [AddCommGroup V] [Module ℂ V] [AddCommMonoid E] [Module ℂ E]
      [AddCommMonoid D] [Module ℂ D]
      (A : k → Module.End ℂ V) (ev : V →ₗ[ℂ] E) (b : V →ₗ[ℂ] D)
      (h : ∀ f f' : ℂ →ₗ[ℂ] V, (∀ X c, f ((0 : k →ₗ⁅ℂ⁆ Module.End ℂ ℂ) X c) = A X (f c)) →
        (∀ X c, f' ((0 : k →ₗ⁅ℂ⁆ Module.End ℂ ℂ) X c) = A X (f' c)) →
        (∀ c, ev (f c) = ev (f' c)) → ∀ c, b (f c) = b (f' c))
      (v w : V) (hv : ∀ X, A X v = 0) (hw : ∀ X, A X w = 0) (he : ev v = ev w) :
      b v = b w := by
    let j (u : V) := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight u
    have hj (u : V) (hu : ∀ X, A X u = 0) (X : k) (c : ℂ) :
        j u ((0 : k →ₗ⁅ℂ⁆ Module.End ℂ ℂ) X c) = A X (j u c) := by
      change (0 : ℂ) • u = A X (c • u)
      rw [zero_smul, map_smul, hu, smul_zero]
    have hj' (c : ℂ) : ev (j v c) = ev (j w c) := by
      change ev (c • v) = ev (c • w)
      rw [map_smul, map_smul, he]
    simpa only [j, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul] using
      h (j v) (j w) (hj v hv) (hj w hw) hj' 1
  
set_option maxHeartbeats 1650000 in
theorem hEndPositiveCoefficientUnique (a : QuaternionicOrdinaryChamber sz)
    (z z' : (chamberFamily t.val a).V)
    (hz : ∀ X, (chamberFamily t.val a).action
      (quaternionicFirstEndInclusion sz m (Nat.succ_pos n) ((endPositiveCompactInclusion m) X)) z = 0)
    (hz' : ∀ X, (chamberFamily t.val a).action
      (quaternionicFirstEndInclusion sz m (Nat.succ_pos n) ((endPositiveCompactInclusion m) X)) z' = 0)
    (he : quaternionicChamberEvaluation sz m lam (F.exponentsAt t.val) a z =
      quaternionicChamberEvaluation sz m lam (F.exponentsAt t.val) a z') :
    quaternionicChamberCoefficientRestriction sz m lam F.exponentsAt t.val a
        (quaternionicFirstEndInclusion sz m (Nat.succ_pos n)) z =
      quaternionicChamberCoefficientRestriction sz m lam F.exponentsAt t.val a
        (quaternionicFirstEndInclusion sz m (Nat.succ_pos n)) z' := by
  exact fixed_coefficient_of_compact
      (k := LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
      (fun X ↦ (chamberFamily t.val a).action
        (quaternionicFirstEndInclusion sz m (Nat.succ_pos n) ((endPositiveCompactInclusion m) X)))
      (quaternionicChamberEvaluation sz m lam (F.exponentsAt t.val) a)
      (quaternionicChamberCoefficientRestriction sz m lam F.exponentsAt t.val a
        (quaternionicFirstEndInclusion sz m (Nat.succ_pos n)))
      (hEndPositiveCompactCoefficientUnique F t a
        (0 : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ ℂ))
      z z' hz hz' he
  
end ClassicalFPP.SectionFive.Chamber
  