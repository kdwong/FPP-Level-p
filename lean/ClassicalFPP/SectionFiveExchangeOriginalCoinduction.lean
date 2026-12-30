import ClassicalFPP.SectionFiveExchangeOriginalCoefficient
import ClassicalFPP.SectionFiveExchangeCoinducedEvaluation
import ClassicalFPP.SectionFiveExchangeOriginalCompactMaps
import ClassicalFPP.SectionFiveExchangeOriginalQuarterTurn
import ClassicalFPP.SectionFiveExchangeHighestCasimir
import ClassicalFPP.SectionFiveDeformation
import ClassicalFPP.OrdinaryCompactFixedFibre

/-! Restriction of the original standard module to the exchange coinduction.

The comparison is constructed from the existing enveloping coinduction
adjunction and preserves the original induction evaluation. Draft awaiting
its first examination.
-/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
  quaternionicResidualOrdinarySymmetricCoefficient TauCeti.GeneralLinear.coordinateHopfAlgebra
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

local notation "d" => quaternionicResidualRegularParameters 2
local notation "ε" => signaturePlaneSign (Fin (2 + 0)) (Fin 2)
local notation "g" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "P" => originalQuaternionicSymplecticCartanPair (2 + 0) 2
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates 2 0 d
local notation "A₀" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (2 + 0) 2
local notation "N" => quaternionicResidualOrdinaryNormalizedData 2 0 d
local notation "Z" lam => quaternionicResidualOrdinarySymmetricCoefficient 2 0 lam
local notation "χ" lam:max x:max => quaternionicResidualOrdinaryStandardParameters 2 0 lam x
local notation "S" lam:max x:max => (((N).parameterFunctor (χ lam x) (P).preservesBracket).obj (Z lam))
local notation "E" lam:max x:max => (N).parameterEvaluation (P).preservesBracket (χ lam x) (Z lam)
local notation "D" lam:max x:max => exchangeOriginalNormalizedInducingAction lam x
local notation "H" lam:max x:max => envelopingCoinduced exchangeUpperParabolic (D lam x)
local notation "e" lam:max x:max => EnvelopingCoinduction.counit exchangeUpperParabolic (D lam x)
local notation "π" lam:max x:max => EnvelopingCoinduction.action exchangeUpperParabolic (D lam x)
local notation "p" => exchangeNoncompact (Fin 2)

private local instance : AddCommMonoid (quaternionicSymplecticRealLie ε) :=
  (quaternionicSymplecticRealLie ε).toSubmodule.addCommMonoid
private local instance : AddCommGroup (quaternionicSymplecticRealLie ε) :=
  (quaternionicSymplecticRealLie ε).toSubmodule.addCommGroup
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ g :=
  isKilling_complexification (L := quaternionicSymplecticRealLie ε)
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair 2 0 d).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation 2 0 d

/-- The exchange matrix algebra acts through its specified original
ambient inclusion on the actual original standard module. -/
def exchangeOriginalRestrictedStandardAction (lam : Weight 2) (x : Fin 2 → ℝ) :
    exchangeMatrix (Fin 2) →ₗ⁅ℂ⁆ Module.End ℂ (S lam x).V :=
  (S lam x).action.comp (exchangeOriginalLieHom (Equiv.swap (0 : Fin 2) 1))

local notation "a" lam:max x:max => exchangeOriginalRestrictedStandardAction lam x

/-- The actual exchange action on any original compact map is its
original compact differential along the constructed compact tangent. -/
theorem exchangeOriginalRestrictedStandardAction_compact
    {U : Type*} [AddCommGroup U] [Module ℂ U] [TauCeti.Comodule ℂ A₀ U]
    (lam : Weight 2) (x : Fin 2 → ℝ)
    (j : letI := (S lam x).coaction; TauCeti.Comodule.Hom ℂ A₀ U (S lam x).V)
    (X : exchangeLie) (u : U) :
    (a lam x) X.val (j u) = j (TauCeti.Comodule.coactComponent
      (tangentFunctional A₀ (exchangeOriginalCompactTangent (Equiv.swap (0 : Fin 2) 1) X)) u) :=
  exchangeOriginalCompactMap_intertwines (S lam x) j (Equiv.swap (0 : Fin 2) 1) X u

/-- The original evaluation intertwines the actual upper exchange
parabolic actions, by the existing normalized evaluation identity. -/
theorem exchangeOriginalEvaluation_parabolic (lam : Weight 2) (x : Fin 2 → ℝ)
    (X : exchangeUpperParabolic) (w : (S lam x).V) :
    (E lam x) ((a lam x) X.val w) = (D lam x) X ((E lam x) w) := by
  have he := (N).parameterEvaluation_action (P).preservesBracket (χ lam x) (Z lam)
    (exchangeOriginalNormalizedParabolicHom X) w
  let Y := exchangeOriginalNormalizedParabolicHom X
  let z := (E lam x) w
  let M := (Representations.restrictLieFunctor (N).parabolicData.projection
    (N).parabolicData.projection_inclusion (N).parabolicData.projection_adjoint).obj (Z lam)
  have hi : ((N).inflationFunctor.obj (Z lam)).action Y z =
      (Z lam).action ((N).parabolicData.projection Y) z +
        (N).halfDensity.differential Y • z :=
    pairCharacterTwist_action (N).halfDensity M Y z
  have hf : (pairCharacterTwist (χ lam x) ((N).inflationFunctor.obj (Z lam))).action Y z =
      (Z lam).action ((N).parabolicData.projection Y) z +
        ((N).halfDensity.differential Y + (χ lam x).differential Y) • z :=
    (pairCharacterTwist_action (χ lam x) ((N).inflationFunctor.obj (Z lam)) Y z).trans
      ((congrArg (fun v : (Z lam).V ↦ v + (χ lam x).differential Y • z) hi).trans
        (by simp only [add_smul, add_assoc]))
  exact (congrArg (fun T : g ↦ (E lam x) ((S lam x).action T w))
    (exchangeOriginalNormalizedParabolicHom_val X).symm).trans (he.trans hf.symm)

/-- The actual original standard module maps to the exchange coinduced
module by the established coinduction adjunction. -/
def exchangeOriginalToLocalCoinduction (lam : Weight 2) (x : Fin 2 → ℝ) :
    (S lam x).V →ₗ[ℂ] H lam x :=
  EnvelopingCoinduction.lift exchangeUpperParabolic (D lam x) (a lam x) (E lam x)
    (exchangeOriginalEvaluation_parabolic lam x)

theorem exchangeOriginalToLocalCoinduction_evaluation (lam : Weight 2) (x : Fin 2 → ℝ)
    (w : (S lam x).V) :
    (e lam x) (exchangeOriginalToLocalCoinduction lam x w) = (E lam x) w :=
  EnvelopingCoinduction.counit_lift exchangeUpperParabolic (D lam x) (a lam x) (E lam x)
    (exchangeOriginalEvaluation_parabolic lam x) w

/-- Evaluation is preserved after composition with any specified linear map. -/
theorem exchangeOriginalToLocalCoinduction_evaluation_comp
    {U : Type*} [AddCommGroup U] [Module ℂ U]
    (lam : Weight 2) (x : Fin 2 → ℝ) (j : U →ₗ[ℂ] (S lam x).V) :
    (e lam x).comp ((exchangeOriginalToLocalCoinduction lam x).comp j) =
      (E lam x).comp j := by
  ext u
  exact exchangeOriginalToLocalCoinduction_evaluation lam x (j u)

theorem exchangeOriginalToLocalCoinduction_action (lam : Weight 2) (x : Fin 2 → ℝ)
    (Y : exchangeMatrix (Fin 2)) (w : (S lam x).V) :
    exchangeOriginalToLocalCoinduction lam x ((a lam x) Y w) =
      (π lam x) Y (exchangeOriginalToLocalCoinduction lam x w) :=
  EnvelopingCoinduction.lift_intertwines exchangeUpperParabolic (D lam x) (a lam x) (E lam x)
    (exchangeOriginalEvaluation_parabolic lam x) Y w

variable {U : Type*} [AddCommGroup U] [Module ℂ U]

/-- The evaluated exchange action of the actual original standard module. -/
def exchangeOriginalEvaluatedAction (lam : Weight 2) (x : Fin 2 → ℝ)
    (j : U →ₗ[ℂ] (S lam x).V) : (p ⊗[ℂ] U) →ₗ[ℂ] (Z lam).V :=
  (E lam x).comp ((TensorProduct.lift (a lam x).toLinearMap).comp
    (TensorProduct.map (exchangeNoncompact (Fin 2)).incl.toLinearMap j))

/-- The constructed comparison preserves the whole evaluated tensor
action, in the order used by the exchange Casimir calculation. -/
theorem exchangeOriginalToLocalCoinduction_evaluated_action
    (lam : Weight 2) (x : Fin 2 → ℝ) (j : U →ₗ[ℂ] (S lam x).V) :
    exchangeCoinducedEvaluatedAction (D lam x)
        ((exchangeOriginalToLocalCoinduction lam x).comp j) =
      exchangeOriginalEvaluatedAction lam x j := by
  apply TensorProduct.ext'
  intro Y u
  change (e lam x) ((π lam x) Y.val (exchangeOriginalToLocalCoinduction lam x (j u))) =
    (E lam x) ((a lam x) Y.val (j u))
  exact (congrArg (e lam x)
    (exchangeOriginalToLocalCoinduction_action lam x Y.val (j u)).symm).trans
      (exchangeOriginalToLocalCoinduction_evaluation lam x ((a lam x) Y.val (j u)))

variable [LieRingModule exchangeLie U] [LieModule ℂ exchangeLie U]

/-- A specified original compact intertwiner remains a compact
intertwiner after the constructed coinduction comparison. -/
theorem exchangeOriginalToLocalCoinduction_compact
    (lam : Weight 2) (x : Fin 2 → ℝ) (j : U →ₗ[ℂ] (S lam x).V)
    (hK : ∀ (X : exchangeLie) (u : U), (a lam x) X.val (j u) = j ⁅X, u⁆)
    (X : exchangeLie) (u : U) :
    (π lam x) X.val (((exchangeOriginalToLocalCoinduction lam x).comp j) u) =
      ((exchangeOriginalToLocalCoinduction lam x).comp j) ⁅X, u⁆ := by
  change (π lam x) X.val (exchangeOriginalToLocalCoinduction lam x (j u)) = _
  exact (exchangeOriginalToLocalCoinduction_action lam x X.val (j u)).symm.trans
    (congrArg (exchangeOriginalToLocalCoinduction lam x) (hK X u))

/-- The Casimir transition is now stated on the actual original standard
module. The original compact intertwining and the specified constituent
remain explicit; the inducing split and nilpotent actions are constructed. -/
theorem exchangeOriginalEvaluatedAction_transition
    (lam : Weight 2) (x : Fin 2 → ℝ) (cU cT : ℂ)
    (j : U →ₗ[ℂ] (S lam x).V)
    (hK : ∀ (X : exchangeLie) (u : U), (a lam x) X.val (j u) = j ⁅X, u⁆)
    (hU : ∀ u : U, exchangeCompactCasimir u = cU • u)
    {T : Type*} [AddCommGroup T] [Module ℂ T]
    [LieRingModule exchangeLie T] [LieModule ℂ exchangeLie T]
    (i : T →ₗ⁅ℂ,exchangeLie⁆ (p ⊗[ℂ] U))
    (hT : ∀ t : T, exchangeCompactCasimir t = cT • t) (t : T) :
    exchangeOriginalEvaluatedAction lam x j (i t) =
      ((x 1 : ℂ) - (x 0 : ℂ) + (cT - cU) / 2) •
        exchangeTraceCoefficient ((E lam x).comp j) (i t) := by
  have h := exchangeCoinducedEvaluatedAction_transition (D lam x)
    ((x 1 : ℂ) - (x 0 : ℂ)) cU cT
    (exchangeOriginalNormalizedInducingAction_split lam x)
    (exchangeOriginalNormalizedInducingAction_nil lam x)
    ((exchangeOriginalToLocalCoinduction lam x).comp j)
    (exchangeOriginalToLocalCoinduction_compact lam x j hK) hU i hT t
  exact (LinearMap.congr_fun
    (exchangeOriginalToLocalCoinduction_evaluated_action lam x j) (i t)).symm.trans
      (h.trans (congrArg (fun F : U →ₗ[ℂ] (Z lam).V ↦
        ((x 1 : ℂ) - (x 0 : ℂ) + (cT - cU) / 2) • exchangeTraceCoefficient F (i t))
          (exchangeOriginalToLocalCoinduction_evaluation_comp lam x j)))

section HighestRows

variable [Module.Finite ℂ U] [Nontrivial U] [LieModule.IsIrreducible ℂ exchangeLie U]
    {T : Type*} [AddCommGroup T] [Module ℂ T] [Module.Finite ℂ T] [Nontrivial T]
    [LieRingModule exchangeLie T] [LieModule ℂ exchangeLie T]
    [LieModule.IsIrreducible ℂ exchangeLie T]

/-- The first coefficient on arbitrary original irreducible exchange
constituents of rows `(l,0)` and `(l+1,1)`. No polynomial identification
or Casimir eigenvalue is supplied as an assumption. -/
theorem exchangeOriginalEvaluatedAction_zero_highest
    (lam : Weight 2) (x : Fin 2 → ℝ) (l : ℕ)
    (j : U →ₗ[ℂ] (S lam x).V)
    (hK : ∀ (X : exchangeLie) (u : U), (a lam x) X.val (j u) = j ⁅X, u⁆)
    (v : U) (hv : v ≠ 0)
    (hvH : ∀ u z : ℂ, ⁅exchangeH u z, v⁆ = ((l : ℂ) * u + (0 : ℂ) * z) • v)
    (hvE₀ : ⁅exchangeE 0, v⁆ = 0) (hvE₁ : ⁅exchangeE 1, v⁆ = 0)
    (w : T) (hw : w ≠ 0)
    (hwH : ∀ u z : ℂ, ⁅exchangeH u z, w⁆ = (((l : ℂ) + 1) * u + z) • w)
    (hwE₀ : ⁅exchangeE 0, w⁆ = 0) (hwE₁ : ⁅exchangeE 1, w⁆ = 0)
    (i : T →ₗ⁅ℂ,exchangeLie⁆ (p ⊗[ℂ] U)) (t : T) :
    exchangeOriginalEvaluatedAction lam x j (i t) =
      ((x 1 : ℂ) - (x 0 : ℂ) + ((l : ℂ) + 4) / 2) •
        exchangeTraceCoefficient ((E lam x).comp j) (i t) := by
  let cU : ℂ := (exchangeCasimir (l : ℝ) 0 : ℂ)
  let cT : ℂ := (exchangeCasimir ((l : ℝ) + 1) 1 : ℂ)
  have hU (u : U) : exchangeCompactCasimir u = cU • u := by
    simpa [cU, exchangeCasimir] using
      exchangeCompactCasimir_symmetric_highest l v hv hvH hvE₀ hvE₁ u
  have hT (t : T) : exchangeCompactCasimir t = cT • t := by
    convert exchangeCompactCasimir_hook_highest l w hw hwH hwE₀ hwE₁ t using 1 <;>
      simp [cT, exchangeCasimir] <;> ring
  have h := exchangeOriginalEvaluatedAction_transition lam x cU cT j hK hU i hT t
  have hc : (cT - cU) / 2 = ((l : ℂ) + 4) / 2 := by
    have he := congrArg (fun z : ℝ ↦ (z : ℂ)) (exchange_constants (l : ℝ)).1
    simpa [cT, cU] using he
  simpa only [hc] using h

/-- The second coefficient on arbitrary original irreducible exchange
constituents of rows `(n+1,1)` and `(n+2,0)`. The parametrization includes
every positive hook degree. -/
theorem exchangeOriginalEvaluatedAction_one_highest
    (lam : Weight 2) (x : Fin 2 → ℝ) (n : ℕ)
    (j : U →ₗ[ℂ] (S lam x).V)
    (hK : ∀ (X : exchangeLie) (u : U), (a lam x) X.val (j u) = j ⁅X, u⁆)
    (v : U) (hv : v ≠ 0)
    (hvH : ∀ u z : ℂ, ⁅exchangeH u z, v⁆ = (((n : ℂ) + 1) * u + z) • v)
    (hvE₀ : ⁅exchangeE 0, v⁆ = 0) (hvE₁ : ⁅exchangeE 1, v⁆ = 0)
    (w : T) (hw : w ≠ 0)
    (hwH : ∀ u z : ℂ, ⁅exchangeH u z, w⁆ =
      (((n + 2 : ℕ) : ℂ) * u + (0 : ℂ) * z) • w)
    (hwE₀ : ⁅exchangeE 0, w⁆ = 0) (hwE₁ : ⁅exchangeE 1, w⁆ = 0)
    (i : T →ₗ⁅ℂ,exchangeLie⁆ (p ⊗[ℂ] U)) (t : T) :
    exchangeOriginalEvaluatedAction lam x j (i t) =
      ((x 1 : ℂ) - (x 0 : ℂ) + ((n : ℂ) + 2) / 2) •
        exchangeTraceCoefficient ((E lam x).comp j) (i t) := by
  let cU : ℂ := (exchangeCasimir ((n : ℝ) + 1) 1 : ℂ)
  let cT : ℂ := (exchangeCasimir ((n : ℝ) + 2) 0 : ℂ)
  have hU (u : U) : exchangeCompactCasimir u = cU • u := by
    convert exchangeCompactCasimir_hook_highest n v hv hvH hvE₀ hvE₁ u using 1 <;>
      simp [cU, exchangeCasimir] <;> ring
  have hT (t : T) : exchangeCompactCasimir t = cT • t := by
    simpa [cT, exchangeCasimir] using
      exchangeCompactCasimir_symmetric_highest (n + 2) w hw hwH hwE₀ hwE₁ t
  have h := exchangeOriginalEvaluatedAction_transition lam x cU cT j hK hU i hT t
  have hc : (cT - cU) / 2 = ((n : ℂ) + 2) / 2 := by
    have he := congrArg (fun z : ℝ ↦ (z : ℂ)) (exchange_constants ((n : ℝ) + 1)).2
    simpa [cT, cU, add_assoc, one_add_one_eq_two] using he
  simpa only [hc] using h

end HighestRows

/-- The degree-zero row, on the original standard module with original
line degrees `(l,0)`. The first local plane is the second original line. -/
theorem exchangeOriginalEvaluatedAction_zero_row (l : ℕ) (x : Fin 2 → ℝ)
    (j : exchangePolynomialDegree (J := ExchangeIndex) l →ₗ[ℂ] (S ![l, 0] x).V)
    (hK : ∀ (X : exchangeLie) (u : exchangePolynomialDegree (J := ExchangeIndex) l),
      (a ![l, 0] x) X.val (j u) = j ⁅X, u⁆)
    (i : exchangeDegreeHook (Fin 2) (l + 1) →ₗ⁅ℂ,exchangeLie⁆
      (p ⊗[ℂ] exchangePolynomialDegree (J := ExchangeIndex) l))
    (t : exchangeDegreeHook (Fin 2) (l + 1)) :
    exchangeOriginalEvaluatedAction ![l, 0] x j (i t) =
      ((x 1 : ℂ) - (x 0 : ℂ) + ((l : ℂ) + 4) / 2) •
        exchangeTraceCoefficient ((E ![l, 0] x).comp j) (i t) := by
  have h := exchangeCoinduced_zero_row (D ![l, 0] x) l
    ((x 1 : ℂ) - (x 0 : ℂ))
    (exchangeOriginalNormalizedInducingAction_split ![l, 0] x)
    (exchangeOriginalNormalizedInducingAction_nil ![l, 0] x)
    ((exchangeOriginalToLocalCoinduction ![l, 0] x).comp j)
    (exchangeOriginalToLocalCoinduction_compact ![l, 0] x j hK) i t
  exact (LinearMap.congr_fun
    (exchangeOriginalToLocalCoinduction_evaluated_action ![l, 0] x j) (i t)).symm.trans
      (h.trans (congrArg (fun F : exchangePolynomialDegree (J := ExchangeIndex) l →ₗ[ℂ]
        (Z ![l, 0]).V ↦ ((x 1 : ℂ) - (x 0 : ℂ) + ((l : ℂ) + 4) / 2) •
          exchangeTraceCoefficient F (i t))
            (exchangeOriginalToLocalCoinduction_evaluation_comp ![l, 0] x j)))

/-- The degree-one row, on the original standard module with original
line degrees `(l,1)`, has the coefficient `(x₁-x₀)+(l+1)/2`. -/
theorem exchangeOriginalEvaluatedAction_one_row (l : ℕ) (x : Fin 2 → ℝ)
    (j : exchangeDegreeHook (Fin 2) l →ₗ[ℂ] (S ![l, 1] x).V)
    (hK : ∀ (X : exchangeLie) (u : exchangeDegreeHook (Fin 2) l),
      (a ![l, 1] x) X.val (j u) = j ⁅X, u⁆)
    (i : exchangePolynomialDegree (J := ExchangeIndex) (l + 1) →ₗ⁅ℂ,exchangeLie⁆
      (p ⊗[ℂ] exchangeDegreeHook (Fin 2) l))
    (t : exchangePolynomialDegree (J := ExchangeIndex) (l + 1)) :
    exchangeOriginalEvaluatedAction ![l, 1] x j (i t) =
      ((x 1 : ℂ) - (x 0 : ℂ) + ((l : ℂ) + 1) / 2) •
        exchangeTraceCoefficient ((E ![l, 1] x).comp j) (i t) := by
  have h := exchangeCoinduced_one_row (D ![l, 1] x) l
    ((x 1 : ℂ) - (x 0 : ℂ))
    (exchangeOriginalNormalizedInducingAction_split ![l, 1] x)
    (exchangeOriginalNormalizedInducingAction_nil ![l, 1] x)
    ((exchangeOriginalToLocalCoinduction ![l, 1] x).comp j)
    (exchangeOriginalToLocalCoinduction_compact ![l, 1] x j hK) i t
  exact (LinearMap.congr_fun
    (exchangeOriginalToLocalCoinduction_evaluated_action ![l, 1] x j) (i t)).symm.trans
      (h.trans (congrArg (fun F : exchangeDegreeHook (Fin 2) l →ₗ[ℂ] (Z ![l, 1]).V ↦
        ((x 1 : ℂ) - (x 0 : ℂ) + ((l : ℂ) + 1) / 2) • exchangeTraceCoefficient F (i t))
          (exchangeOriginalToLocalCoinduction_evaluation_comp ![l, 1] x j)))

section OriginalCompactConstituent

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : TauCeti.Comodule ℂ A₀ V)

local notation "σ" => exchangeOriginalCompactAction c (Equiv.swap (0 : Fin 2) 1)

/-- The actual original compact map and an exchange constituent supply
the compact compatibility in the evaluated Casimir transition. -/
theorem exchangeOriginalCompactConstituent_transition
    (lam : Weight 2) (x : Fin 2 → ℝ) (cU cT : ℂ)
    (j : letI := c; letI := (S lam x).coaction;
      TauCeti.Comodule.Hom ℂ A₀ V (S lam x).V)
    (aU : letI : LieRingModule exchangeLie V := LieRingModule.compLieHom V σ
          letI : LieModule ℂ exchangeLie V := LieModule.compLieHom V σ
          U →ₗ⁅ℂ,exchangeLie⁆ V)
    (hU : ∀ u : U, exchangeCompactCasimir u = cU • u)
    {T : Type*} [AddCommGroup T] [Module ℂ T]
    [LieRingModule exchangeLie T] [LieModule ℂ exchangeLie T]
    (i : T →ₗ⁅ℂ,exchangeLie⁆ (p ⊗[ℂ] U))
    (hT : ∀ t : T, exchangeCompactCasimir t = cT • t) (t : T) :
    letI := c
    letI := (S lam x).coaction
    letI : LieRingModule exchangeLie V := LieRingModule.compLieHom V σ
    letI : LieModule ℂ exchangeLie V := LieModule.compLieHom V σ
    exchangeOriginalEvaluatedAction lam x (j.toLinearMap.comp aU.toLinearMap) (i t) =
      ((x 1 : ℂ) - (x 0 : ℂ) + (cT - cU) / 2) •
        exchangeTraceCoefficient ((E lam x).comp
          (j.toLinearMap.comp aU.toLinearMap)) (i t) := by
  letI := c
  letI := (S lam x).coaction
  letI : LieRingModule exchangeLie V := LieRingModule.compLieHom V σ
  letI : LieModule ℂ exchangeLie V := LieModule.compLieHom V σ
  exact exchangeOriginalEvaluatedAction_transition lam x cU cT
    (j.toLinearMap.comp aU.toLinearMap)
    (exchangeOriginalCompactMap_comp_intertwines c (Equiv.swap (0 : Fin 2) 1)
      (S lam x) j aU) hU i hT t

/-- The first exchange row on an actual constituent of an original
compact source. Its compact compatibility is constructed above. -/
theorem exchangeOriginalCompactConstituent_zero_row (l : ℕ) (x : Fin 2 → ℝ)
    (j : letI := c; letI := (S ![l, 0] x).coaction;
      TauCeti.Comodule.Hom ℂ A₀ V (S ![l, 0] x).V)
    (aU : letI : LieRingModule exchangeLie V := LieRingModule.compLieHom V σ
          letI : LieModule ℂ exchangeLie V := LieModule.compLieHom V σ
          exchangePolynomialDegree (J := ExchangeIndex) l →ₗ⁅ℂ,exchangeLie⁆ V)
    (i : exchangeDegreeHook (Fin 2) (l + 1) →ₗ⁅ℂ,exchangeLie⁆
      (p ⊗[ℂ] exchangePolynomialDegree (J := ExchangeIndex) l))
    (t : exchangeDegreeHook (Fin 2) (l + 1)) :
    letI := c
    letI := (S ![l, 0] x).coaction
    letI : LieRingModule exchangeLie V := LieRingModule.compLieHom V σ
    letI : LieModule ℂ exchangeLie V := LieModule.compLieHom V σ
    exchangeOriginalEvaluatedAction ![l, 0] x (j.toLinearMap.comp aU.toLinearMap) (i t) =
      ((x 1 : ℂ) - (x 0 : ℂ) + ((l : ℂ) + 4) / 2) •
        exchangeTraceCoefficient ((E ![l, 0] x).comp
          (j.toLinearMap.comp aU.toLinearMap)) (i t) := by
  letI := c
  letI := (S ![l, 0] x).coaction
  letI : LieRingModule exchangeLie V := LieRingModule.compLieHom V σ
  letI : LieModule ℂ exchangeLie V := LieModule.compLieHom V σ
  exact exchangeOriginalEvaluatedAction_zero_row l x (j.toLinearMap.comp aU.toLinearMap)
    (exchangeOriginalCompactMap_comp_intertwines c (Equiv.swap (0 : Fin 2) 1)
      (S ![l, 0] x) j aU) i t

/-- The second exchange row on an actual constituent of an original
compact source, with the same original maps and normalization. -/
theorem exchangeOriginalCompactConstituent_one_row (l : ℕ) (x : Fin 2 → ℝ)
    (j : letI := c; letI := (S ![l, 1] x).coaction;
      TauCeti.Comodule.Hom ℂ A₀ V (S ![l, 1] x).V)
    (aU : letI : LieRingModule exchangeLie V := LieRingModule.compLieHom V σ
          letI : LieModule ℂ exchangeLie V := LieModule.compLieHom V σ
          exchangeDegreeHook (Fin 2) l →ₗ⁅ℂ,exchangeLie⁆ V)
    (i : exchangePolynomialDegree (J := ExchangeIndex) (l + 1) →ₗ⁅ℂ,exchangeLie⁆
      (p ⊗[ℂ] exchangeDegreeHook (Fin 2) l))
    (t : exchangePolynomialDegree (J := ExchangeIndex) (l + 1)) :
    letI := c
    letI := (S ![l, 1] x).coaction
    letI : LieRingModule exchangeLie V := LieRingModule.compLieHom V σ
    letI : LieModule ℂ exchangeLie V := LieModule.compLieHom V σ
    exchangeOriginalEvaluatedAction ![l, 1] x (j.toLinearMap.comp aU.toLinearMap) (i t) =
      ((x 1 : ℂ) - (x 0 : ℂ) + ((l : ℂ) + 1) / 2) •
        exchangeTraceCoefficient ((E ![l, 1] x).comp
          (j.toLinearMap.comp aU.toLinearMap)) (i t) := by
  letI := c
  letI := (S ![l, 1] x).coaction
  letI : LieRingModule exchangeLie V := LieRingModule.compLieHom V σ
  letI : LieModule ℂ exchangeLie V := LieModule.compLieHom V σ
  exact exchangeOriginalEvaluatedAction_one_row l x (j.toLinearMap.comp aU.toLinearMap)
    (exchangeOriginalCompactMap_comp_intertwines c (Equiv.swap (0 : Fin 2) 1)
      (S ![l, 1] x) j aU) i t

end OriginalCompactConstituent

section UntwistedOriginalCompactConstituent

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : TauCeti.Comodule ℂ A₀ V)
local notation "σ₀" => exchangeOriginalUnsignedCompactAction c (Equiv.swap (0 : Fin 2) 1)

/-- A constituent of the untwisted compact source maps to the original
standard module through its original compact map and the exact fixed
quarter-turn. Compact compatibility is proved from those original maps. -/
theorem exchangeOriginalUntwistedConstituent_compact
    (lam : Weight 2) (x : Fin 2 → ℝ)
    (j : letI := c; letI := (S lam x).coaction;
      TauCeti.Comodule.Hom ℂ A₀ V (S lam x).V)
    (i : letI : LieRingModule exchangeLie V := LieRingModule.compLieHom V σ₀
         letI : LieModule ℂ exchangeLie V := LieModule.compLieHom V σ₀
         U →ₗ⁅ℂ,exchangeLie⁆ V) (X : exchangeLie) (u : U) :
    letI := c
    letI := (S lam x).coaction
    letI : LieRingModule exchangeLie V := LieRingModule.compLieHom V σ₀
    letI : LieModule ℂ exchangeLie V := LieModule.compLieHom V σ₀
    (a lam x) X.val
        (((j.toLinearMap.comp (exchangeOriginalQuarterTurn c).toLinearMap).comp i.toLinearMap) u) =
      ((j.toLinearMap.comp (exchangeOriginalQuarterTurn c).toLinearMap).comp i.toLinearMap)
        ⁅X, u⁆ := by
  letI := c
  letI := (S lam x).coaction
  letI : LieRingModule exchangeLie V := LieRingModule.compLieHom V σ₀
  letI : LieModule ℂ exchangeLie V := LieModule.compLieHom V σ₀
  change (S lam x).action (exchangeOriginalLieHom (Equiv.swap (0 : Fin 2) 1) X.val)
    (j (exchangeOriginalQuarterTurn c (i u))) = j (exchangeOriginalQuarterTurn c (i ⁅X, u⁆))
  exact (exchangeOriginalCompactMap_untwisted c (S lam x) j
    (Equiv.swap (0 : Fin 2) 1) X (i u)).trans
      (congrArg (fun v : V ↦ j (exchangeOriginalQuarterTurn c v))
        (i.map_lie X u).symm)

/-- The original evaluated Casimir formula applies to the untwisted
constituents used in the Frobenius classification, after the constructed
quarter-turn. The inducing normalization and both compact comparisons
are thereby supplied by the original datum. -/
theorem exchangeOriginalUntwistedConstituent_transition
    (lam : Weight 2) (x : Fin 2 → ℝ) (cU cT : ℂ)
    (j : letI := c; letI := (S lam x).coaction;
      TauCeti.Comodule.Hom ℂ A₀ V (S lam x).V)
    (aU : letI : LieRingModule exchangeLie V := LieRingModule.compLieHom V σ₀
          letI : LieModule ℂ exchangeLie V := LieModule.compLieHom V σ₀
          U →ₗ⁅ℂ,exchangeLie⁆ V)
    (hU : ∀ u : U, exchangeCompactCasimir u = cU • u)
    {T : Type*} [AddCommGroup T] [Module ℂ T]
    [LieRingModule exchangeLie T] [LieModule ℂ exchangeLie T]
    (i : T →ₗ⁅ℂ,exchangeLie⁆ (p ⊗[ℂ] U))
    (hT : ∀ t : T, exchangeCompactCasimir t = cT • t) (t : T) :
    letI := c
    letI := (S lam x).coaction
    letI : LieRingModule exchangeLie V := LieRingModule.compLieHom V σ₀
    letI : LieModule ℂ exchangeLie V := LieModule.compLieHom V σ₀
    let J := (j.toLinearMap.comp (exchangeOriginalQuarterTurn c).toLinearMap).comp aU.toLinearMap
    exchangeOriginalEvaluatedAction lam x J (i t) =
      ((x 1 : ℂ) - (x 0 : ℂ) + (cT - cU) / 2) •
        exchangeTraceCoefficient ((E lam x).comp J) (i t) := by
  letI := c
  letI := (S lam x).coaction
  letI : LieRingModule exchangeLie V := LieRingModule.compLieHom V σ₀
  letI : LieModule ℂ exchangeLie V := LieModule.compLieHom V σ₀
  exact exchangeOriginalEvaluatedAction_transition lam x cU cT
    ((j.toLinearMap.comp (exchangeOriginalQuarterTurn c).toLinearMap).comp aU.toLinearMap)
    (exchangeOriginalUntwistedConstituent_compact c lam x j aU) hU i hT t

end UntwistedOriginalCompactConstituent

private theorem untwisted_evaluation_comp
    {U V W Y B' : Type} [AddCommMonoid U] [Module ℂ U] [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W] [AddCommMonoid Y] [Module ℂ Y]
    [AddCommMonoid B'] [Module ℂ B']
    (G : Y →ₗ[ℂ] B') (f : V →ₗ[ℂ] Y) (E₀ : W →ₗ[ℂ] Y)
    (j₀ : V →ₗ[ℂ] W) (F₀ : U →ₗ[ℂ] V) (rot rot' : U →ₗ[ℂ] U)
    (hf : ∀ v, f v = E₀ (j₀ v)) (hD : ∀ w, rot' w = rot w) :
    G.comp (f.comp (F₀.comp rot)) = G.comp (E₀.comp (j₀.comp (F₀.comp rot'))) := by
  exact LinearMap.ext fun w ↦ congrArg G
    ((hf (F₀ (rot w))).trans (congrArg (fun v ↦ E₀ (j₀ (F₀ v))) (hD w).symm))

set_option allowUnsafeReducibility true in
attribute [local reducible] quaternionicResidualOrdinaryUntwistedTensorMap
set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
  OrdinaryInduction.NormalizedData.parameterEvaluationFixedFibre

set_option maxHeartbeats 2000000 in
/-- The Frobenius map already used in the local classification is the
evaluation of the same original compact map after its original product
identification and the constructed negative quarter-turn. -/
theorem exchangeOriginalUntwistedFrobenius_evaluation
    (τ η : CompactType (quaternionicCompactCoordinateAlgebra 2))
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra 2 2))
    (hprod : IsRationalProductCompactType τ η δ)
    (lam : Weight 2) (x : Fin 2 → ℝ)
    (j : letI := δ.action; letI := (S lam x).coaction;
      TauCeti.Comodule.Hom ℂ A₀ (Fin δ.dim → ℂ) (S lam x).V) :
    letI := δ.action
    letI := (S lam x).coaction
    letI := productRationalTensor τ.action η.action
    let F : TauCeti.Comodule.Hom ℂ A₀
        ((Fin τ.dim → ℂ) ⊗[ℂ] (Fin η.dim → ℂ)) (Fin δ.dim → ℂ) := hprod.choose
    let f := (N).parameterEvaluationFixedFibre (P).preservesBracket (χ lam x) (Z lam)
      δ.action (quaternionicResidualOrdinaryStandardParameters_value 2 0 lam x) j
    quaternionicResidualOrdinaryUntwistedTensorMap 2 0 τ η δ hprod lam f =
      (quaternionicResidualOrdinarySymmetricCoefficientCoordinates 2 0 lam).toLinearMap.comp
        ((E lam x).comp (j.toLinearMap.comp
          (F.toLinearMap.comp
            (exchangeOriginalQuarterTurn (productRationalTensor τ.action η.action)).toLinearMap))) := by
  intro F f
  letI := δ.action
  letI := (S lam x).coaction
  letI := productRationalTensor τ.action η.action
  letI : TauCeti.Comodule ℂ B (Fin δ.dim → ℂ) :=
    TauCeti.Comodule.Corestrict (N).parabolicData.compact.coordinate.toCoalgHom
  letI := (Z lam).coaction
  exact untwisted_evaluation_comp
    (quaternionicResidualOrdinarySymmetricCoefficientCoordinates 2 0 lam).toLinearMap
    f.toLinearMap (E lam x) j.toLinearMap F.toLinearMap
    (TensorProduct.map LinearMap.id (quaternionicCompactSymplecticRepresentation 2 η.action
      (symplecticSignConjugatingElement (Fin 2))))
    (exchangeOriginalQuarterTurn (productRationalTensor τ.action η.action)).toLinearMap
    ((N).parameterEvaluationFixedFibre_apply (P).preservesBracket (χ lam x) (Z lam)
      δ.action (quaternionicResidualOrdinaryStandardParameters_value 2 0 lam x) j)
    (exchangeOriginalQuarterTurn_tensor τ.action η.action)

end ClassicalFPP.SectionFive
