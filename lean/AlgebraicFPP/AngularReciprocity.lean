import SharedGK.Modules.Basic
import AlgebraicFPP.AngularParabolic
import AlgebraicFPP.AngularChamber
import AlgebraicFPP.CartanReciprocity

/-! Chamber equations for ordinary induction and its Cartan twist. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.SectionSeven
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 4600
set_option maxHeartbeats 845000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.NormalizedData
open Angular



attribute [local instance 100] LieRing.ofAssociativeRing
open ClassicalFPP.SectionFour

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀} [R : P.pairCoordinates.Presentation]

local notation "g" => ℂ ⊗[ℝ] g₀
local notation "θ" => complexificationLieEquiv P.theta

variable {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  {L : GKCoordinates B l} [L.Presentation]
  (N : NormalizedData P.pairCoordinates L)
  (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L)

local notation "Fibre" => pairCharacterTwist χ (N.inflationFunctor.obj Z)
local notation "q" => N.parabolicData.parabolic
local notation "r" => N.parabolicData.compact.coordinate.toCoalgHom.toLinearMap
local notation "S" => (N.parameterFunctor χ P.preservesBracket).obj Z
local notation "ev" => N.parameterEvaluation P.preservesBracket χ Z
local notation "j" => (θ).toLieHom.comp (q).incl

local notation "u" => N.parabolicData.compact.coordinate.toAlgHom

/-- Scalar differential of a normalized inducing fibre with trivial
infinitesimal coefficient. -/
def inducingScalar : Module.Dual ℂ (q) :=
  N.halfDensity.differential.toLinearMap + χ.differential.toLinearMap

theorem inducingScalar_kills (X Y : q) : N.inducingScalar χ ⁅X,Y⁆ = 0 := by
  change N.halfDensity.differential ⁅X,Y⁆ + χ.differential ⁅X,Y⁆ = 0
  rw [LieHom.map_lie, LieHom.map_lie]
  simp only [Ring.lie_def, mul_comm, sub_self, add_zero]

variable (C : PositiveCartan (ℂ ⊗[ℝ] g₀)) (T : C.h) (lam₀ : Module.Dual ℂ C.h)

theorem parameterFibre_iff_chamber (hχ : (χ.value : B) = 1)
    (hZ : ∀ X v, Z.action X v = 0) (hB : AlgebraicPointsSeparate B)
    (φ : (q) →ₗ⁅ℂ⁆ (g)) (hφ : ParabolicCharacter C T φ (N.inducingScalar χ) lam₀)
    (X : Representations.{0} P.pairCoordinates) (e : X.V →ₗ[ℂ] Z.V) :
    Representations.IntertwinesRestriction φ (r) X (Fibre) e ↔
      Chamber P.pairCoordinates (u) Z.coaction C.h lam₀ (positive C T) X e := by
  have ha (Y : q) (v : Z.V) : (Fibre).action Y v = N.inducingScalar χ Y • v := by
    rw [N.parameterFibre_action, hZ, zero_add]
    rfl
  have hco : (Fibre).coact = Z.coact :=
    congrArg (fun c : TauCeti.Comodule ℂ B Z.V ↦ c.coact)
      (N.parameterFibre_coaction_eq χ Z hχ)
  unfold Representations.IntertwinesRestriction Chamber
  rw [compact_iff (u) Z.coaction hB X e, ← hφ.equations X.action e, hco]
  simp only [ha]
  exact and_comm

/-- Evaluation represents the equations in the original chamber. -/
theorem represents_chamber (hχ : (χ.value : B) = 1)
    (hZ : ∀ X v, Z.action X v = 0) (hB : AlgebraicPointsSeparate B)
    (hφ : ParabolicCharacter C T (q).incl (N.inducingScalar χ) lam₀) :
    Represents (Chamber P.pairCoordinates (u) Z.coaction C.h lam₀ (positive C T)) (S) (ev) := by
  have he := N.parameterFibre_iff_chamber χ Z C T lam₀ hχ hZ hB (q).incl hφ
  exact ⟨(he _ _).mp (N.parameterEvaluation_intertwinesRestriction P.preservesBracket χ Z),
    fun X e he' ↦ N.parameterEvaluation_existsUnique_lift P.preservesBracket χ Z X e
      ((he _ _).mpr he')⟩

/-- Evaluation on the Cartan twist represents the equations in the
negative chamber with negated Cartan differential. -/
theorem represents_twisted_chamber (hχ : (χ.value : B) = 1)
    (hZ : ∀ X v, Z.action X v = 0) (hB : AlgebraicPointsSeparate B)
    (hφ : ParabolicCharacter C T (q).incl (N.inducingScalar χ) lam₀)
    (h : CartanEquivariant P) (hs : ∀ X : C.h, (θ) X.val = -X.val) :
    Represents (Chamber P.pairCoordinates (u) Z.coaction C.h (-lam₀) (positive C (-T)))
      (twisted h (S)) (ev) := by
  have hφ' := hφ.reverse (θ) hs (SectionSix.parabolic_complexTheta_involutive (P := P))
  have he := N.parameterFibre_iff_chamber χ Z C (-T) (-lam₀) hχ hZ hB (j) hφ'
  exact ⟨(he _ _).mp (twisted_parameterEvaluation_intertwines h N χ Z),
    fun X e he' ↦ twisted_parameterEvaluation_existsUnique_lift h N χ Z X e
      ((he _ _).mpr he')⟩

end ClassicalFPP.OrdinaryInduction.NormalizedData
