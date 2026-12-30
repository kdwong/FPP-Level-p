import AlgebraicFPP.CartanReciprocity

/-! Identification of the Cartan twist with a conjugate ordinary induction. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.SectionSeven
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 5200
set_option maxHeartbeats 760000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.Representations

/-- Suppose that two evaluations admit unique lifts of each other
and that both admit unique lifts of themselves. Then the unique
lifts in the two directions are mutually inverse. -/
theorem iso_of_reciprocal_evaluations
    {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates A g} [P.Presentation] (X Y : Representations.{0} P)
    {U : Type} [AddCommGroup U] [Module ℂ U] (e : X.V →ₗ[ℂ] U) (f : Y.V →ₗ[ℂ] U)
    (he : ∃! F : X.V →ₗ[ℂ] X.V, X.Intertwines X F ∧ e.comp F = e)
    (hf : ∃! F : Y.V →ₗ[ℂ] Y.V, Y.Intertwines Y F ∧ f.comp F = f)
    (hej : ∃ F : X.V →ₗ[ℂ] Y.V, X.Intertwines Y F ∧ f.comp F = e)
    (hfk : ∃ F : Y.V →ₗ[ℂ] X.V, Y.Intertwines X F ∧ e.comp F = f) :
    ∃ E : X ≅ Y, f.comp (linearMap E.hom) = e := by
  obtain ⟨j, hj, hje⟩ := hej
  obtain ⟨k, hk, hke⟩ := hfk
  have hkj : k.comp j = LinearMap.id :=
    he.unique ⟨intertwines_comp hk hj, by rw [← LinearMap.comp_assoc, hke, hje]⟩
      ⟨intertwines_id X, LinearMap.comp_id _⟩
  have hjk : j.comp k = LinearMap.id :=
    hf.unique ⟨intertwines_comp hj hk, by rw [← LinearMap.comp_assoc, hje, hke]⟩
      ⟨intertwines_id Y, LinearMap.comp_id _⟩
  exact ⟨isoOfLinearEquiv (LinearEquiv.ofLinearMap j k hjk hkj) hj, hje⟩

end ClassicalFPP.Representations

namespace ClassicalFPP.OrdinaryInduction.NormalizedData


attribute [local instance 100] LieRing.ofAssociativeRing
open ClassicalFPP.SectionFour

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀} [R : P.pairCoordinates.Presentation]

local notation "g" => ℂ ⊗[ℝ] g₀
local notation "θ" => complexificationLieEquiv P.theta

variable (h : CartanEquivariant P)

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

/-- Reindex the action on the coefficient before applying either
of the induction adjunctions. -/
private theorem conjugateFibre_iff
    (N' : NormalizedData P.pairCoordinates L)
    (χ' : PairCharacter N'.parabolicData.parabolicPair)
    (p : N'.parabolicData.parabolic ≃ₗ⁅ℂ⁆ (q)) (hp : ∀ x, (θ) x.val = (p x).val)
    (hr : (r) = N'.parabolicData.compact.coordinate.toCoalgHom.toLinearMap)
    (hproj : ∀ x, N.parabolicData.projection (p x) = N'.parabolicData.projection x)
    (hd : ∀ x, N.halfDensity.differential (p x) + χ.differential (p x) =
      N'.halfDensity.differential x + χ'.differential x)
    (hχ : (χ.value : B) = 1) (hχ' : (χ'.value : B) = 1)
    (X : Representations.{0} P.pairCoordinates) (f : X.V →ₗ[ℂ] Z.V) :
    Representations.IntertwinesRestriction (j) (r) X (Fibre) f ↔
      Representations.IntertwinesRestriction N'.parabolicData.parabolic.incl
        N'.parabolicData.compact.coordinate.toCoalgHom.toLinearMap X
        (pairCharacterTwist χ' (N'.inflationFunctor.obj Z)) f := by
  let V := pairCharacterTwist χ' (N'.inflationFunctor.obj Z)
  have hW : (Fibre).coaction = V.coaction :=
    (N.parameterFibre_coaction_eq χ Z hχ).trans (N'.parameterFibre_coaction_eq χ' Z hχ').symm
  have hco : (Fibre).coact = V.coact :=
    congrArg (fun c : TauCeti.Comodule ℂ B Z.V ↦ c.coact) hW
  have hji (x : N'.parabolicData.parabolic) : (j) (p x) = x.val := by
    change (θ) (p x).val = x.val
    rw [← hp x, SectionSix.parabolic_complexTheta_involutive (P := P)]
  have hact (x : N'.parabolicData.parabolic) (v : Z.V) :
      (Fibre).action (p x) v = V.action x v := by
    unfold V
    rw [N.parameterFibre_action, N'.parameterFibre_action, hproj, hd]
  constructor
  · intro he
    refine ⟨fun x v ↦ ?_, ?_⟩
    · change f (X.action x.val v) = V.action x (f v)
      rw [← hji x, ← hact]
      exact he.1 (p x) v
    · change V.coact.comp f =
        (TensorProduct.map f N'.parabolicData.compact.coordinate.toCoalgHom.toLinearMap).comp X.coact
      rw [← hco, ← hr]
      exact he.2
  · intro hf
    refine ⟨fun x v ↦ ?_, ?_⟩
    · obtain ⟨y, rfl⟩ := p.surjective x
      change f (X.action ((j) (p y)) v) = (Fibre).action (p y) (f v)
      rw [hji y, hact y]
      exact hf.1 y v
    · rw [hco, hr]
      exact hf.2

/-- Conjugate restrictions identify the represented functors. -/
private theorem iso_of_ordinary_universal_properties
    (N' : NormalizedData P.pairCoordinates L)
    (χ' : PairCharacter N'.parabolicData.parabolicPair)
    (X Y : Representations.{0} P.pairCoordinates) (e : X.V →ₗ[ℂ] Z.V) (f : Y.V →ₗ[ℂ] Z.V)
    (a : ∀ (W : Representations.{0} P.pairCoordinates) (φ : W.V →ₗ[ℂ] Z.V),
      Representations.IntertwinesRestriction (j) (r) W (Fibre) φ ↔
      Representations.IntertwinesRestriction N'.parabolicData.parabolic.incl
        N'.parabolicData.compact.coordinate.toCoalgHom.toLinearMap W
        (pairCharacterTwist χ' (N'.inflationFunctor.obj Z)) φ)
    (he : Representations.IntertwinesRestriction (j) (r) X (Fibre) e)
    (hf : Representations.IntertwinesRestriction N'.parabolicData.parabolic.incl
      N'.parabolicData.compact.coordinate.toCoalgHom.toLinearMap Y
      (pairCharacterTwist χ' (N'.inflationFunctor.obj Z)) f)
    (hx : ∀ (W : Representations.{0} P.pairCoordinates) (φ : W.V →ₗ[ℂ] Z.V),
      Representations.IntertwinesRestriction (j) (r) W (Fibre) φ →
      ∃! F : W.V →ₗ[ℂ] X.V, W.Intertwines X F ∧ e.comp F = φ)
    (hy : ∀ (W : Representations.{0} P.pairCoordinates) (φ : W.V →ₗ[ℂ] Z.V),
      Representations.IntertwinesRestriction N'.parabolicData.parabolic.incl
        N'.parabolicData.compact.coordinate.toCoalgHom.toLinearMap W
        (pairCharacterTwist χ' (N'.inflationFunctor.obj Z)) φ →
      ∃! F : W.V →ₗ[ℂ] Y.V, W.Intertwines Y F ∧ f.comp F = φ) :
    ∃ E : X ≅ Y, f.comp (Representations.linearMap E.hom) = e :=
  Representations.iso_of_reciprocal_evaluations X Y e f (hx X e he) (hy Y f hf)
    (hy X e ((a X e).mp he)).exists (hx Y f ((a Y f).mpr hf)).exists

/-- Conjugating the ordinary parabolic by the Cartan involution
transports the normalized induction to the Cartan twist. The
isomorphism preserves the given evaluations at the identity. -/
theorem twisted_parameterIso_of_conjugate_data
    (N' : NormalizedData P.pairCoordinates L)
    (χ' : PairCharacter N'.parabolicData.parabolicPair)
    (p : N'.parabolicData.parabolic ≃ₗ⁅ℂ⁆ (q)) (hp : ∀ x, (θ) x.val = (p x).val)
    (hr : (r) = N'.parabolicData.compact.coordinate.toCoalgHom.toLinearMap)
    (hproj : ∀ x, N.parabolicData.projection (p x) = N'.parabolicData.projection x)
    (hd : ∀ x, N.halfDensity.differential (p x) + χ.differential (p x) =
      N'.halfDensity.differential x + χ'.differential x)
    (hχ : (χ.value : B) = 1) (hχ' : (χ'.value : B) = 1) :
    ∃ E : twisted h (S) ≅ ((N'.parameterFunctor χ' P.preservesBracket).obj Z),
      (N'.parameterEvaluation P.preservesBracket χ' Z).comp (Representations.linearMap E.hom) =
        (ev) := by
  exact iso_of_ordinary_universal_properties N χ Z N' χ' (twisted h (S))
    ((N'.parameterFunctor χ' P.preservesBracket).obj Z)
    (ev) (N'.parameterEvaluation P.preservesBracket χ' Z)
    (conjugateFibre_iff N χ Z N' χ' p hp hr hproj hd hχ hχ')
    (twisted_parameterEvaluation_intertwines h N χ Z)
    (N'.parameterEvaluation_intertwinesRestriction P.preservesBracket χ' Z)
    (twisted_parameterEvaluation_existsUnique_lift h N χ Z)
    (N'.parameterEvaluation_existsUnique_lift P.preservesBracket χ' Z)

end ClassicalFPP.OrdinaryInduction.NormalizedData
