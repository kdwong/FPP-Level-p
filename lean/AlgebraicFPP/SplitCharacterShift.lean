import AlgebraicFPP.AbelianOrdinaryProjection
import ClassicalFPP.OrdinaryCompactEvaluation

/-! Moving a character from an abelian Levi to the ordinary parameter. -/
noncomputable section

open CategoryTheory ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates A g} [P.Presentation] (L : GKCoordinates B l)

/-- A functional on the quotient by the compact tangent algebra
defines a character trivial on the compact group when the Levi is
abelian and the compact group acts trivially on its Lie algebra. -/
def splitLeviCharacter (hb : ∀ x y : l, ⁅x,y⁆ = 0)
    (ha : ∀ x : l, L.adjoint.coact x = x ⊗ₜ[ℂ] (1 : B))
    (η : Module.Dual ℂ (splitQuotient L)) : PairCharacter L where
  value := 1
  differential := {
    toLinearMap := η.comp (LinearMap.range L.inclusion.toLinearMap).mkQ
    map_lie' := by
      intro x y
      rw [hb, Ring.lie_def, mul_comm, sub_self]
      exact map_zero (η.comp (LinearMap.range L.inclusion.toLinearMap).mkQ) }
  adjoint := by
    intro x
    rw [ha, LinearMap.rTensor_tmul]
    rfl
  tangent := by
    intro D
    change η ((LinearMap.range L.inclusion.toLinearMap).mkQ (L.inclusion D)) =
      tangentFunctional B D 1
    have hd : (LinearMap.range L.inclusion.toLinearMap).mkQ (L.inclusion D) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨D, rfl⟩
    rw [hd, map_zero]
    change 0 = Coalgebra.counit (R := ℂ) (D.val 1)
    rw [D.val.map_one_eq_zero, map_zero]

/-- Half the difference between a weight and its Cartan transform
defines a functional on the split quotient. -/
def splitPart (T : l →ₗ[ℂ] l) (hf : ∀ D, T (L.inclusion D) = L.inclusion D)
    (χ : Module.Dual ℂ l) : Module.Dual ℂ (splitQuotient L) := by
  refine (LinearMap.range L.inclusion.toLinearMap).liftQ
    ((1 / 2 : ℂ) • (χ - χ.comp T)) ?_
  rintro _ ⟨D, rfl⟩
  change (1 / 2 : ℂ) • (χ (L.inclusion D) - χ (T (L.inclusion D))) = 0
  rw [hf, sub_self, smul_zero]

theorem splitPart_apply (T : l →ₗ[ℂ] l) (hf : ∀ D, T (L.inclusion D) = L.inclusion D)
    (χ : Module.Dual ℂ l) (x : l) :
    splitPart L T hf χ ((LinearMap.range L.inclusion.toLinearMap).mkQ x) =
      (1 / 2 : ℂ) * (χ x - χ (T x)) := rfl

variable {L} [L.Presentation]

namespace NormalizedData

variable (N : NormalizedData P L) (Z : Representations.{u} L)

local notation "W" χ:max X:max => pairCharacterTwist χ (N.inflationFunctor.obj X)

private theorem shift_sum {V : Type u} [AddCommGroup V] [Module ℂ V]
    (x y v : V) (d s t c : ℂ) (hh : t + s = c) (he : y = x + t • v) :
    x + (d+c) • v = y + (d+s) • v := by
  rw [he, ← hh, add_smul, add_smul, add_smul]
  abel

private theorem shift_identity_action (χ ψ : PairCharacter N.parabolicData.parabolicPair)
    (τ : PairCharacter L)
    (hshift : ∀ U, τ.differential (N.parabolicData.projection U) +
      ψ.differential U = χ.differential U) (X : N.parabolicData.parabolic) (v : Z.V) :
    (W χ Z).action X v = (W ψ (pairCharacterTwist τ Z)).action X v := by
  refine (N.parameterFibre_action χ Z X v).trans (Eq.trans ?_
    (N.parameterFibre_action ψ (pairCharacterTwist τ Z) X v).symm)
  exact shift_sum (Z.action (N.parabolicData.projection X) v)
    ((pairCharacterTwist τ Z).action (N.parabolicData.projection X) v) v
    (N.halfDensity.differential X) (ψ.differential X)
    (τ.differential (N.parabolicData.projection X)) (χ.differential X)
    (hshift X) (pairCharacterTwist_action τ Z _ v)

private theorem iso_of_action_coaction {C k : Type u} [CommRing C] [HopfAlgebra ℂ C]
    [LieRing k] [LieAlgebra ℂ k] {Q : GKCoordinates C k} [Q.Presentation]
    (X Y : Representations.{u} Q) (f : X.V ≃ₗ[ℂ] Y.V)
    (h : ∀ x v, f (X.action x v) = Y.action x (f v))
    (hc : Y.coact.comp f.toLinearMap =
      (TensorProduct.map f.toLinearMap LinearMap.id).comp X.coact) :
    Nonempty (X ≅ Y) :=
  ⟨Representations.isoOfLinearEquiv f ⟨h,hc⟩⟩

private theorem coaction_identity {V : Type u} [AddCommGroup V] [Module ℂ V]
    (c d : TauCeti.Comodule ℂ B V) (h : HEq c d) :
    d.coact.comp (LinearEquiv.refl ℂ V).toLinearMap =
      (TensorProduct.map (LinearEquiv.refl ℂ V).toLinearMap LinearMap.id).comp c.coact := by
  change d.coact.comp LinearMap.id = (TensorProduct.map LinearMap.id LinearMap.id).comp c.coact
  rw [eq_of_heq h, TensorProduct.map_id, LinearMap.comp_id, LinearMap.id_comp]

private theorem shift_coaction (χ ψ : PairCharacter N.parabolicData.parabolicPair)
    (τ : PairCharacter L) (hχ : (χ.value : B) = 1) (hψ : (ψ.value : B) = 1)
    (hτ : (τ.value : B) = 1) :
    HEq (W χ Z).coaction (W ψ (pairCharacterTwist τ Z)).coaction := by
  have h₁ := heq_of_eq (N.parameterFibre_coaction_eq χ Z hχ)
  have h₂ := heq_of_eq (N.parameterFibre_coaction_eq ψ (pairCharacterTwist τ Z) hψ)
  have h₃ := heq_of_eq (twist_coaction_of_compact_value_one τ Z hτ)
  exact h₁.trans (h₂.trans h₃).symm

set_option maxHeartbeats 1150000 in
/-- On the normalized parabolic fibre, shifting the Levi character
and subtracting its pullback from the parameter preserves both actions. -/
theorem parameterFibre_iso_of_shift (χ ψ : PairCharacter N.parabolicData.parabolicPair)
    (τ : PairCharacter L) (hχ : (χ.value : B) = 1) (hψ : (ψ.value : B) = 1)
    (hτ : (τ.value : B) = 1)
    (hshift : ∀ U, τ.differential (N.parabolicData.projection U) +
      ψ.differential U = χ.differential U) :
    Nonempty ((W χ Z) ≅ (W ψ (pairCharacterTwist τ Z))) :=
  iso_of_action_coaction (W χ Z) (W ψ (pairCharacterTwist τ Z))
    (LinearEquiv.refl ℂ Z.V) (N.shift_identity_action Z χ ψ τ hshift)
    (coaction_identity (V := Z.V) (W χ Z).coaction (W ψ (pairCharacterTwist τ Z)).coaction
      (N.shift_coaction Z χ ψ τ hχ hψ hτ))

/-- Shifting by the same differential between coefficient and parameter
does not change the normalized induced module. -/
theorem parameterIso_of_shift (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ ψ : PairCharacter N.parabolicData.parabolicPair) (τ : PairCharacter L)
    (hχ : (χ.value : B) = 1) (hψ : (ψ.value : B) = 1) (hτ : (τ.value : B) = 1)
    (hshift : ∀ U, τ.differential (N.parabolicData.projection U) +
      ψ.differential U = χ.differential U) :
    Nonempty (((N.parameterFunctor χ hP).obj Z) ≅
      ((N.parameterFunctor ψ hP).obj (pairCharacterTwist τ Z))) := by
  obtain ⟨e⟩ := N.parameterFibre_iso_of_shift Z χ ψ τ hχ hψ hτ hshift
  let F := RationalCoinduction.lieCoinductionFunctor
    N.parabolicData.parabolic N.parabolicData.ambientPair N.parabolicData.parabolicPair
    N.parabolicData.ambient_bracket N.parabolicData.parabolic_adjoint
    N.parabolicData.parabolic_inclusion ⋙ Representations.zuckermanFunctor hP
      N.parabolicData.compact.coordinate.toCoalgHom.toLinearMap
  exact ⟨F.mapIso e⟩

end NormalizedData
end ClassicalFPP.OrdinaryInduction
