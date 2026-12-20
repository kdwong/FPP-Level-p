import ClassicalFPP.SectionFourZeroSignFibreMultiplicity
import ClassicalFPP.SectionFourZeroMovingAction

/-! The moving evaluated action for the prescribed finite sign character in the
minimal symplectic principal series. -/

noncomputable section

open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct Classical BigOperators

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxErrors 1
set_option maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing
set_option allowUnsafeReducibility true in
attribute [local reducible] originalNativeCompactWeightData

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification


set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section GenericEvaluation

variable {r : ℕ} {B l : Type} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing l] [LieAlgebra ℂ l] {T : AlgebraicPair B l}
  (N : OrdinaryInduction.ZeroFinePrincipalData r T) (Z : PairModule.{0} T)
  (ν : Module.Dual ℂ (Fin r → ℂ))

/-- Evaluation of the specified normalized principal module at the identity. -/
def zeroPrincipalEvaluation : (N.principal Z ν).V →ₗ[ℂ] Z.V :=
  N.induction.parameterEvaluation (originalSymplecticCartanPair r).preservesBracket
    (N.split.character ν) Z

/-- The compact coaction of that same principal module. -/
@[instance_reducible] def zeroPrincipalCompactCoaction :
    TauCeti.Comodule ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra r) (N.principal Z ν).V :=
  (N.principal Z ν).coaction

end GenericEvaluation

private theorem exists_moving_family_of_fixed_coordinates
    {A g U W T E : Type} [CommRing A] [HopfAlgebra ℂ A]
    [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    [dU : TauCeti.Comodule ℂ A U] [dW : TauCeti.Comodule ℂ A W]
    {P : AlgebraicPair A g} (J : T → PairModule.{0} P)
    (ev : ∀ t, (J t).V →ₗ[ℂ] ℂ) (shift : T → E → ℂ → T)
    (a : E → g → ℂ) (q : W →ₗ[ℂ] ℂ)
    (hcoord : ∃ I : Hom ℂ A U W, Function.Bijective I ∧
      ∀ t, letI := (J t).coaction
        ∃ f : Hom ℂ A U (J t).V, f ≠ 0 ∧ ∀ u, ev t (f u) = q (I u))
    (hmove : ∀ t e v,
      letI := (J t).coaction
      letI := (J (shift t e v)).coaction
      ∀ (f₁ : Hom ℂ A U (J t).V) (f₂ : Hom ℂ A U (J (shift t e v)).V),
        (∀ u, ev t (f₁ u) = ev (shift t e v) (f₂ u)) →
        ∀ X u, ev (shift t e v) ((J (shift t e v)).action X (f₂ u)) -
          ev t ((J t).action X (f₁ u)) = (v * a e X) • ev t (f₁ u)) :
    ∃ I : Hom ℂ A U W, Function.Bijective I ∧
      ∃ f : ∀ t, letI := (J t).coaction; Hom ℂ A U (J t).V,
        (∀ t, letI := (J t).coaction; f t ≠ 0) ∧
        ∀ t e v,
          letI := (J t).coaction
          letI := (J (shift t e v)).coaction
          ∀ X u, ev (shift t e v) ((J (shift t e v)).action X (f (shift t e v) u)) -
            ev t ((J t).action X (f t u)) = (v * a e X) • q (I u) := by
  obtain ⟨I, hI, hfamily⟩ := hcoord
  choose f hf₀ hfe using hfamily
  refine ⟨I, hI, f, hf₀, ?_⟩
  intro t e v
  intro X u
  have hsame := fun w : U ↦ (hfe t w).trans (hfe (shift t e v) w).symm
  have h := hmove t e v (f t) (f (shift t e v)) hsame X u
  exact h.trans (congrArg (fun z : ℂ ↦ (v * a e X) • z) (hfe t u))

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

set_option maxHeartbeats 200000 in
set_option diagnostics true in
/-- For the actual minimal principal series, the change of the evaluated
action on the lowest compact type is the product of the moving diagonal
functional and the prescribed sign coordinate. -/
theorem zeroExterior_exists_moving_evaluated_action_sub {n k : ℕ} (hk : k ≤ n + 1)
    (δ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)))
    (hδ : (originalNativeCompactWeightData (n + 1)).IsHighestWeight (A₀ := (compactSymplecticCoordinateAlgebra (n + 1) : Type)) (g₀ := LieAlgebra.Symplectic.sp (Fin (n + 1)) ℝ) (P := originalSymplecticCartanPair (n + 1)) δ
      (originalNativeCompactWeight (n + 1) (fun i ↦ ((if i.val < k then 1 else 0 : ℤ) : ℂ))))
    (S : Set.powersetCard (Fin (n + 1)) k) :
    let N : OrdinaryInduction.ZeroFinePrincipalData (n + 1) (zeroSignCartanPair (n + 1)) :=
      originalZeroFinePrincipalData (n + 1)
    let Z : PairModule.{0} (zeroSignCartanPair (n + 1)) := centralSubsetSignModule S.val
    let J : Module.Dual ℂ (Fin (n + 1) → ℂ) →
        PairModule.{0} (originalSymplecticCartanPair (n + 1)).algebraicPair :=
      fun ν ↦ N.principal (r := n + 1) (T := zeroSignCartanPair (n + 1)) Z ν
    let ev : ∀ ν : Module.Dual ℂ (Fin (n + 1) → ℂ), (J ν).V →ₗ[ℂ] Z.V :=
      fun ν ↦ zeroPrincipalEvaluation (r := n + 1) (T := zeroSignCartanPair (n + 1)) N Z ν
    let _ := δ.action
    let _ := centralNativeCompactExterior (n + 1) k
    ∃ I : Hom ℂ (ℂ ⊗[ℝ] (compactSymplecticCoordinateAlgebra (n + 1) : Type))
          (Fin δ.dim → ℂ) (⋀[ℂ]^k (Fin (n + 1) → ℂ)),
      Function.Bijective I ∧
      ∃ f : ∀ ν : Module.Dual ℂ (Fin (n + 1) → ℂ),
          let _ := zeroPrincipalCompactCoaction (r := n + 1) (T := zeroSignCartanPair (n + 1)) N Z ν
          Hom ℂ (ℂ ⊗[ℝ] (compactSymplecticCoordinateAlgebra (n + 1) : Type))
            (Fin δ.dim → ℂ) (J ν).V,
        (∀ ν, let _ := zeroPrincipalCompactCoaction (r := n + 1) (T := zeroSignCartanPair (n + 1)) N Z ν; f ν ≠ 0) ∧ ∀ ν (E : Finset (Fin (n + 1))) (v : ℂ)
          (X : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin (n + 1)) ℝ) (u : Fin δ.dim → ℂ),
          let ν' := ν + v • zeroMovingLineDirection E
          ev ν' ((J ν').action X ((let _ := zeroPrincipalCompactCoaction (r := n + 1) (T := zeroSignCartanPair (n + 1)) N Z ν'; (f ν').toLinearMap) u)) -
            ev ν ((J ν).action X ((let _ := zeroPrincipalCompactCoaction (r := n + 1) (T := zeroSignCartanPair (n + 1)) N Z ν; (f ν).toLinearMap) u)) =
          (v * zeroMovingLineEvaluation E X) •
            ((Pi.basisFun ℂ (Fin (n + 1))).exteriorPower k).coord S (I u) := by
  intro N Z J ev
  letI := δ.action
  letI := centralNativeCompactExterior (n + 1) k
  dsimp only [zeroPrincipalCompactCoaction]
  refine exists_moving_family_of_fixed_coordinates J ev
    (fun ν E v ↦ ν + v • zeroMovingLineDirection E)
    (fun E X ↦ zeroMovingLineEvaluation E X)
    (((Pi.basisFun ℂ (Fin (n + 1))).exteriorPower k).coord S)
    (zeroExterior_exists_principal_evaluation_coordinate (n := n) (k := k) hk δ hδ S) ?_
  exact fun ν E v ↦ zeroPrincipal_moving_evaluated_action_sub
    (n := n + 1) (U := Fin δ.dim → ℂ) Z δ.action ν E v

end ClassicalFPP.SectionFour
