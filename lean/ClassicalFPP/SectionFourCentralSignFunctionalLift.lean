import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourCentralSignInducedDetection
import ClassicalFPP.SectionFourCentralSignActionTensor

/-! The inducing functional as the difference of evaluated actions on a tensor. -/

noncomputable section

open Module LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 140000
set_option diagnostics true
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry

open SectionFour

attribute [local instance] LieRing.ofAssociativeRing

universe u

variable {A₀ B O T g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing O] [HopfAlgebra ℂ O]
  [CommRing T] [HopfAlgebra ℂ T] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  {C : BottomLayerCartan D Q} {alpha : Module.Dual ℂ D.h}
  {G : CartanGeometry Q D C alpha} (J : InductionGeometry G O T)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "N" => J.data.outer
local notation "p" => J.data.outer.parabolicData.parabolic
local notation "νSpace" => Module.Dual ℂ G.splitSpace

set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

private theorem matched_tensorAction
    {I H W U M : Type u} [AddCommGroup H] [Module ℂ H]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup M] [Module ℂ M]
    {V : I → Type u} [∀ ν, AddCommGroup (V ν)] [∀ ν, Module ℂ (V ν)]
    (ok : (∀ ν : I, U →ₗ[ℂ] V ν) → Prop)
    (e : ∀ ν, V ν →ₗ[ℂ] W) (a : ∀ ν, H →ₗ[ℂ] Module.End ℂ (V ν))
    (i : M →ₗ[ℂ] H) (ℓ : Module.Dual ℂ W) (ψ : Module.Dual ℂ H)
    (F : U →ₗ[ℂ] W) (shift : I → ℂ → I)
    (hm : ∃ f, ok f ∧ ∀ ν v Y x,
      e (shift ν v) (a (shift ν v) Y (f (shift ν v) x)) - e ν (a ν Y (f ν x)) =
        (v * ψ Y) • F x) :
    ∃ f, ok f ∧ ∀ ν v,
      ordinaryEvaluatedLieAction i (e (shift ν v)) (a (shift ν v)) ℓ (f (shift ν v)) -
        ordinaryEvaluatedLieAction i (e ν) (a ν) ℓ (f ν) =
        v • TensorProduct.dualDistrib ℂ M U (ψ.comp i ⊗ₜ[ℂ] ℓ.comp F) := by
  obtain ⟨f, hf, ha⟩ := hm
  exact ⟨f, hf, fun ν v ↦ ordinaryEvaluatedLieAction_sub_of_apply i (e ν) (e (shift ν v))
    (a ν) (a (shift ν v)) (f ν) (f (shift ν v)) ℓ (ψ.comp i) F v
    (fun Y x ↦ ha ν v (i Y) x)⟩

/-- With one fixed compact inducing map, the difference of evaluated actions
on a tensor is scalar multiplication of the product of the split differential
and the inducing coefficient. The family of lifts is chosen before the
parameter and increment are quantified. -/
theorem outer_exists_matched_tensorAction
    (hA : AlgebraicPointsSeparate A) (hspan : (p).toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (Z : Representations.{u} J.leviPair)
    {U M : Type u} [AddCommGroup U] [Module ℂ U] [AddCommGroup M] [Module ℂ M]
    (c : TauCeti.Comodule ℂ A U) (F : U →ₗ[ℂ] Z.V)
    (hF : F.rTensor O ∘ₗ (corestrictRationalComodule (N).parabolicData.compact.coordinate.toCoalgHom c).coact =
      Z.coact ∘ₗ F)
    (z : νSpace) (hz : ∀ Y : P.k, z (J.splitProjection Y.val) = 0)
    (i : M →ₗ[ℂ] (ℂ ⊗[ℝ] g₀)) (ℓ : Module.Dual ℂ Z.V) :
    let X (ν : νSpace) := J.data.ordinaryFrom Z ν
    let e (ν : νSpace) := (N).parameterEvaluation P.preservesBracket (J.data.outerSplit.character ν) Z
    ∃ f : ∀ ν : νSpace, U →ₗ[ℂ] (X ν).V,
      (∀ ν, (f ν).rTensor A ∘ₗ c.coact = (X ν).coact ∘ₗ f ν ∧ (e ν).comp (f ν) = F) ∧
      ∀ (ν : νSpace) (v : ℂ),
        let ν' := ν + v • z
        ordinaryEvaluatedLieAction i (e ν') (X ν').action.toLinearMap ℓ (f ν') -
            ordinaryEvaluatedLieAction i (e ν) (X ν).action.toLinearMap ℓ (f ν) =
          v • TensorProduct.dualDistrib ℂ M U
            (((z.comp J.splitProjection).comp i) ⊗ₜ[ℂ] (ℓ.comp F)) := by
  intro X e
  let V (ν : νSpace) : Type u := (X ν).V
  let ok (f : ∀ ν : νSpace, U →ₗ[ℂ] V ν) : Prop :=
    ∀ ν, (f ν).rTensor A ∘ₗ c.coact = (X ν).coact ∘ₗ f ν ∧ (e ν).comp (f ν) = F
  let a (ν : νSpace) : (ℂ ⊗[ℝ] g₀) →ₗ[ℂ] Module.End ℂ (V ν) := (X ν).action.toLinearMap
  exact matched_tensorAction (V := V) ok e a i ℓ (z.comp J.splitProjection) F
    (fun ν v ↦ ν + v • z) (J.outer_exists_matched_compactAction hA hspan Z c F hF z hz)

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
private def EvaluatedFamilyDetects
    {B G L I : Type u} [CommRing B] [Bialgebra ℂ B] [AddCommGroup G] [Module ℂ G] [AddCommGroup L] [Module ℂ L]
    {U M : Type u} [AddCommGroup U] [Module ℂ U] [AddCommGroup M] [Module ℂ M]
    {I₁ : I → Type u} [∀ ν, AddCommGroup (I₁ ν)] [∀ ν, Module ℂ (I₁ ν)]
    (c : TauCeti.Comodule ℂ B U) (F : U →ₗ[ℂ] L)
    (ρ : ∀ ν : I, TauCeti.Comodule ℂ B (I₁ ν))
    (D : ∀ ν : I, G →ₗ[ℂ] Module.End ℂ (I₁ ν))
    (ε : ∀ ν, I₁ ν →ₗ[ℂ] L) (u : I → ℂ → I)
    (i : M →ₗ[ℂ] G) (ℓ : Module.Dual ℂ L) (x : M ⊗[ℂ] U) : Prop :=
  ∃ f : ∀ ν : I, U →ₗ[ℂ] I₁ ν,
    (∀ ν, (f ν).rTensor B ∘ₗ c.coact = (ρ ν).coact ∘ₗ f ν ∧ (ε ν).comp (f ν) = F) ∧
    ∀ (ν : I) (v : ℂ), v ≠ 0 →
      let w : I := u ν v
      let e₁ : Module.Dual ℂ (M ⊗[ℂ] U) := ordinaryEvaluatedLieAction i (ε w) (D w) ℓ (f w)
      let e₀ : Module.Dual ℂ (M ⊗[ℂ] U) := ordinaryEvaluatedLieAction i (ε ν) (D ν) ℓ (f ν)
      (e₁ - e₀) x ≠ 0

/-- The tensor has nonzero evaluated action difference for every nonzero
increment along the split direction, using one family of compact lifts
with the prescribed inducing evaluation. -/
def DetectsByMatchedTensorAction
    (Z : Representations.{u} J.leviPair)
    {U M : Type u} [AddCommGroup U] [Module ℂ U] [AddCommGroup M] [Module ℂ M]
    (c : TauCeti.Comodule ℂ A U) (F : U →ₗ[ℂ] Z.V) (z : νSpace)
    (i : M →ₗ[ℂ] (ℂ ⊗[ℝ] g₀)) (ℓ : Module.Dual ℂ Z.V) (x : M ⊗[ℂ] U) : Prop :=
  let X (ν : νSpace) := J.data.ordinaryFrom Z ν
  let e (ν : νSpace) : (X ν).V →ₗ[ℂ] Z.V :=
    (N).parameterEvaluation P.preservesBracket (J.data.outerSplit.character ν) Z
  EvaluatedFamilyDetects (B := A) (I₁ := fun ν ↦ (X ν).V) c F (fun ν ↦ (X ν).coaction)
    (fun ν ↦ (X ν).action.toLinearMap) e (fun ν v ↦ ν + v • z) i ℓ x

private theorem exists_family_nonzero_of_eq_smul
    {F L V : Type*} [AddCommGroup V] [Module ℂ V]
    (ok : F → Prop) (b : F → L → ℂ → Module.Dual ℂ V)
    (d : Module.Dual ℂ V) (x : V) (hx : d x ≠ 0)
    (h : ∃ f, ok f ∧ ∀ l v, b f l v = v • d) :
    ∃ f, ok f ∧ ∀ l v, v ≠ 0 → b f l v x ≠ 0 := by
  obtain ⟨f,hf,he⟩ := h
  refine ⟨f,hf,fun l v hv ↦ ?_⟩
  rw [he l v]
  exact mul_ne_zero hv hx

/-- Nonvanishing of the product functional implies detection by the
difference of the actual evaluated actions. -/
theorem detectsByMatchedTensorAction_of_nonzero
    (hA : AlgebraicPointsSeparate A) (hspan : (p).toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (Z : Representations.{u} J.leviPair)
    {U M : Type u} [AddCommGroup U] [Module ℂ U] [AddCommGroup M] [Module ℂ M]
    (c : TauCeti.Comodule ℂ A U) (F : U →ₗ[ℂ] Z.V)
    (hF : F.rTensor O ∘ₗ (corestrictRationalComodule (N).parabolicData.compact.coordinate.toCoalgHom c).coact =
      Z.coact ∘ₗ F)
    (z : νSpace) (hz : ∀ Y : P.k, z (J.splitProjection Y.val) = 0)
    (i : M →ₗ[ℂ] (ℂ ⊗[ℝ] g₀)) (ℓ : Module.Dual ℂ Z.V) (x : M ⊗[ℂ] U)
    (hx : TensorProduct.dualDistrib ℂ M U ((z.comp (J.splitProjection.comp i)) ⊗ₜ[ℂ] (ℓ.comp F)) x ≠ 0) :
    J.DetectsByMatchedTensorAction Z c F z i ℓ x := by
  let X (ν : νSpace) := J.data.ordinaryFrom Z ν
  let e (ν : νSpace) := (N).parameterEvaluation P.preservesBracket (J.data.outerSplit.character ν) Z
  let ok (f : ∀ ν : νSpace, U →ₗ[ℂ] (X ν).V) : Prop :=
    ∀ ν, (f ν).rTensor A ∘ₗ c.coact = (X ν).coact ∘ₗ f ν ∧ (e ν).comp (f ν) = F
  let b (f : ∀ ν : νSpace, U →ₗ[ℂ] (X ν).V) (ν : νSpace) (v : ℂ) :
      Module.Dual ℂ (M ⊗[ℂ] U) :=
    let ν' := ν + v • z
    ordinaryEvaluatedLieAction i (e ν') (X ν').action.toLinearMap ℓ (f ν') -
      ordinaryEvaluatedLieAction i (e ν) (X ν).action.toLinearMap ℓ (f ν)
  let d := TensorProduct.dualDistrib ℂ M U ((z.comp (J.splitProjection.comp i)) ⊗ₜ[ℂ] (ℓ.comp F))
  have hd : ∃ f, ok f ∧ ∀ ν v, b f ν v = v • d :=
    J.outer_exists_matched_tensorAction hA hspan Z c F hF z hz i ℓ
  have hneg := exists_family_nonzero_of_eq_smul ok b d x (show d x ≠ 0 from hx) hd
  exact hneg

end ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry
