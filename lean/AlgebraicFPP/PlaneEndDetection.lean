import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneEndInfinitesimal
import AlgebraicFPP.PlaneEndKernel
import AlgebraicFPP.PlaneRootDetection
import AlgebraicFPP.PlaneRootEvaluation
import AlgebraicFPP.PlaneEvaluationRotation

/-! The rank-one operator at the short end on a compact trial type. -/
noncomputable section
open CategoryTheory Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open Representations RationalComodule OrdinaryInduction SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700
variable {A B g m : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
    {A₀ : GKCoordinates A g} [hP : A₀.Presentation] {L₀ : GKCoordinates B m} [hM : L₀.Presentation]

namespace PlaneEnd
open PlaneInduction CompactPlane SpinClifford
variable (F₀ : NormalizedData A₀ L₀)
    (hb : EnvelopingCoaction.PreservesBracket A₀.adjoint)
    (χ : PairCharacter F₀.parabolicData.parabolicPair) (D : Representations.{0} L₀)

local notation "J₀" => (F₀.parameterFunctor χ hb).obj D
local notation "ev₀" => F₀.parameterEvaluation hb χ D


variable {I : Type} [Fintype I] {X Y V : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup V] [Module ℂ V]
    {u : V} {r : ℕ} {l : Fin r → ℕ} {j : Fin r}
    (C : EvenRow (increment l j) u) (e : PairedAxes r I)
    (f : V →ₗ[ℂ] X →ₗ[ℂ] Y)
    {F : CliffordAlgebra (form I) →ₐ[ℂ] End ℂ X}
    {U : Finset I} {M N : I → g} {θ x : ℂ} {b : ℕ}
    (T : Fin r → AlgebraicGroupLieAlgebra ℂ B)
    (H : F₀.parabolicData.parabolic)
    {J₁ : Representations.{0} A₀} (R₁ : (F₀.parameterFunctor χ hb).obj D ⟶ J₁)
    (A₁ : AlgebraicGroupLieAlgebra ℂ A) (B₁ : I → I → AlgebraicGroupLieAlgebra ℂ A)
    (c : TauCeti.Comodule ℂ A Y)

local notation "A₂" => A₀.inclusion A₁
local notation "B₂" => fun i j ↦ A₀.inclusion (B₁ i j)
local notation "δ" => fun t ↦ rowAction c (tangentFunctional A t)

theorem detects (i : Fin r)
    (hθ : θ * θ = -1) (hl : ∀ i, 2 ≤ l i) (hu : l i ≤ 2*b+1)
    (hx : x ≠ (l i:ℂ)/2)
    (hf : Function.Surjective (TensorProduct.lift f))
    (h : RotationLaw C e f F θ
      (fun n ↦ (δ) (F₀.parabolicData.compact.tangent (T n))))
    (hc : ∀ w, ∀ v ∈ C.space w, Row F U ((δ) A₁) (fun a t ↦ (δ) (B₁ a t))
      θ ((w i:ℂ)/2) (f v))
    (hS : Strings l (fun n ↦ D.action (L₀.inclusion (T n))))
    (hF : F₀.MeetsCompact)
    (P : Placement U H.val (A₂) (B₂) (e (i,false)) (e (i,true)) M N)
    (hU : U.card = 2*b+1)
    (hr : LinearMap.range F₀.parabolicData.radicalEmbedding = positiveAdjointSpace H.val)
    (hD : D.action (F₀.parabolicData.projection H) = 0)
    (hχ : χ.differential H = 2*x) (hχ' : (χ.value:B) = 1)
    (hd : F₀.halfDensity.differential H = 2*(b:ℂ))
    (ho : ∀ a : ℤˣ, Retains (LinearMap.ker (linearMap R₁)) F U
      ((J₀).action (A₂)) (actionK (J₀).action (B₂)) (a.val*θ) (l i) b) :
    Detects c R₁ := by
  let _ := c
  let _ := (J₀).coaction
  intro p hp
  apply zero_of_fibre c F₀ hb χ D hF p
  suffices ht : (ev₀).comp p.toLinearMap = 0 from fun y ↦ LinearMap.congr_fun ht y
  have he (Z : AlgebraicGroupLieAlgebra ℂ A) (y : Y) :
      (J₀).action (A₀.inclusion Z) (p.toLinearMap y) = p.toLinearMap ((δ) Z y) := by
    rw [(J₀).differential]
    exact differential_natural _ p y
  apply evaluation_kernel C e f i P.left P.right hU hθ hl hu hx hf h hS p.toLinearMap
    (ev₀) _ (S := LinearMap.ker (linearMap R₁)) hp
    (E := (J₀).action (A₂)) (K := actionK (J₀).action (B₂))
  · intro w v hv
    constructor
    · intro s
      rw [LinearMap.comp_apply,he,(hc w v hv).even,map_smul]
    · intro t ht a ha hta s
      rw [LinearMap.comp_apply,actionK,he,(hc w v hv).odd _ ht _ ha hta];rfl
  · intro a
    have hθ' := change_orientation a hθ
    refine ⟨ho a,_,P.vector (J₀).action hθ',P.evaluation (J₀).action (ev₀)
      hθ' ?_ (positive F₀ hb χ D H hr),?_⟩
    · intro w
      have ht := F₀.parameterEvaluation_action hb χ D H w
      rw [hd,hχ,hD,LinearMap.zero_apply,zero_add,add_comm] at ht
      exact ht
    · intro t _ w hw
      change linearMap R₁ w = 0 at hw
      exact ((morphism_intertwines R₁).1 _ w).trans (by rw [hw,map_zero])
  · intro n y
    rw [PlaneInduction.rotation F₀ hb χ D hχ' (T n),
      DFunLike.congr_fun F₀.parabolicData.compact.inclusion_eq (T n)]
    exact congrArg (ev₀) (he _ y)

#print axioms detects
end PlaneEnd
end ClassicalFPP.SectionSeven
