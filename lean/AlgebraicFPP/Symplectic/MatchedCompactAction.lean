import ClassicalFPP.OrdinaryInductionEvaluation
import ClassicalFPP.OrdinarySplitData

/-! Change of the evaluated action on compact lifts with a common value. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3200

namespace ClassicalFPP.OrdinaryInduction

universe u

variable {A B g l a : Type u} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates A g} [P.Presentation]
    {L : GKCoordinates B l} [L.Presentation] [AddCommGroup a] [Module ℂ a]
    (N : NormalizedData P L) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "νSpace" => Module.Dual ℂ a

theorem matched_compact_lifts
    (S : SplitData N a) (pr : g →ₗ[ℂ] a)
    (hpr : ∀ x : N.parabolicData.parabolic, S.projection x = pr x.val)
    (hs : N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (Z : Representations.{u} L) {U : Type u} [AddCommGroup U] [Module ℂ U]
    (c : TauCeti.Comodule ℂ A U) (F : U →ₗ[ℂ] Z.V)
    (hL : ∀ ν : νSpace,
      let M := (N.parameterFunctor (S.character ν) hP).obj Z
      ∃ f : U →ₗ[ℂ] M.V, f.rTensor A ∘ₗ c.coact = M.coact ∘ₗ f ∧
        (N.parameterEvaluation hP (S.character ν) Z).comp f = F)
    (z : νSpace) (hz : ∀ D : AlgebraicGroupLieAlgebra ℂ A, z (pr (P.inclusion D)) = 0) :
    let X (ν : νSpace) := (N.parameterFunctor (S.character ν) hP).obj Z
    let e (ν : νSpace) := N.parameterEvaluation hP (S.character ν) Z
    ∃ f : ∀ ν : νSpace, U →ₗ[ℂ] (X ν).V,
      (∀ ν, (f ν).rTensor A ∘ₗ c.coact = (X ν).coact ∘ₗ f ν ∧ (e ν).comp (f ν) = F) ∧
      ∀ (ν : νSpace) (v : ℂ) (Y : g) (u : U),
        let ν' := ν + v • z
        e ν' ((X ν').action Y (f ν' u)) - e ν ((X ν).action Y (f ν u)) =
          (v * z (pr Y)) • F u := by
  classical
  intro X e
  have hLift (ν : νSpace) : ∃ f : U →ₗ[ℂ] (X ν).V,
      f.rTensor A ∘ₗ c.coact = (X ν).coact ∘ₗ f ∧ (e ν).comp f = F :=
    hL ν
  choose f hf using hLift
  refine ⟨f, hf, ?_⟩
  intro ν v Y u ν'
  let _ := c
  let _ := (X ν).coaction
  let f₀ : TauCeti.Comodule.Hom ℂ A U (X ν).V := ⟨f ν, (hf ν).1⟩
  let _ := (X ν').coaction
  let f₁ : TauCeti.Comodule.Hom ℂ A U (X ν').V := ⟨f ν', (hf ν').1⟩
  have hmatch (u : U) : e ν (f ν u) = e ν' (f ν' u) :=
    (LinearMap.congr_fun (hf ν).2 u).trans (LinearMap.congr_fun (hf ν').2 u).symm
  let ζ : Module.Dual ℂ g := v • z.comp pr
  have hp (Y : N.parabolicData.parabolic) :
      (S.character ν').differential Y -
        (S.character ν).differential Y = ζ Y.val := by
    rw [S.differential, S.differential, hpr]
    change ν (pr Y.val) + v * z (pr Y.val) -
      ν (pr Y.val) = v * z (pr Y.val)
    exact add_sub_cancel_left _ _
  have hk (D₀ : AlgebraicGroupLieAlgebra ℂ A) : ζ (P.inclusion D₀) = 0 := by
    change v * z (pr (P.inclusion D₀)) = 0
    rw [hz, mul_zero]
  have h : e ν' ((X ν').action Y (f ν' u)) - e ν ((X ν).action Y (f ν u)) =
      (v * z (pr Y)) • e ν (f ν u) :=
    N.parameterEvaluation_action_sub_of_matched_compact_maps hP Z
      (χ₁ := S.character ν) (χ₂ := S.character ν') (U := U) f₀ f₁ hmatch ζ hp hk hs Y u
  exact h.trans (congrArg (fun w : Z.V ↦ (v * z (pr Y)) • w)
    (LinearMap.congr_fun (hf ν).2 u))

end ClassicalFPP.OrdinaryInduction
