import ClassicalFPP.OrdinaryOuterCompactTangent
import ClassicalFPP.OrdinaryInductionEvaluation

/-! Evaluated actions at matched outer ordinary parameters. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry

attribute [local instance] LieRing.ofAssociativeRing

universe u

variable {A₀ B O T g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing O] [HopfAlgebra ℂ O]
  [CommRing T] [HopfAlgebra ℂ T] {P : CartanPair A₀ g₀}
  {Q : ProperThetaStableParabolic P B} {D : CompactWeightData P}
  {C : BottomLayerCartan D Q} {alpha : Module.Dual ℂ D.h}
  {G : CartanGeometry Q D C alpha} (J : InductionGeometry G O T)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "g" => ℂ ⊗[ℝ] g₀
local notation "N" => J.data.outer
local notation "p" => J.data.outer.parabolicData.parabolic
local notation "νSpace" => Module.Dual ℂ G.splitSpace

/-- An inducing map lifts to the same compact evaluation at every
parameter. Along a split direction annihilating the compact Lie algebra,
the difference of the two evaluated actions is the split differential
times this common evaluation. -/
theorem outer_exists_matched_compactAction
    (hA : AlgebraicPointsSeparate A) (hspan : (p).toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (Z : PairModule.{u} J.leviPair) {U : Type u} [AddCommGroup U] [Module ℂ U]
    (c : TauCeti.Comodule ℂ A U) (F : U →ₗ[ℂ] Z.V)
    (hF : F.rTensor O ∘ₗ (corestrictRationalComodule (N).parabolicData.compact.coordinate.toCoalgHom c).coact =
      Z.coact ∘ₗ F)
    (z : νSpace) (hz : ∀ Y : P.k, z (J.splitProjection Y.val) = 0) :
    let X (ν : νSpace) := J.data.ordinaryFrom Z ν
    let e (ν : νSpace) := (N).parameterEvaluation P.preservesBracket (J.data.outerSplit.character ν) Z
    ∃ f : ∀ ν : νSpace, U →ₗ[ℂ] (X ν).V,
      (∀ ν, (f ν).rTensor A ∘ₗ c.coact = (X ν).coact ∘ₗ f ν ∧ (e ν).comp (f ν) = F) ∧
      ∀ (ν : νSpace) (v : ℂ) (Y : g) (u : U),
        let ν' := ν + v • z
        e ν' ((X ν').action Y (f ν' u)) - e ν ((X ν).action Y (f ν u)) =
          (v * z (J.splitProjection Y)) • F u := by
  classical
  intro X e
  have hLift (ν : νSpace) : ∃ f : U →ₗ[ℂ] (X ν).V,
      f.rTensor A ∘ₗ c.coact = (X ν).coact ∘ₗ f ∧ (e ν).comp f = F :=
    J.outer_exists_compactLift hA hspan Z ν c F hF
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
  let ζ : Module.Dual ℂ g := v • z.comp J.splitProjection
  have hp (Y : p) :
      (J.data.outerSplit.character ν').differential Y -
        (J.data.outerSplit.character ν).differential Y = ζ Y.val := by
    rw [J.data.outerSplit.differential, J.data.outerSplit.differential, J.outer_split]
    change ν (J.splitProjection Y.val) + v * z (J.splitProjection Y.val) -
      ν (J.splitProjection Y.val) = v * z (J.splitProjection Y.val)
    exact add_sub_cancel_left _ _
  have hk (D₀ : AlgebraicGroupLieAlgebra ℂ A) : ζ (P.inclusion D₀) = 0 := by
    have h : P.inclusion D₀ ∈ P.k := by
      rw [← show P.inclusion.range = P.k from P.range_eq_fixed]
      exact P.inclusion.mem_range_self D₀
    change v * z (J.splitProjection (⟨P.inclusion D₀, h⟩ : P.k).val) = 0
    rw [hz, mul_zero]
  have hs : (p).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤ := P.range_eq_fixed ▸ hspan
  have h : e ν' ((X ν').action Y (f ν' u)) - e ν ((X ν).action Y (f ν u)) =
      (v * z (J.splitProjection Y)) • e ν (f ν u) :=
    (N).parameterEvaluation_action_sub_of_matched_compact_maps P.preservesBracket Z
      f₀ f₁ hmatch ζ hp hk hs Y u
  exact h.trans (congrArg (fun w : Z.V ↦ (v * z (J.splitProjection Y)) • w)
    (LinearMap.congr_fun (hf ν).2 u))

end ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry
