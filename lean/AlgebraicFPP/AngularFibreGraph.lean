import SharedGK.Modules.Basic
import AlgebraicFPP.AngularGraphSpan
import ClassicalFPP.OrdinarySplitData

/-! The actions on the compact and nilpotent directions of a real parabolic. -/

noncomputable section
open CategoryTheory Module
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option quotPrecheck false
set_option autoImplicit false
set_option maxRecDepth 3900
set_option maxHeartbeats 760000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.NormalizedData
open Angular

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : NormalizedData P L) (χ : PairCharacter N.parabolicData.parabolicPair)
    (Z : Representations.{0} L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "Fibre" => pairCharacterTwist χ (N.inflationFunctor.obj Z)
local notation "q" => N.parabolicData.parabolic
local notation "r" => N.parabolicData.compact.coordinate.toCoalgHom.toLinearMap
local notation "u" => N.parabolicData.compact.coordinate.toAlgHom
local notation "S" => (N.parameterFunctor χ hP).obj Z
local notation "ev" => N.parameterEvaluation hP χ Z



/-- The compact differential of the normalized fibre is exactly that
of the inducing representation. -/
theorem compact_mem_graph (hχ : (χ.value : B) = 1) (Y : q)
    (hy : Y ∈ N.parabolicData.parabolicPair.inclusion.range) :
    (Y.val, Z.action (N.parabolicData.projection Y)) ∈ N.operatorGraph χ Z := by
  obtain ⟨D,rfl⟩ := hy
  have ht : tangentFunctional B D 1 = 0 := by
    change Coalgebra.counit (D.val 1) = 0
    simp
  have hn : N.halfDensity.differential (N.parabolicData.parabolicPair.inclusion D) = 0 := by
    rw [N.halfDensity.tangent,N.compact_trivial,ht]
  have hx : χ.differential (N.parabolicData.parabolicPair.inclusion D) = 0 := by
    rw [χ.tangent,hχ,ht]
  have hm := N.mem_operatorGraph χ Z (N.parabolicData.parabolicPair.inclusion D)
  rw [hn,hx,add_zero,zero_smul,add_zero] at hm
  exact hm

/-- On the eigenspace of eigenvalue one of an element acting trivially on the
inducing coefficient the normalized action is zero. -/
theorem nil_mem_graph (H Y : q) (hh : Z.action (N.parabolicData.projection H) = 0)
    (hy : ⁅H,Y⁆ = Y) : (Y.val,(0 : End ℂ Z.V)) ∈ N.operatorGraph χ Z := by
  have hz : Z.action (N.parabolicData.projection Y) = 0 := by
    conv_lhs => rw [← hy,LieHom.map_lie,LieHom.map_lie,hh,zero_lie]
  have hn : N.halfDensity.differential Y = 0 := by
    conv_lhs => rw [← hy,LieHom.map_lie]
    exact sub_eq_zero.mpr (mul_comm _ _)
  have hx : χ.differential Y = 0 := by
    conv_lhs => rw [← hy,LieHom.map_lie]
    exact sub_eq_zero.mpr (mul_comm _ _)
  have hm := N.mem_operatorGraph χ Z Y
  rw [hz,hn,hx,add_zero,zero_smul,add_zero] at hm
  exact hm

variable {a : Type} [AddCommGroup a] [Module ℂ a]

/-- Twice evaluation on a split direction, in the normalization used
by the angular multiplier. -/
def doubleEval (x : a) : Dual ℂ (Dual ℂ a) where
  toFun μ := 2 * μ x
  map_add' μ ν := by rw [LinearMap.add_apply,mul_add]
  map_smul' c μ := by
    rw [LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul, smul_eq_mul,mul_left_comm]

theorem doubleEval_ne_zero (x : a) (hx : x ≠ 0) : doubleEval x ≠ 0 := by
  obtain ⟨μ,hμ⟩ := Module.Projective.exists_dual_ne_zero ℂ hx
  intro h
  have he : 2 * μ x = 0 := LinearMap.congr_fun h μ
  exact (mul_ne_zero two_ne_zero hμ) he

theorem axial_mem_graph (H : q) (hh : Z.action (N.parabolicData.projection H) = 0)
    (d : ℂ) (hd : N.halfDensity.differential H = d/2)
    (D : SplitData N a) (μ : Dual ℂ a) :
    (H.val, ((doubleEval (D.projection H) μ + 1*d)/2) • (LinearMap.id : End ℂ Z.V)) ∈
      N.operatorGraph (D.character μ) Z := by
  have hm := N.mem_operatorGraph (D.character μ) Z H
  have he : d/2 + μ (D.projection H) = (doubleEval (D.projection H) μ + 1*d)/2 := by
    change d/2 + μ _ = (2*μ (D.projection H)+1*d)/2
    ring
  rw [hh, zero_add,hd,D.differential,he] at hm
  exact hm

end ClassicalFPP.OrdinaryInduction.NormalizedData
