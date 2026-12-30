import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryLeviDeterminant
import AlgebraicFPP.UnitaryInducedRealization
import ClassicalFPP.RationalCoinducedFiniteSupport

/-! Compatibility of evaluation with the lowering algebra in normalized induction. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1401000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations UnitarySection
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q
open UnitaryDeterminant
variable (k : Fin d.length)
local notation "r" => min (d.block k).topSize (d.block k).bottomSize
local notation "a₀" => paired d Q.order k
local notation "Uₗ" => UniversalEnvelopingAlgebra ℂ Q.levi
local notation "Uₐ" => UniversalEnvelopingAlgebra ℂ g
local notation "ιₗ" => UniversalEnvelopingAlgebra.ι ℂ (L := Q.levi)
local notation "ιₐ" => UniversalEnvelopingAlgebra.ι ℂ (L := g)
variable [FiniteDimensional ℂ g]
open RationalCoinduction
local notation:max "c₀" W:arg => inducingEvaluation (P := Q.ambientPair) (Q := Q.parabolicPair) Q.parabolic W Q.ambientPairPresentation.preservesBracket
local notation:max "Y₀" W:arg => Q.stage.coinduction.obj W

/-- The determinant twist is trivial on each lowering unit, since
the unit is a commutator with a diagonal matrix unit. -/
theorem lowering_radical_trace {s : ℂ} (hs : s*s = 1) (i j : Fin r) :
    LinearMap.trace ℂ Q.radical
      (Q.radicalAction (LieSubalgebra.inclusion Q.levi_le (Q.definiteUnit k (-s) s i j))) = 0 := by
  let x := Q.definiteUnit k (-s) (-s) i i
  let y := Q.definiteUnit k (-s) s i j
  have h : ⁅x,y⁆ = y := by
    apply Subtype.ext
    apply (show Function.Injective (fun z : g ↦ Q.splitCoordinates z) from
      Q.splitCoordinates.injective)
    dsimp only
    rw [LieSubalgebra.coe_bracket,LieEquiv.map_lie]
    unfold x y
    rw [Q.split_definiteUnit,Q.split_definiteUnit,(a₀).left_bracket hs,if_pos rfl]
  let ρ := Q.radicalAction.comp (LieSubalgebra.inclusion Q.levi_le)
  change LinearMap.trace ℂ Q.radical (ρ y) = 0
  rw [← h,LieHom.map_lie,LinearMap.trace_lie]

/-- Evaluation at the identity intertwines the entire algebra of
lowering operators with its action before normalized inflation. -/
theorem lowering_counit {s : ℂ} (hs : s*s = 1)
    (Z : Representations.{0} Q.leviPair) (W : Representations.{0} Q.parabolicPair)
    (e : Z.V ≃ₗ[ℂ] W.V)
    (he : ∀ X v, W.action X (e v) =
      e (Z.action (Q.projection X) v + LinearMap.trace ℂ Q.radical (Q.radicalAction X) • v))
    {a : Uₗ} (ha : a ∈ Algebra.adjoin ℂ (Set.range (Function.uncurry (Q.loweringEntries k s)))) :
    ∀ w : (Y₀ W).V,
      e.symm ((c₀ W) (UniversalEnvelopingAlgebra.lift ℂ (Y₀ W).action (Q.leviToAmbient a) w)) =
      UniversalEnvelopingAlgebra.lift ℂ Z.action a (e.symm ((c₀ W) w)) := by
  let E := e.symm.toLinearMap.comp (c₀ W)
  let σ := (UniversalEnvelopingAlgebra.lift ℂ (Y₀ W).action).comp Q.leviToAmbient
  let τ := UniversalEnvelopingAlgebra.lift ℂ Z.action
  change ∀ w, E (σ a w) = τ a (E w)
  induction ha using Algebra.adjoin_induction with
  | mem b hb =>
    obtain ⟨⟨i,j⟩,rfl⟩ := hb
    intro w
    let x := Q.definiteUnit k (-s) s i j
    let X := LieSubalgebra.inclusion Q.levi_le x
    change E (σ (ιₗ x) w) = τ (ιₗ x) (E w)
    unfold σ τ
    rw [AlgHom.comp_apply,Q.leviToAmbient_ι,UniversalEnvelopingAlgebra.lift_ι_apply,
      UniversalEnvelopingAlgebra.lift_ι_apply]
    have h₀ := (inducingEvaluation_intertwines (P := Q.ambientPair) (Q := Q.parabolicPair) Q.parabolic W
      Q.ambientPairPresentation.preservesBracket).1 X w
    change (c₀ W) ((Y₀ W).action x.val w) = W.action X ((c₀ W) w) at h₀
    have h₁ := he X (E w)
    have hv : e (E w) = (c₀ W) w := e.apply_symm_apply _
    have ht : LinearMap.trace ℂ Q.radical (Q.radicalAction X) = 0 :=
      Q.lowering_radical_trace k hs i j
    have hp : Q.projection X = x := Q.projection_levi x
    rw [hv,ht,hp,zero_smul,add_zero] at h₁
    change e.symm ((c₀ W) _) = _
    rw [h₀,h₁,e.symm_apply_apply]
  | algebraMap c =>
    intro w
    rw [σ.commutes,τ.commutes]
    exact E.map_smul c w
  | add a b _ _ ha hb =>
    intro w
    rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,map_add,ha,hb]
  | mul a b _ _ ha hb =>
    intro w
    rw [map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply,ha,hb]

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
