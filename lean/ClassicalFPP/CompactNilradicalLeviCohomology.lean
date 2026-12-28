import ClassicalFPP.AdjointPairAction
import ClassicalFPP.CompactLeviTangentDimension
import ClassicalFPP.CompactNilradicalHigherCentralAction
import ClassicalFPP.CompactRadicalKillingDuality
import ClassicalFPP.LieCochainPair

noncomputable section

open CategoryTheory ClassicalFPP.LieCochain ClassicalFPP.RationalComodule
open Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

local notation "K" => P.k
local notation "M" => Q.compactLieAtLeviGroup hC
local notation "H" => Q.compactLeviTangent hC
local notation "L" => Q.l.comap P.k.incl
local notation "LPair" => Q.compactLeviTangentPair hC hB
local notation "N" => Q.u.comap P.k.incl
local notation "i" => (N).incl
local notation "cN" => Q.compactPositiveRadicalCoaction hC hB

/-- The differentiated Levi group and the compact Levi subalgebra have
the same elements and brackets in the compact Lie algebra. -/
def compactLeviTangentLieEquiv : H ≃ₗ⁅ℂ⁆ L where
  toFun x := ⟨x.val, by
    change x.val ∈ Q.compactLeviSubspace
    rw [← Q.compactLeviTangent_toSubmodule hC]
    exact x.property⟩
  invFun x := ⟨x.val, by
    change x.val ∈ (H).toSubmodule
    rw [Q.compactLeviTangent_toSubmodule hC]
    exact x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

local notation "e" => Q.compactLeviTangentLieEquiv hC

/-- Restriction of a compact Lie algebra module to the compact Levi pair. -/
abbrev compactNilradicalLeviRestriction (Y : Representations.{u} M) : Representations.{u} LPair :=
  (Representations.restrictLieFunctor (H).incl (Q.compactLeviTangentPair_inclusion hC hB)
    (Q.compactLeviTangentPair_adjoint hC hB)).obj Y

theorem compactNilradicalLeviRestriction_coaction (Y : Representations.{u} M) :
    (Q.compactNilradicalLeviRestriction hC hB Y).coaction = Y.coaction :=
  Representations.inflate_coaction (H).incl (Q.compactLeviTangentPair_inclusion hC hB)
    (Q.compactLeviTangentPair_adjoint hC hB) Y

private abbrev compactAdjoint :=
  Representations.adjointModule M (Q.compactLieAtLeviGroup_preservesBracket hC)
    (Q.compactLieAtLeviGroup_adjoint_differential hC)

local notation "Adj" => Q.compactNilradicalLeviRestriction hC hB (compactAdjoint Q hC)

private theorem restrictedAdjoint_coaction : (Adj).coaction = (M).adjoint :=
  (Q.compactNilradicalLeviRestriction_coaction hC hB (compactAdjoint Q hC)).trans
    (Representations.adjointModule_coaction M (Q.compactLieAtLeviGroup_preservesBracket hC)
      (Q.compactLieAtLeviGroup_adjoint_differential hC))

set_option maxHeartbeats 900000 in
private def compactNilradicalStable :
    (Q.compactNilradicalLeviRestriction hC hB (compactAdjoint Q hC)).StableSubmodule := by
  let _ := (Adj).coaction
  refine ⟨subcomoduleOfAlgebraicPoints hB (Adj).coaction (N).toSubmodule ?_, ?_⟩
  · intro p x hx
    rw [Q.restrictedAdjoint_coaction hC hB]
    let y : N := ⟨x, hx⟩
    have hy := atPoint_natural p (i).toLinearMap
      (Q.compactPositiveRadicalCoaction_inclusion hC hB) y
    change atPoint p (M).adjoint (i y) = i (atPoint p (cN) y) at hy
    change atPoint p (M).adjoint (i y) ∈ N
    rw [hy]
    exact (atPoint p (cN) y).property
  · intro x y hy
    change LieAlgebra.ad ℂ K (x : K) y ∈ N
    exact (Q.compactLeviAdjointOnNilradical (e x) ⟨y, hy⟩).property

/-- The compact nilradical with the adjoint action of the compact Levi pair. -/
abbrev compactNilradicalLeviModule : Representations.{u} LPair :=
  (Q.compactNilradicalStable hC hB).asGK

local notation "W" => Q.compactNilradicalLeviModule hC hB

theorem compactNilradicalLeviModule_action (x : H) (y : N) :
    (W).action x y = Q.compactLeviAdjointOnNilradical (e x) y := by
  apply Subtype.ext
  rfl

theorem compactNilradicalLeviModule_coaction : (W).coaction = cN := by
  have h := (Q.compactNilradicalStable hC hB).inclusion_intertwines.2
  change (Adj).coaction.coact.comp (i).toLinearMap =
    (i).toLinearMap.rTensor B ∘ₗ (W).coaction.coact at h
  rw [Q.restrictedAdjoint_coaction hC hB] at h
  have hinj : Function.Injective ((i).toLinearMap.rTensor B) :=
    Module.Flat.rTensor_preserves_injective_linearMap (i).toLinearMap Subtype.val_injective
  apply TauCeti.Comodule.ext
  exact LinearMap.ext fun v ↦ hinj ((LinearMap.congr_fun h v).symm.trans
    (LinearMap.congr_fun (Q.compactPositiveRadicalCoaction_inclusion hC hB) v).symm)

private local instance radicalFinite : FiniteDimensional ℂ (W).V :=
  inferInstanceAs (FiniteDimensional ℂ N)

variable (Y : Representations.{u} (Q.compactLieAtLeviGroup hC))

local notation "Res" => Q.compactNilradicalLeviRestriction hC hB
local notation "ρ" => (Y.action.comp (i)).toLinearMap
local notation "b" => (LieAlgebra.ad ℂ N).toLinearMap

private theorem compact_coefficient_bracket (x y : K) (v : ↥Y.V) :
    Y.action x (Y.action y v) = Y.action ⁅x, y⁆ v + Y.action y (Y.action x v) := by
  rw [LieHom.map_lie, Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply,
    Module.End.mul_apply, sub_add_cancel]

private theorem compactNilradical_atPoint_inclusion (p : B →ₐ[ℂ] ℂ) (y : N) :
    atPoint p (M).adjoint (i y) = i (atPoint p (W).coaction y) :=
  atPoint_natural p (d := (M).adjoint) (c := (W).coaction) (i).toLinearMap (by
    rw [Q.compactNilradicalLeviModule_coaction hC hB]
    exact Q.compactPositiveRadicalCoaction_inclusion hC hB) y

private theorem compactNilradicalLeviModule_action_incl (x : H) (y : N) :
    i ((W).action x y) = ⁅(x : K), i y⁆ :=
  Q.compactLeviAdjointOnNilradical_coe (e x) y

private theorem compactNilradicalCoefficient_action (x : H) (y : N) (v : Y.V) :
    Y.action (x : K) (Y.action (i y) v) =
      Y.action (i ((W).action x y)) v + Y.action (i y) (Y.action (x : K) v) := by
  rw [Q.compactNilradicalLeviModule_action_incl hC hB]
  exact Q.compact_coefficient_bracket hC Y (x : K) (i y) v

private theorem compactNilradicalIncl_bracket (y z : N) :
    i (b y z) = ⁅i y, i z⁆ := (i).map_lie y z

private theorem compactNilradicalBracket_action (x : H) (y z : N) :
    (W).action x (b y z) = b ((W).action x y) z + b y ((W).action x z) := by
  apply Subtype.ext
  change i ((W).action x (b y z)) = i (b ((W).action x y) z + b y ((W).action x z))
  simp only [map_add, Q.compactNilradicalLeviModule_action_incl hC hB,
    Q.compactNilradicalIncl_bracket]
  exact leibniz_lie (x : K) (i y) (i z)

private theorem compactNilradicalCoefficient_atPoint (p : B →ₐ[ℂ] ℂ) (y : N) (v : Y.V) :
    atPoint p Y.coaction (Y.action (i y) v) =
      Y.action (i (atPoint p (W).coaction y)) (atPoint p Y.coaction v) := by
  rw [Y.atPoint_action, Q.compactNilradical_atPoint_inclusion hC hB]

private theorem compactNilradicalBracket_atPoint (p : B →ₐ[ℂ] ℂ) (y z : N) :
    atPoint p (W).coaction (b y z) = b (atPoint p (W).coaction y) (atPoint p (W).coaction z) := by
  apply Subtype.ext
  change i (atPoint p (W).coaction (b y z)) =
    i (b (atPoint p (W).coaction y) (atPoint p (W).coaction z))
  rw [← Q.compactNilradical_atPoint_inclusion hC hB,
    Q.compactNilradicalIncl_bracket, Q.compactNilradicalIncl_bracket]
  have he := (atPointLieEquiv p (M).adjoint (Q.compactLieAtLeviGroup_preservesBracket hC)).map_lie
    (i y) (i z)
  simpa only [atPointLieEquiv_apply, Q.compactNilradical_atPoint_inclusion hC hB] using he

set_option maxHeartbeats 1200000 in
/-- The compact nilradical Chevalley--Eilenberg complex with its rational
compact Levi action. -/
def compactNilradicalComplexAtLevi : Representations.Cochain.{u} LPair :=
  cochainPairComplex (P := LPair) hB W (Res Y) ρ b (fun (y z : N) ↦ (lie_skew z y).symm)
    (fun (y z : N) v ↦ by
      change Y.action (i y) (Y.action (i z) v) =
        Y.action (i ⁅y, z⁆) v + Y.action (i z) (Y.action (i y) v)
      rw [LieHom.map_lie]
      exact Q.compact_coefficient_bracket hC Y (i y) (i z) v)
    (fun (y z t : N) ↦ leibniz_lie y z t)
    (Q.compactNilradicalCoefficient_action hC hB Y) (Q.compactNilradicalBracket_action hC hB)
    (by rw [Q.compactNilradicalLeviRestriction_coaction hC hB Y]; exact Q.compactNilradicalCoefficient_atPoint hC hB Y)
    (Q.compactNilradicalBracket_atPoint hC hB)

local notation "J" => Q.compactNilradicalComplexAtLevi hC hB Y

/-- Evaluation identifies the compact Levi pair terms with alternating
cochains on the compact nilradical. -/
def compactNilradicalCochainEval (n : ℕ) : ((J).term n).V ≃ₗ[ℂ] Cochain N Y.V n :=
  cochainPairEval (P := LPair) hB W (Res Y) n

theorem compactNilradicalCochainEval_d (n : ℕ) (z : ((J).term n).V) :
    Q.compactNilradicalCochainEval hC hB Y (n + 1) ((J).d n z) =
      differential ρ b n (Q.compactNilradicalCochainEval hC hB Y n z) :=
  LinearEquiv.apply_symm_apply _ _

theorem compactNilradicalCochainEval_action (n : ℕ) (x : H) (z : ((J).term n).V) :
    Q.compactNilradicalCochainEval hC hB Y n (((J).term n).action x z) =
      cochainAction (Y.action (x : K)) (Q.compactLeviAdjointOnNilradical (e x)) n
        (Q.compactNilradicalCochainEval hC hB Y n z) :=
  cochainPairEval_action (P := LPair) hB W (Res Y) n x z

end ClassicalFPP.ProperThetaStableParabolic
