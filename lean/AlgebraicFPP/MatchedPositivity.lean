import AlgebraicFPP.TypeMultiplicityInequalities
import SharedGK.Comparison.CanonicalLeft
import SharedGK.HermitianForms.LeviForms
import SharedGK.Subquotients.JointIsotypic
import ClassicalFPP.MatchedBottomLayerTensor
import ClassicalFPP.HermitianRestriction

/-! Positivity of the inducing types detected by Hypothesis 2.2. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open Representation.IntertwiningMap (toLinearMapl)
open scoped TensorProduct

namespace ClassicalFPP.ABPTV

set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 4000

private theorem restriction_nondegenerate_of_eq {V : Type} [AddCommGroup V] [Module ℂ V]
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (T : Submodule ℂ V)
    (m : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (S : Submodule ℂ V)
    (he : m = b) (hi : T = S) (h : (m.domRestrict₁₂ S S).Nondegenerate) :
    (b.domRestrict₁₂ T T).Nondegenerate := by
  rw [hi, ← he]
  exact h

private theorem positive_of_nonnegative_on_submodule {V : Type} [AddCommGroup V] [Module ℂ V]
    (m : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (T : Submodule ℂ V) (hs : m.IsSymm)
    (hn : (m.domRestrict₁₂ T T).Nondegenerate) (h : ∀ v ∈ T, 0 ≤ (m v v).re) :
    ∀ v ∈ T, v ≠ 0 → 0 < (m v v).re := by
  have hp := positive_of_nonnegative (m.domRestrict₁₂ T T)
    (hs.domRestrict T) hn (fun x ↦ h x x.property)
  intro v hv hv₀
  exact hp ⟨v, hv⟩ (fun hzero ↦ hv₀ (congrArg Subtype.val hzero))

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)] (C : BottomLayerCartan D Q)

local notation "H" => ambient P C.ambient_isLinearlyReductive
local notation "J" => levi Q C.levi_isLinearlyReductive
local notation "R" => ambientPresentation P C.ambient_isLinearlyReductive
local notation "L" => leviPresentation Q C.levi_isLinearlyReductive

set_option quotPrecheck false
local notation "U[" Z "," τ "]" => isotypic ((L).action (τ).action) (Z).obj.compactAction

/-- Every inducing type with dominant shifted highest weight has
nondegenerate restriction of an invariant nondegenerate Hermitian form. -/
theorem matched_levi_isotypic_nondegenerate
    (W : HC.{0} J) (b : W.obj.V →ₗ⋆[ℂ] W.obj.V →ₗ[ℂ] ℂ)
    (hb : IsLeviForm C W.obj b) (τ : LeviCompactType B) (ξ : C.Weight)
    (ht : C.IsLeviHighestWeight τ ξ) (hd : C.compactDominant (ξ + C.noncompactShift)) :
    (b.domRestrict₁₂ (U[W,τ]) (U[W,τ])).Nondegenerate := by
  let := ambientPresentation P C.ambient_isLinearlyReductive
  let := restrictedPresentation Q C.levi_isLinearlyReductive
  let V : Representations.{0} Q.leviPair := W.obj
  obtain ⟨d, he, hn⟩ := (isLeviForm_iff C W.obj b).mp hb
  have eq : U[W,τ] = τ.isotypic V.coaction := τ.joint_isotypic (P := Q.leviPair) V
  refine restriction_nondegenerate_of_eq b (U[W,τ]) d.toForm (τ.isotypic V.coaction) he eq ?_
  exact C.inducingIsotypic_nondegenerate_of_dominantShift V
    (leviBlocks Q C.levi_isLinearlyReductive) d hn τ ξ ht hd

/-- Under Hypothesis 2.2 the negative-index inequality in (1) gives
strict positivity on each matched inducing type whose image belongs
to the first level. -/
theorem matched_levi_positive_of_firstLevel
    (W : HC.{0} J) (b : W.obj.V →ₗ⋆[ℂ] W.obj.V →ₗ[ℂ] ℂ)
    (hb : IsLeviForm C W.obj b) (τ : LeviCompactType B) (ξ : C.Weight)
    (ht : C.IsLeviHighestWeight τ ξ) (hd : C.compactDominant (ξ + C.noncompactShift))
    (Y : HC.{0} H) (σ : CompactType A₀)
    (h : Y.obj.V →ₗ⋆[ℂ] Y.obj.V →ₗ[ℂ] ℂ) (I : Submodule ℂ Y.obj.V)
    (c : TypeMultiplicityInequalities (P := P) (Q := Q.leviPair) (R) (L) Y W τ σ b h I)
    (htrans : I ⊓ isotypic ((R).action σ.action) Y.obj.compactAction ≤ firstLevel R D Y)
    (hp : ∀ v ∈ firstLevel R D Y, v ≠ 0 → 0 < (h v v).re) :
    ∀ v ∈ U[W,τ], v ≠ 0 → 0 < (b v v).re := by
  refine positive_of_nonnegative_on_submodule b (U[W,τ]) hb.1
    (matched_levi_isotypic_nondegenerate C W b hb τ ξ ht hd) ?_
  exact nonnegative_of_firstLevel_transfer (P := P) (Q := Q.leviPair)
    (R) D (L) Y W (b := b) («H» := h) (I := I) τ σ c htrans hp

end ClassicalFPP.ABPTV
