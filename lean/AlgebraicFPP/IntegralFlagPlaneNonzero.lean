import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagSignedDiscrete

/-! Injectivity at both degrees in the real-plane exchange. -/
noncomputable section
open Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1280000
set_option maxRecDepth 3000
set_option Elab.async false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane
attribute [local instance 100] LieRing.ofAssociativeRing

private local instance degreeReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance degreeTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

local notation "Iₒ" => 𝓘(ℝ, planeOriginalPlaneCompactModel)
local notation "I₂" => 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
local notation "Iₖ" => 𝓘(ℝ, planeCompactRealModel)


namespace SignedDiscrete

variable {m k : ℕ} {hk : 2 ≤ k}
variable {U : Type} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
  (τ : Representation ℂ planeCompactGroup U)
  (hτ : IsSmoothFiniteRepresentation (I := Iₖ) inferInstance τ)
  [Representation.IsIrreducible τ]


include hτ in
theorem nonzero {x t : ℂ} (A : Module.End ℂ (space m k hk))
    (hA : Normalized m k hk x t A) (hd : x - t + ((k : ℂ) + 1) / 2 ≠ 0)
    (hn : x - t - ((k : ℂ) + 1) / 2 ≠ 0)
    (hl : Module.finrank ℂ U ≤ 2*(k+1)+1)
    (F : τ.IntertwiningMap (compact m k hk)) (hf : F ≠ 0) :
    A.comp F.toLinearMap ≠ 0 := by
  obtain ⟨l,hkl,he⟩ := degree τ hτ F hf
  obtain ⟨T,j,hm,hm',hT,_,hj,_,htrans⟩ := planeDiscrete_fixedVk_transition m k hk
  have ht := hA.2 T
  rcases (show l = k ∨ l = k+1 by omega) with h|h
  · subst l
    obtain ⟨e,he⟩ := planeVk_equiv_of_finrank τ hτ _ he
    exact @nonzero_via_line planeCompactGroup U (planeVkWitness k).constituent.toSubmodule
      (space m k hk) _ _ _ _ _ _ _ τ (planeVk k) (compact m k hk)
      A T hT hm (1 : ℂ) one_ne_zero (ht.trans (one_smul ℂ _).symm) e he F hf
  subst l
  let W := planeVkWitness k
  letI : AddCommGroup W.constituent.toSubmodule :=
    { (Submodule.addCommGroup W.constituent.toSubmodule) with
      toAddCommMonoid := Submodule.addCommMonoid W.constituent.toSubmodule }
  letI : Module.Finite ℂ (Sym[ℂ]^k (Fin 3 → ℂ)) := W.finite
  letI : Module.Finite ℂ W.constituent.toSubmodule := inferInstance
  let σ := W.constituent.toRepresentation
  let hσ := planeRestrictedSmooth k W.ambient W.finite W.smooth W.constituent
  letI : LieRingModule compactLie W.constituent.toSubmodule :=
    LieRingModule.compLieHom W.constituent.toSubmodule (planeCompactDifferential σ hσ)
  letI : LieModule ℂ compactLie W.constituent.toSubmodule :=
    LieModule.compLieHom W.constituent.toSubmodule (planeCompactDifferential σ hσ)
  have P := planeCompactPrimitive_for_transition k W.ambient W.finite
    W.smooth W.constituent W.highest W.highest_ne_zero W.cartan W.raising
  obtain ⟨e,h⟩ := planeTarget_equiv τ hτ σ hσ (planeCompactDifferential_real σ hσ)
    k (by omega) W.highest P he
  exact @nonzero_via_line planeCompactGroup U (targetSubmodule (k : ℂ) W.highest)
    (space m k hk) _ _ _ _ _ _ _ τ (planeTargetRepresentation σ hσ
      (planeCompactDifferential_real σ hσ) k W.highest) (compact m k hk)
    A j hj hm' _ (div_ne_zero hn hd) (htrans x t A hA.1 ht hd) e h F hf

#print axioms nonzero
end SignedDiscrete
end ClassicalFPP.SectionFour.RealPlane
