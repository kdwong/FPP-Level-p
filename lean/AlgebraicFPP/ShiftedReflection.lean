import AlgebraicFPP.GradingAutomorphism
import AlgebraicFPP.ProjectionEquivariance
import AlgebraicFPP.NormalizerCharacter
import AlgebraicFPP.TwistInvariant
import ClassicalFPP.DeterminantTwistInfinitesimalCharacter

/-! The action of an automorphism of the parabolic on every shifted
ambient central character. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra LieModule Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open scoped TensorProduct ComplexConjugate Classical
set_option autoImplicit false
set_option maxRecDepth 3100
set_option maxHeartbeats 760000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ProperThetaStableParabolic
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g V : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [AddCommGroup V] [Module ℂ V]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A g}
  [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B)
  [Q.ambientPair.Presentation]

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "U" => UniversalEnvelopingAlgebra ℂ

variable (f : (ℂ ⊗[ℝ] g) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] g)) (hf : f Q.grading.val = Q.grading.val)
    (hh : Q.C.h.map f.toLieHom = Q.C.h)
local notation "e" => f.ofSubalgebras Q.C.h Q.C.h hh
local notation "k" => Q.onLevi f hf

/-- Invariance at the Levi implies invariance on the ambient Cartan
after translation by every multiple of the nilradical half-sum. -/
theorem shifted_character_fixed (Y : Representations.{0} Q.leviPair) [Nontrivial Y.V]
    (lam : Dual ℂ Q.C.h) (hY : Q.HasLeviInfinitesimalCharacter Y lam)
    (χ : Subalgebra.center ℂ (U Q.l) →ₐ[ℂ] ℂ)
    (hχ : HasInfinitesimalCharacter Y.action χ)
    (hfix : χ.comp (envelopingCenterMapOfLieEquiv (k)) = χ) (t : ℂ) :
    let x := lam + t • Q.rhoU
    Q.C.centralCharacter (x.comp (e).toLinearEquiv.toLinearMap) = Q.C.centralCharacter x := by
  obtain ⟨ξ,hξ,ht⟩ := Q.exists_leviRhoTwist_centralCharacter Y lam hY (t + 1)
  rw [add_sub_cancel_right] at ht
  have hi := invariant_character_twist Y.action (k) Q.leviRhoUCharacter
    (Q.leviRhoUCharacter_onLevi f hf) hχ hfix (t+1) hξ
  have hu (X : Q.u) : f X.val ∈ Q.u := by
    have h : f X.val ∈ Q.u.map f.toLieHom := ⟨X.val,X.property,rfl⟩
    rwa [Q.map_radical_of_grading f hf] at h
  dsimp only
  rw [← Q.C.normalizer_character f hh,← ht]
  apply AlgHom.ext
  intro z
  simp only [AlgHom.comp_apply]
  rw [ParabolicPBW.centralProjection_equivariant Q f (k) (fun _ ↦ rfl) hu]
  exact DFunLike.congr_fun hi _

end ClassicalFPP.ProperThetaStableParabolic
