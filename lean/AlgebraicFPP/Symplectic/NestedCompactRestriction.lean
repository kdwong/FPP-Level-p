import ClassicalFPP.RationalStabilizerIdeal
import ClassicalFPP.ParabolicLeviReductive
import ClassicalFPP.RationalConnectedIntertwiners
import ClassicalFPP.PairCoordinateAdjointTransport
import ClassicalFPP.ProductAdjointAction
import ClassicalFPP.RationalAdjointPairRestriction
import ClassicalFPP.RationalComoduleCorestrictionSubmodule
import ClassicalFPP.TensorColinearFactor
import ClassicalFPP.RelativeProjectionData
import ClassicalFPP.PairCoordinateTransport
import ClassicalFPP.SectionFourNestedRelativeDegree

/-! For two compatible compact stabilizers, inclusion of the Levi Lie
algebras induces an actual morphism of the coordinate Hopf algebras. -/

noncomputable section

set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open LieAlgebra LieModule Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B S g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing S] [HopfAlgebra ℂ S]
  {P : CartanPair A₀ g₀} (R : ProperThetaStableParabolic P S)
  (Q : ProperThetaStableParabolic P B)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀

/-- The differential of restriction is injective since the coordinate
map onto the compact Levi is surjective. -/
theorem restriction_inclusion_injective : Function.Injective R.compactInclusion := by
  intro X Y h
  apply tangentFunctional_injective
  ext b
  obtain ⟨a,rfl⟩ := R.restriction_surjective b
  exact (LinearMap.congr_fun (R.compact_differential X) a).symm.trans
    ((congrArg (fun Z ↦ tangentFunctional (ℂ ⊗[ℝ] A₀) Z a) h).trans
      (LinearMap.congr_fun (R.compact_differential Y) a))

private theorem smallerCompact_fixes_grading
    (h : R.l ≤ Q.l) (hp : AlgebraicPointsSeparate S)
    (hc : ∀ e : S, e * e = e → e = 0 ∨ e = 1) :
    (R).ambientPair.adjoint.coact (Q.grading : 𝔤) = (Q.grading : 𝔤) ⊗ₜ[ℂ] (1 : S) := by
  have ht := R.restriction_inclusion_injective
  have hi : Function.Injective (R).ambientPair.inclusion := by
    rw [(R).ambient_inclusion]
    exact P.injective_inclusion.comp ht
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ S) :=
    Module.Finite.of_injective (R).ambientPair.inclusion.toLinearMap hi
  letI := (R).ambientPair.adjoint
  letI := TauCeti.Comodule.trivial («R» := ℂ) (C := S) (M := ℂ)
  let G : 𝔤 := Q.grading
  let f := LinearMap.toSpanSingleton ℂ 𝔤 G
  have hf := colinear_of_lieIntertwining_of_connected hp hc f (by
    intro T c
    have hT : (R).ambientPair.inclusion T ∈ (R).l := by
      rw [← (R).levi_inclusion]
      exact ((R).leviPair.inclusion T).property
    have hbr := Q.mem_levi_iff_grading_lie_eq_zero.mp
      (h hT)
    change f (LinearMap.tensorComponent (tangentFunctional S T) (c ⊗ₜ[ℂ] (1 : S))) =
      LinearMap.tensorComponent (tangentFunctional S T) ((R).ambientPair.adjoint.coact (c • G))
    have h1 : tangentFunctional S T 1 = 0 := by
      change Coalgebra.counit («R» := ℂ) (T.val 1) = 0
      simp
    have hzero : ⁅(R).ambientPair.inclusion T, G⁆ = 0 := by
      change ⁅(R).ambientPair.inclusion T, (Q.grading : 𝔤)⁆ = 0
      rw [← lie_skew, hbr, neg_zero]
    rw [LinearMap.tensorComponent_tmul, h1, zero_smul, map_zero,
      (R).ambient_adjoint_differential]
    let op : Module.End ℂ 𝔤 := ad ℂ 𝔤 ((R).ambientPair.inclusion T)
    have hop : op G = 0 := hzero
    exact ((op.map_smul c G).trans (by rw [hop, smul_zero])).symm)
  have hG := LinearMap.congr_fun hf (1 : ℂ)
  simpa only [f, G, LinearMap.comp_apply, TauCeti.Comodule.trivial_coact_apply,
    LinearMap.rTensor_tmul, LinearMap.toSpanSingleton_apply_one] using hG.symm

/-- Restriction from the outer compact Levi to the inner compact Levi
factors the two restrictions from the ambient compact group. -/
theorem exists_nested_restriction
    (h : R.l ≤ Q.l) (hp : AlgebraicPointsSeparate S)
    (hc : ∀ e : S, e * e = e → e = 0 ∨ e = 1) :
    ∃ r : B →ₐc[ℂ] S, r.comp Q.restriction = (R).restriction ∧ Function.Surjective r := by
  have hfix := R.smallerCompact_fixes_grading Q h hp hc
  have hker : RingHom.ker Q.restriction.toAlgHom.toRingHom ≤
      RingHom.ker (R).restriction.toAlgHom.toRingHom := by
    rw [Q.restriction_kernel]
    apply (rationalStabilizerIdeal_le_ker_iff P.adjoint.coact
      (Q.grading : 𝔤) (R).restriction.toAlgHom).mpr
    letI := P.adjoint
    rw [(R).ambient_adjoint, corestrict_coact_apply] at hfix
    exact hfix
  let f := Q.restriction.toAlgHom.liftOfSurjective Q.restriction_surjective
    (R).restriction.toAlgHom hker
  have hf : f.comp Q.restriction.toAlgHom = (R).restriction.toAlgHom :=
    AlgHom.liftOfSurjective_comp _ Q.restriction_surjective _ hker
  have hf' (x : A) : f (Q.restriction x) = (R).restriction x := DFunLike.congr_fun hf x
  let r : B →ₐc[ℂ] S := BialgHom.ofAlgHom f (by
    apply AlgHom.ext
    intro b
    obtain ⟨x, rfl⟩ := Q.restriction_surjective b
    change Coalgebra.counit («R» := ℂ) (f (Q.restriction x)) =
      Coalgebra.counit («R» := ℂ) (Q.restriction x)
    rw [hf', CoalgHomClass.counit_comp_apply, CoalgHomClass.counit_comp_apply]) (by
    apply AlgHom.ext
    intro b
    obtain ⟨x, rfl⟩ := Q.restriction_surjective b
    change TensorProduct.map f.toLinearMap f.toLinearMap
      (Coalgebra.comul («R» := ℂ) (Q.restriction x)) =
      Coalgebra.comul («R» := ℂ) (f (Q.restriction x))
    rw [hf', ← CoalgHomClass.map_comp_comul_apply Q.restriction,
      ← CoalgHomClass.map_comp_comul_apply (R).restriction]
    generalize Coalgebra.comul («R» := ℂ) x = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      simp only [TensorProduct.map_tmul]
      change f (Q.restriction x) ⊗ₜ[ℂ] f (Q.restriction y) =
        (R).restriction x ⊗ₜ[ℂ] (R).restriction y
      rw [hf', hf'])
  refine ⟨r, BialgHom.ext hf', ?_⟩
  intro s
  obtain ⟨x, rfl⟩ := (R).restriction_surjective s
  exact ⟨Q.restriction x, hf' x⟩



end ClassicalFPP.ProperThetaStableParabolic
