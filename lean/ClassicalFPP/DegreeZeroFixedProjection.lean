import ClassicalFPP.DegreeZeroSelectedComparison
import ClassicalFPP.InvariantEnvelopingProjection
import ClassicalFPP.EnvelopingCharacterTranslation
import ClassicalFPP.ParabolicCentralProjection

noncomputable section

open CategoryTheory ClassicalFPP.GKModule ClassicalFPP.RationalComodule
open Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "K" => fixedEnvelopingSubalgebra P.adjoint P.preservesBracket
local notation "M" => fixedEnvelopingSubalgebra Q.leviPair.adjoint Q.levi_preservesBracket

theorem compactInclusion_surjective_of_restriction_bijective
    (h : Function.Bijective Q.restriction) : Function.Surjective Q.compactInclusion := by
  let e := BialgEquiv.ofBijective Q.restriction h
  intro t
  let v := coordinateTangentMap e.symm.toBialgHom t
  refine ⟨v, tangentFunctional_injective ?_⟩
  refine (Q.compactPairRestriction.tangent_eq v).symm.trans (LinearMap.ext fun c ↦ ?_)
  exact (LinearMap.congr_fun (coordinateTangentMap_functional e.symm.toBialgHom t)
    (Q.restriction c)).trans (congrArg (tangentFunctional A t) (e.symm_apply_apply c))

/-- Surjectivity of the compact inclusion passes to the compact Lie
algebra of the Levi group by composition. -/
theorem compactLieAtLeviGroup_full_of_restriction_bijective
    (hC : AlgebraicPointsSeparate A) (h : Function.Bijective Q.restriction) :
    Function.Surjective (Q.compactLieAtLeviGroup hC).inclusion :=
  (P.compactLiePair_full hC).comp (Q.compactInclusion_surjective_of_restriction_bijective h)

/-- In compact degree zero the relative Harish–Chandra homomorphism is
surjective on compact-invariant enveloping algebras. -/
theorem cohomologicalFixedEnvelopingProjection_surjective_of_degree_zero
    (hC : AlgebraicPointsSeparate A) (hB : AlgebraicPointsSeparate B)
    (hconn : ∀ e : A, e * e = e → e = 0 ∨ e = 1)
    (hconnB : ∀ e : B, e * e = e → e = 0 ∨ e = 1)
    (hdeg : Q.degree = 0) :
    letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) :=
      Q.compactLeviTangent_finiteDimensional
    Function.Surjective (Q.cohomologicalFixedEnvelopingProjection hC hB hconnB) := by
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) := Q.compactLeviTangent_finiteDimensional
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A) :=
    Module.Finite.of_injective P.inclusion.toLinearMap P.injective_inclusion
  let χ : Q.l →ₗ⁅ℂ⁆ ℂ :=
    { toLinearMap := Q.determinantTrace
      map_lie' := by
        intro x y
        have htrace : Q.determinantTrace ⁅x, y⁆ = 0 := by
          change LinearMap.trace ℂ Q.u
            ((Q.radicalAction.comp (LieSubalgebra.inclusion Q.levi_le_parabolic)) ⁅x, y⁆) = 0
          rw [LieHom.map_lie, LinearMap.trace_lie]
        rw [Ring.lie_def, mul_comm, sub_self]
        exact htrace }
  have hT : Q.envelopingDeterminantTranslation = characterTranslation χ 1 := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    change Q.envelopingDeterminantTranslation (ι x) = characterTranslation χ 1 (ι x)
    rw [Q.envelopingDeterminantTranslation_ι, characterTranslation_ι, one_mul] <;> rfl
  let E := characterTranslationEquiv χ 1
  let d := EnvelopingCoaction.comodule Q.leviPair.adjoint Q.levi_preservesBracket
  let D := EnvelopingCoaction.comodule P.adjoint P.preservesBracket
  have ht₁ {C : Type u} [CommRing C] [HopfAlgebra ℂ C]
      (t : AlgebraicGroupLieAlgebra ℂ C) : tangentFunctional C t 1 = 0 := by
    change Coalgebra.counit (R := ℂ) (t.val 1) = 0
    rw [t.val.map_one_eq_zero, map_zero]
  intro b
  let c := E.symm b.val
  have hc : Q.envelopingDeterminantTranslation c = b.val := by
    rw [hT]
    exact E.apply_symm_apply b.val
  have hcomm (t : AlgebraicGroupLieAlgebra ℂ B) :
      ι (Q.leviPair.inclusion t) * c - c * ι (Q.leviPair.inclusion t) = 0 := by
    let x := Q.leviPair.inclusion t
    have h := EnvelopingCoaction.differential_adjoint Q.leviPair.adjoint Q.levi_preservesBracket
      t x (Q.levi_adjoint_differential t) b.val
    change LinearMap.tensorComponent (tangentFunctional B t) (d.coact b.val) =
      ι x * b.val - b.val * ι x at h
    have hfix : d.coact b.val = b.val ⊗ₜ[ℂ] (1 : B) := b.property
    rw [hfix, LinearMap.tensorComponent_tmul, ht₁ t, zero_smul] at h
    apply E.injective
    change characterTranslation χ 1 (ι x * c - c * ι x) = characterTranslation χ 1 0
    rw [← hT, Q.envelopingDeterminantTranslation_commutator, hc, map_zero]
    exact h.symm
  have hs := Q.compactInclusion_surjective_of_restriction_bijective
    ⟨Q.restriction_injective_of_degree_zero hC hconn hdeg, Q.restriction_surjective⟩
  have haz : D.coact (inc Q.l.incl c) = inc Q.l.incl c ⊗ₜ[ℂ] (1 : A) := by
    apply coaction_eq_tmul_one_of_tangent_zero hC hconn
    intro t
    obtain ⟨q, rfl⟩ := hs t
    have hdiff := EnvelopingCoaction.differential_adjoint P.adjoint P.preservesBracket
      (Q.compactInclusion q) (P.inclusion (Q.compactInclusion q))
      (P.adjoint_differential _) (inc Q.l.incl c)
    refine hdiff.trans ?_
    have hx : Q.l.incl (Q.leviPair.inclusion q) = P.inclusion (Q.compactInclusion q) :=
      (DFunLike.congr_fun Q.levi_inclusion q).trans (DFunLike.congr_fun Q.ambient_inclusion q)
    simpa only [map_sub, map_mul, map_zero, TauCeti.UniversalEnvelopingAlgebra.map_ι, hx] using
      congrArg (inc Q.l.incl) (hcomm q)
  refine ⟨⟨inc Q.l.incl c, haz⟩, Subtype.ext ?_⟩
  change Q.envelopingDeterminantTranslation (Q.envelopingProjection (inc Q.l.incl c)) = b.val
  rw [ParabolicPBW.envelopingProjection_levi_inclusion Q, hc]

end ClassicalFPP.ProperThetaStableParabolic
