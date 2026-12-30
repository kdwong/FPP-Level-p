import SharedGK.Subquotients.Multiplicities
import AlgebraicFPP.NormalizedComparisonNatural
import AlgebraicFPP.RestrictedSequence
import AlgebraicFPP.RightInductionExact
import ClassicalFPP.BernsteinZuckermanCompactMultiplicity

/-! Middle-degree exactness from compact comparison alone. -/

noncomputable section

open CategoryTheory WithConv Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.PairHecke ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

open CategoryTheory.Limits

variable {A₀ B g₀ ι κ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (D : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun j ↦ (S j).toSubmodule))
  (hSfin : ∀ j, FiniteDimensional ℂ (S j).toSubmodule)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
  (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))


set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false

local notation "LΓ" => Q.leftCohomologicalInductionFunctor D hD hDfin S hS hSfin
local notation "RΓ" => Q.rightCohomologicalInductionFunctor
local notation "ResK" => restrictLieFunctor P.k.incl
  (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)
local notation "G" => zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
  Q.restriction.toCoalgHom.toLinearMap Q.degree
local notation "W" => P.k ⧸ LieSubalgebra.toSubmodule (Q.compactLeviTangent hC)

instance leftCohomologicalInductionFunctor_preservesZeroMorphisms (n : ℕ) :
    (LΓ n).PreservesZeroMorphisms := by
  let _ := PairHecke.enoughProjectives S hS hSfin Q.ambient_preservesBracket
  let B₀ := bernsteinFunctor D hD hDfin S hS hSfin Q.compactPairRestriction
    P.preservesBracket Q.ambient_preservesBracket
  have : (B₀.leftDerived n).PreservesZeroMorphisms := leftDerived_preservesZeroMorphisms B₀ n
  change (Q.normalizedInductionFunctor ⋙ B₀.leftDerived n).PreservesZeroMorphisms
  infer_instance

/-- The middle comparison, restricted to compact modules, is natural in
all inducing morphisms and invertible on every weakly good object. -/
theorem exists_compact_normalized_comparison
    (ε : Module.Dual ℂ (⋀[ℂ]^(Module.finrank ℂ (W)) (W)) ≃ₗ[ℂ] ℂ)
    (hB : AlgebraicPointsSeparate B)
    (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
    (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B)) :
    ∃ α : (LΓ Q.degree) ⋙ (ResK) ⟶ (RΓ Q.degree) ⋙ (ResK),
      ∀ (Z : Representations.{u} Q.leviPair) (lam : Module.Dual ℂ Q.C.h),
        InWeaklyGoodRange (Q.shiftedPairing lam) → Q.HasLeviInfinitesimalCharacter Z lam →
        IsIso (α.app Z) := by
  let e := Q.bernsteinZuckermanMiddle_compactNatIso D hD hDfin S hS hSfin
    hC hB i₀ h₀ j₀ hj₀ ε
  let Γ := (G) ⋙ (ResK)
  let α := Functor.whiskerLeft Q.normalizedInductionFunctor e.hom ≫
    Functor.whiskerRight Q.normalizedOrdinaryComparison Γ
  refine ⟨α, ?_⟩
  intro Z lam hw hχ
  have : IsIso (Q.normalizedOrdinaryComparison.app Z) :=
    Q.normalizedOrdinaryComparison_isIso hC Z lam hw hχ
  change IsIso (e.hom.app (Q.normalizedInductionFunctor.obj Z) ≫
    Γ.map (Q.normalizedOrdinaryComparison.app Z))
  infer_instance

include hC hB D hD hDfin S hS hSfin i₀ h₀ j₀ hj₀ in
/-- Both normalized middle-degree inductions are exact on a short exact
sequence whose middle object has finite compact multiplicities and a
weakly good infinitesimal character. Only the compact middle-degree comparison is needed. -/
theorem normalized_induction_middle_shortExact
    (hreal : P.AdjointDefinedOverReal)
    (Y : ShortComplex (Representations.{u} Q.leviPair)) (hY : Y.ShortExact)
    (hfin : FiniteTypeMultiplicities Y.X₂.coaction)
    (lam : Module.Dual ℂ Q.C.h) (hgood : InWeaklyGoodRange (Q.shiftedPairing lam))
    (h₂ : Q.HasLeviInfinitesimalCharacter Y.X₂ lam) :
    (Y.map (LΓ Q.degree)).ShortExact ∧ (Y.map (RΓ Q.degree)).ShortExact := by
  have : Mono Y.f := hY.mono_f
  have : Epi Y.g := hY.epi_g
  have h₁ : Q.HasLeviInfinitesimalCharacter Y.X₁ lam := by
    obtain ⟨p, hp, hχ⟩ := h₂
    exact ⟨p, hp, hχ.of_injective (linearMap Y.f) (injective_of_mono Y.f)
      (enveloping_action_natural (linearMap Y.f) (morphism_intertwines Y.f).1)⟩
  have h₃ : Q.HasLeviInfinitesimalCharacter Y.X₃ lam := by
    obtain ⟨p, hp, hχ⟩ := h₂
    exact ⟨p, hp, hχ.of_surjective (linearMap Y.g) (surjective_of_epi Y.g)
      (enveloping_action_natural (linearMap Y.g) (morphism_intertwines Y.g).1)⟩
  have hker (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (c : TauCeti.Comodule ℂ B V) : letI := c; letI := Y.X₁.coaction
      Module.Finite ℂ (TauCeti.Comodule.Hom ℂ B V Y.X₁.V) := by
    let := c
    let := Y.X₁.coaction
    let := Y.X₂.coaction
    let i := toComoduleHom (morphism_intertwines Y.f)
    letI : AddCommGroup (TauCeti.Comodule.Hom ℂ B V Y.X₁.V) :=
      Module.addCommMonoidToAddCommGroup ℂ
    letI : AddCommGroup (TauCeti.Comodule.Hom ℂ B V Y.X₂.V) :=
      Module.addCommMonoidToAddCommGroup ℂ
    letI : Module.Finite ℂ (TauCeti.Comodule.Hom ℂ B V Y.X₂.V) :=
      RationalComodule.finite_hom_finite_source Y.X₂.coaction hfin V c
    exact FiniteDimensional.of_injective (RationalComodule.postcompose (U := V) i)
      (RationalComodule.postcompose_injective i (injective_of_mono Y.f))
  have hr := Q.rightCohomologicalInduction_middle_shortExact_of_finiteMultiplicity
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ hreal Y hY hker lam hgood h₃
  refine ⟨?_, hr⟩
  obtain ⟨ε⟩ := Q.compactLeviDeterminantLine_nonempty_scalarEquiv hC
  obtain ⟨α, hα⟩ := Q.exists_compact_normalized_comparison D hD hDfin S hS hSfin
    hC ε hB i₀ h₀ j₀ hj₀
  have ht := shortExact_map_iff_of_comparison α Y
    (hα _ lam hgood h₁) (hα _ lam hgood h₂) (hα _ lam hgood h₃)
  apply (shortExact_restrictLie_iff P.k.incl (P.compactLiePair_inclusion hC)
    (P.compactLiePair_adjoint hC) (Y.map (LΓ Q.degree))).mp
  exact ht.mpr ((shortExact_restrictLie_iff P.k.incl (P.compactLiePair_inclusion hC)
    (P.compactLiePair_adjoint hC) (Y.map (RΓ Q.degree))).mpr hr)

end ClassicalFPP.ProperThetaStableParabolic
