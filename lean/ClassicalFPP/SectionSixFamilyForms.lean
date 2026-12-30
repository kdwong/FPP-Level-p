import AlgebraicFPP.HCHermitianCriterion
import AlgebraicFPP.HCForms
import ClassicalFPP.SectionSixCartanForms
import ClassicalFPP.SectionSixTwistDescent
import ClassicalFPP.SectionSixCompactAction
import ClassicalFPP.CompactHopfIntegral
import ClassicalFPP.LanglandsImageMultiplicity

/-! Hermiticity of the selected family. -/

noncomputable section
open Langlands.HarishChandra
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

open LieAlgebra
variable {A g₀ : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g₀] [LieAlgebra ℝ g₀]
  [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  {P : CartanPair A g₀} [ρP : P.pairCoordinates.Presentation]

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "θ" => complexificationLieEquiv P.theta

set_option quotPrecheck false
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "o" => (⟨0, Set.mem_Ici.mpr (le_refl (0 : ℝ))⟩ : Ray)
local notation "oneRay" => (⟨1, Set.mem_Ici.mpr (zero_le_one (α := ℝ))⟩ : Ray)

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [T2Space K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)}
  {S J : Ray → Representations.{0} P.pairCoordinates}

omit [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] in
theorem conjugation_fixes_points (hP : P.AdjointDefinedOverReal)
    (hK : ∀ k, ∃ p : A →ₐ[ℝ] ℝ, (κ k).ofConv = complexPoint A p) (k : K) :
    (P.pairCoordinatesConjugation hP).coordinate.point (κ k) = κ k := by
  obtain ⟨p, hp⟩ := hK k
  have hk : κ k = WithConv.toConv (complexPoint A p) := WithConv.ofConv_injective hp
  rw [hk]
  exact complexificationConjugation_fixed_realPoint p

theorem selected_family_forms
    (hP : P.AdjointDefinedOverReal)
    (h24 : ABPTV.HermitianCriterionStatement.{0,0,0} P)
    (C : CompactAction κ (P.pairCoordinatesConjugation hP) S)
    (hsep : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (hc : ∀ a, Continuous fun k ↦ (κ k).ofConv a)
    (hK : ∀ k, ∃ p : A →ₐ[ℝ] ℝ, (κ k).ofConv = complexPoint A p)
    (δ : CompactType A)
    (hirr : ∀ t, (J t).IsIrreducible)
    (hadm : ∀ t, (J t).IsHarishChandra)
    (hsub : ∀ t, Representations.IsSubquotient (J t) (S t))
    (ho : ∀ t, δ.Occurs (J t).coaction)
    (hχ : ∀ t, ∃ D : PositiveCartan 𝔤, D.HasRealInfinitesimalCharacter (J t).action)
    (ht : ∀ t, TwistInvariant (S t) (θ))
    (hm : Module.finrank ℂ ((typeAt κ δ).IntertwiningMap (compactAt κ (S o))) = 1) :
    ∀ t, ∃ H : (J t).InvariantHermitianForm (P.pairCoordinatesConjugation hP),
      H.toForm.Nondegenerate := by
  have hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A) :=
    fun a b h ↦ hsep a b fun k ↦ h (κ k).ofConv
  have hr : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A) :=
    CompactHecke.isLinearlyReductive_of_compactPoints κ hc hsep
  have hreal : SeparatingPointFamily (fun p : A →ₐ[ℝ] ℝ ↦ complexPoint A p) := by
    intro a b h
    apply hsep
    intro k
    obtain ⟨p, hp⟩ := hK k
    change (κ k).ofConv a = (κ k).ofConv b
    rw [hp]
    exact h p
  intro t
  let _ := δ.action
  let _ := (S t).coaction
  have hm' : Module.finrank ℂ
      (TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A) (Fin δ.dim → ℂ) (S t).V) = 1 :=
    (restrictionHomEquiv κ hsep δ.action (S t).coaction).finrank_eq.trans
      ((multiplicityPostEquiv (typeAt κ δ) (C.E t)).finrank_eq.symm.trans hm)
  exact cartan_form hP hreal h24 (J t) (hirr t) (hadm t) (hχ t)
    ((ht t).selected hA hr (cartan_fixes_inclusion P) (hirr t) (hsub t)
      δ.action δ.simple.2 (ho t) hm')

end ClassicalFPP.SectionSix
