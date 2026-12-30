import ClassicalFPP.SectionSixReferenceForm
import ClassicalFPP.SectionSixCompactAction

/-! Symmetry of the variation of the inducing differential. -/

noncomputable section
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

set_option quotPrecheck false
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "o" => (⟨0, Set.mem_Ici.mpr (le_refl (0 : ℝ))⟩ : Ray)
local notation "oneRay" => (⟨1, Set.mem_Ici.mpr (zero_le_one (α := ℝ))⟩ : Ray)

variable {A g₀ K : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g₀] [LieAlgebra ℝ g₀]
  [Group K] {P : GKCoordinates (ℂ ⊗[ℝ] A) (ℂ ⊗[ℝ] g₀)} [P.Presentation]
  {κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)}
  {γ : PairConjugation P}
  {S J : Ray → Representations.{0} P}

namespace CompactAction

variable [TopologicalSpace K] [IsTopologicalGroup K]
  [T2Space K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- The compact form is obtained by integration. The translated
evaluation identity and reality of the inducing differential give
symmetry for every real direction simultaneously. -/
theorem reference (C : CompactAction κ γ S)
    (hsep : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (hc : ∀ a, Continuous fun k ↦ (κ k).ofConv a)
    (hfixed : ∀ k, γ.coordinate.point (κ k) = κ k)
    (hreal : ∀ z, γ.lie z = complexificationConjugation g₀ z) :
    ∃ B : (S o).V →ₗ⋆[ℂ] (S o).V →ₗ[ℂ] ℂ, B.IsSymm ∧
      (∀ v, v ≠ 0 → 0 < (B v v).re) ∧
      (∀ k x y, B (compactAt κ (S o) k x) (compactAt κ (S o) k y) = B x y) ∧
      ∀ (Y : g₀) x y,
        B (C.direction (1 ⊗ₜ[ℝ] Y) x) y = B x (C.direction (1 ⊗ₜ[ℝ] Y) y) := by
  obtain ⟨B, hs, hp, hi, b, Λ, hΛ⟩ :=
    reference_of_evaluation κ hsep hc γ.coordinate hfixed (S o).coaction C.ev C.separates
  refine ⟨B, hs, hp, hi, ?_⟩
  intro Y x y
  rw [hΛ, hΛ]
  apply congrArg Λ
  funext k
  change b (C.ev (compactAt κ (S o) k (C.direction (1 ⊗ₜ[ℝ] Y) x)))
    (C.ev (compactAt κ (S o) k y)) =
    b (C.ev (compactAt κ (S o) k x))
      (C.ev (compactAt κ (S o) k (C.direction (1 ⊗ₜ[ℝ] Y) y)))
  rw [C.translated, C.translated, map_smulₛₗ, LinearMap.smul_apply,
    C.real_coefficient hfixed hreal, map_smul]

end CompactAction
end ClassicalFPP.SectionSix
