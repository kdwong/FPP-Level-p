import SharedGK.Modules.Basic
import AlgebraicFPP.CompactTypeSeparation

noncomputable section
open CategoryTheory TauCeti.Comodule
open Langlands.RealCoveringGroups LieAlgebra
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 410000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.CompactWeightData
open RationalComodule Representations

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} [P.pairCoordinates.Presentation] (D : CompactWeightData P)
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
local notation "B" => ℂ ⊗[ℝ] A
local notation "K₀" => P.compactLiePair hA
local notation "𝔫" => positiveRootSubalgebra D.h D.positiveElement
local notation "Λ" => Module.Dual ℂ D.h

/-- A highest weight realized in a finite module on which the
specified point acts by a given scalar. -/
def PointWeight (p : (B) →ₐ[ℂ] ℂ) (μ : Λ) (z : ℂ) : Prop :=
  ∃ T : Representations.{0} (K₀), FiniteDimensional ℂ T.V ∧
    (∀ x, atPoint p T.coaction x = z • x) ∧ ∃ v : T.V, v ≠ 0 ∧
      (∀ H : D.h, T.action H.val v = μ H • v) ∧
      (∀ Y : 𝔫, T.action Y.val v = 0)

theorem PointWeight.simple {p : (B) →ₐ[ℂ] ℂ} {μ : Λ} {z : ℂ}
    (h : D.PointWeight hA p μ z) :
    ∃ δ : CompactType A, D.IsHighestWeight δ μ ∧ ∀ x, atPoint p δ.action x = z • x := by
  obtain ⟨T,hT,hz,v,hv,hc,hn⟩ := h
  letI := T.coaction
  obtain ⟨δ,f,hf⟩ := detect_by_compact_type (P := P) hA T v hv
  letI := δ.action
  have he (Y : P.k) :
      (P.compactTypeGKModule hA δ).action Y (f v) = f (T.action Y v) := by
    let t := P.compactTangentEquiv Y
    have hw := LinearMap.congr_fun (T.differential t) v
    rw [P.pairInclusion_compactTangentEquiv hA] at hw
    rw [hw]
    exact differential_natural t f v
  refine ⟨δ,(P.compactTypeGKModule_highest_iff hA D δ μ).mpr ⟨f v,hf,?_,?_⟩,?_⟩
  · intro H
    rw [he,hc,map_smul]
  · intro Y
    rw [he,hn,map_zero]
  · have htop : f.range = ⊤ := (δ.simple.2 f.range).resolve_left fun hbot ↦ by
      have hmem : f v ∈ f.range.toSubmodule := by
        rw [TauCeti.Comodule.Hom.range_toSubmodule]
        exact ⟨v,rfl⟩
      rw [hbot,TauCeti.Subcomodule.bot_toSubmodule,Submodule.mem_bot] at hmem
      exact hf hmem
    have hs : Function.Surjective f.toLinearMap := LinearMap.range_eq_top.mp (by
      rw [← TauCeti.Comodule.Hom.range_toSubmodule,htop,TauCeti.Subcomodule.top_toSubmodule])
    intro x
    obtain ⟨y,rfl⟩ := hs x
    rw [atPoint_natural p f.toLinearMap f.2,hz,map_smul]

end ClassicalFPP.CompactWeightData
