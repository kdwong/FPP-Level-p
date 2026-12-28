import ClassicalFPP.RationalCompactGKModule
import ClassicalFPP.RationalComoduleProduct
import Mathlib.Algebra.Module.ULift

noncomputable section

open ClassicalFPP.RationalComodule TauCeti.Comodule
open Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.CartanPair

universe u

variable {A₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation] (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))

local notation "A" => ℂ ⊗[ℝ] A₀
private abbrev compactTypeLiftEquiv (δ : CompactType A₀) :
    ULift.{u} (Fin δ.dim → ℂ) ≃ₗ[ℂ] (Fin δ.dim → ℂ) := ULift.moduleEquiv

local notation "E" => compactTypeLiftEquiv

/-- The original compact type in the universe of the ambient algebraic pair. -/
abbrev compactTypePairLift (δ : CompactType A₀) : Representations.{u} (P.compactLiePair hA) :=
  P.compactRationalModule hA (transport δ.action (E δ))

theorem compactTypePairLift_irreducible (δ : CompactType A₀) :
    (P.compactTypePairLift hA δ).IsIrreducible := by
  let _ := δ.action
  let _ : TauCeti.Comodule ℂ A (ULift.{u} (Fin δ.dim → ℂ)) := transport δ.action (E δ)
  unfold Representations.IsIrreducible compactTypePairLift
  rw [compactRationalModule_coaction]
  let _ : Nontrivial (Fin δ.dim → ℂ) := δ.simple.1
  let f := transportHom δ.action (E δ)
  refine ⟨(E δ).toEquiv.nontrivial, fun S _ ↦ ?_⟩
  letI : TauCeti.Comodule ℂ A (P.compactTypePairLift hA δ).V := transport δ.action (E δ)
  rcases δ.simple.2 (S.map f) with h | h
  · left
    refine bot_unique ?_
    intro w hw
    have hw' := TauCeti.Subcomodule.mem_map_of_mem f hw
    rw [h, TauCeti.Subcomodule.mem_bot] at hw'
    apply TauCeti.Subcomodule.mem_bot.mpr
    exact (E δ).injective (hw'.trans ((E δ).map_zero).symm)
  · right
    refine top_unique ?_
    intro w _
    have hw : f w ∈ S.map f := h.symm ▸ TauCeti.Subcomodule.mem_top _
    obtain ⟨v, hv, he⟩ := TauCeti.Subcomodule.mem_map.mp hw
    exact (E δ).injective (show E δ v = E δ w from he) ▸ hv


/-- The lifted compact type is simple for the rational compact action. -/
theorem compactTypePairLift_simple (δ : CompactType A₀) :
    let T := P.compactTypePairLift hA δ
    letI := T.coaction
    ∀ N : TauCeti.Subcomodule ℂ A T.V, N = ⊥ ∨ N = ⊤ := by
  let T := P.compactTypePairLift hA δ
  dsimp only
  intro N
  apply (P.compactTypePairLift_irreducible hA δ).2 N
  intro x t ht
  obtain ⟨D, rfl⟩ := P.compactLiePair_full hA x
  letI := T.coaction
  letI := N.instComodule
  let z : N := ⟨t, ht⟩
  have he := (LinearMap.congr_fun (T.differential D) t).trans
    (differential_natural D N.subtype z)
  rw [he]
  exact (coactComponent (tangentFunctional A D) z).property

theorem compactTypePairLift_highest (D : CompactWeightData P)
    (δ : CompactType A₀) (μ : Module.Dual ℂ D.h) (hμ : D.IsHighestWeight δ μ) :
    let T := P.compactTypePairLift hA δ
    ∃ w : T.V, w ≠ 0 ∧ (∀ H : D.h, T.action (H : P.k) w = μ H • w) ∧
      ∀ Y : positiveRootSubalgebra D.h D.positiveElement, T.action (Y : P.k) w = 0 := by
  obtain ⟨v, hv, hcart, hpos⟩ := (P.compactTypeGKModule_highest_iff hA D δ μ).mp hμ
  let T := P.compactTypePairLift hA δ
  let e := E δ
  let _ := δ.action
  let _ : TauCeti.Comodule ℂ A (ULift.{u} (Fin δ.dim → ℂ)) := transport δ.action e
  let f := transportHom δ.action e
  let w : T.V := e.symm v
  have hew : e w = v := e.apply_symm_apply v
  have hf (x : P.k) : e (T.action x w) = (P.compactTypeGKModule hA δ).action x v := by
    calc
      _ = (P.compactTypeGKModule hA δ).action x (e w) :=
        (differential_natural (P.compactTangentEquiv x) f w).symm
      _ = _ := congrArg _ hew
  refine ⟨w, fun h ↦ hv (e.symm.injective (h.trans e.symm.map_zero.symm)), ?_, ?_⟩
  · intro H
    apply e.injective
    rw [hf, hcart, map_smul, hew]
  · intro Y
    apply e.injective
    rw [hf, hpos, map_zero]

end ClassicalFPP.CartanPair
