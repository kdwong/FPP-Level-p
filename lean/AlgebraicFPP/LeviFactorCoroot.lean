import SharedGK.Modules.Basic
import AlgebraicFPP.LeviFactorCartan
import ClassicalFPP.SectionTenProductCoroots
import AlgebraicFPP.CorootRealSpan
import ClassicalFPP.RestrictedSignedRootNorm

/-! Coroots of a semisimple factor of a Levi and reality of restricted weights. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CartanFactor

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A g} {Q : ProperThetaStableParabolic P B}
  {L S : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]
  [LieRing S] [LieAlgebra ℂ S]
  {T : PositiveCartan L} {e : (L × S) ≃ₗ⁅ℂ⁆ Q.l} (F : CartanFactor Q T e)


local notation "𝔤" => ℂ ⊗[ℝ] g

open private ClassicalFPP.SectionTen.ProductSystem.coroot_image from ClassicalFPP.SectionTenProductCoroots

theorem lifted_root (α : T.h.root) :
    ∃ β : Q.C.h.root, F.projection.toLinearMap.dualMap α.val.toLinear = β.val.toLinear := by
  let b : Q.C.h → ℂ := α.val ∘ F.projection
  have hn : genWeightSpace (𝔤) b ≠ ⊥ := by
    obtain ⟨x,hx,h0⟩ := α.val.exists_ne_zero
    have hw : (e (x,0)).val ∈ genWeightSpace (𝔤) b := F.root_space hx
    intro hz
    rw [hz,LieSubmodule.mem_bot] at hw
    have he : e (x,0) = 0 := Subtype.ext hw
    exact h0 (congrArg Prod.fst (e.injective (he.trans e.map_zero.symm)))
  have hb : ¬ (⟨b,hn⟩ : Weight ℂ Q.C.h (𝔤)).IsZero := by
    intro h
    have ha : ¬ α.val.IsZero := by simpa [LieSubalgebra.root] using α.property
    apply ha
    funext x
    have hx : α.val (F.projection (F.inclusion x)) = 0 := congrFun h (F.inclusion x)
    rwa [F.retract] at hx
  exact ⟨⟨⟨b,hn⟩,by simpa [LieSubalgebra.root] using hb⟩,rfl⟩

/-- The image of the normalized coroot is the normalized coroot of the
root extended by zero on the complementary summand. -/
theorem lifted_coroot (α : T.h.root) :
    ∃ β : Q.C.h.root, F.inclusion (T.rootSystem.coroot α) = Q.C.rootSystem.coroot β := by
  obtain ⟨β,hβ⟩ := F.lifted_root α
  have hi : Function.Injective (firstInclusion e) := by
    intro x y h
    exact congrArg Prod.fst (e.injective (Subtype.ext h))
  have h := ClassicalFPP.SectionTen.ProductSystem.coroot_image T (firstInclusion e) hi Q.C α β
    F.projection.toLinearMap.dualMap (fun μ _ hx ↦ F.root_space hx) hβ
  exact ⟨β,Subtype.ext ((congrArg Subtype.val (F.include_eq _)).trans h)⟩

theorem real_restriction {ψ : Module.Dual ℂ Q.C.h}
    (hψ : ψ ∈ Q.C.rootSystem.rootSpan ℝ) :
    ψ.comp F.inclusion.toLinearMap ∈ T.rootSystem.rootSpan ℝ := by
  apply T.mem_rootSpan_of_coroots
  intro α
  obtain ⟨β,hβ⟩ := F.lifted_coroot α
  change (ψ (F.inclusion (T.rootSystem.coroot α))).im = 0
  rw [hβ]
  exact BottomLayerCartan.rootSpan_coroot_real (Q := Q) hψ β

end ClassicalFPP.CartanFactor
