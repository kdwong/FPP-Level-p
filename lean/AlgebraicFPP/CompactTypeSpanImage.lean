import AlgebraicFPP.CompactTypeSpan
import AlgebraicFPP.CompactMutualGeneration

/-! Multiplicity one and restriction of quotients to a prescribed family of compact types. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits TauCeti.Comodule Langlands.HarishChandra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule
namespace Representations

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {I : Type}
  {N Y : Representations.{0} P}

/-- With ambient multiplicity one it suffices for the type to occur in the
submodule. -/
theorem containsTypes_of_occurs {τ : I → CompactType A} (i : N ⟶ Y)
    (hi : Function.Injective (linearMap i)) (hm : ∀ k, (τ k).OccursOnce Y.coaction)
    (ho : ∀ k, (τ k).Occurs N.coaction) : ContainsTypes τ i := by
  intro k
  letI := (τ k).action
  letI := Y.coaction
  letI := N.coaction
  intro a u
  obtain ⟨b,hb⟩ := ho k
  let c := (toComoduleHom (morphism_intertwines i)).comp b
  have hn : c.toLinearMap ≠ 0 := by
    intro h
    apply hb
    apply LinearMap.ext
    intro v
    apply hi
    rw [LinearMap.zero_apply,map_zero]
    exact LinearMap.congr_fun h v
  obtain ⟨s,hs⟩ := (hm k).proportional (𝟙 Y) (fun _ _ h ↦ h) c a hn
  exact ⟨s • b u,(map_smul (linearMap i) s (b u)).trans (hs u)⟩

/-- A surjective quotient of a submodule still receives every prescribed
compact type from any smaller submodule containing those types. -/
theorem ContainsTypes.restrict_quotient {τ : I → CompactType A}
    {S W : Representations.{0} P} {j : S ⟶ Y} (hj : ContainsTypes τ j)
    (i : N ⟶ Y) (hi : Function.Injective (linearMap i)) (z : S ⟶ N) (hz : z ≫ i = j)
    (q : N ⟶ W) (hq : Function.Surjective (linearMap q)) :
    ContainsTypes τ (z ≫ q) := by
  intro k
  letI := (τ k).action
  letI := N.coaction
  letI := Y.coaction
  letI := W.coaction
  intro a u
  obtain ⟨b,hb⟩ := postcompose_surjective R.linearReductivity
    (toComoduleHom (morphism_intertwines q)) hq a
  obtain ⟨v,hv⟩ := hj k ((toComoduleHom (morphism_intertwines i)).comp b) u
  have he : linearMap z v = b u := by
    apply hi
    exact (LinearMap.congr_fun (congrArg linearMap hz) v).trans hv
  exact ⟨v,(congrArg (linearMap q) he).trans (DFunLike.congr_fun hb u)⟩

end Representations

end ClassicalFPP
