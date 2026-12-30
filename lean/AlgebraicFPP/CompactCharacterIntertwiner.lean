import AlgebraicFPP.CompactCharacterGraph
import AlgebraicFPP.CompactCharacterProduct

/-! Maps from a cyclic angular module to the prescribed simple module. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing
open UniversalEnvelopingAlgebra RationalComodule
namespace CompactCharacter
variable {l : Type} [LieRing l] [LieAlgebra ℂ l] {V : Type} [AddCommGroup V] [Module ℂ V]
  (σ : l →ₗ⁅ℂ⁆ Module.End ℂ V)
variable {W : Type} [AddCommGroup W] [Module ℂ W] (τ : l →ₗ⁅ℂ⁆ Module.End ℂ W)

variable {ι : Type} [Fintype ι] (F : ι → Factor l)

theorem diagonal_character (G : Factor l) (hv : G.Character σ) (hw : G.Character τ) :
    G.Character (diagonal σ τ) := by
  let a := (diagonal σ τ).comp G.incl
  let b := σ.comp G.incl
  let c := τ.comp G.incl
  let p := LinearMap.fst ℂ V W
  let q := LinearMap.snd ℂ V W
  have hp (X u) : p (a X u) = b X (p u) := rfl
  have hq (X u) : q (a X u) = c X (q u) := rfl
  intro z u
  apply Prod.ext
  · change p (lift ℂ a z.val u) = p (G.χ z • u)
    rw [SectionThree.intertwines_enveloping_lift a b p hp,hv z (p u),map_smul]
  change q (lift ℂ a z.val u) = q (G.χ z • u)
  rw [SectionThree.intertwines_enveloping_lift a c q hq,hw z (q u),map_smul]

/-- Under the central reduction hypothesis on each summand, a
cyclic angular module maps to every simple module with the same
angular and infinitesimal characters. The image of the cyclic vector
may be prescribed. -/
theorem joint_map
    (ho : ∀ i j, i ≠ j → (F i).Orthogonal (F j))
    (hp : ∀ x : l, ∃ a : ∀ i, (F i).g, ∑ i, (F i).incl (a i) = x)
    (hc : ∀ i, (F i).Character σ) (hd : ∀ i, (F i).Character τ)
    (v : V) (w : W) (hv : v ≠ 0) (hw : w ≠ 0)
    (hv' : ∀ i, (F i).Angular σ v) (hw' : ∀ i, (F i).Angular τ w)
    (hgen : ∀ T : Submodule ℂ V, (∀ X u, u ∈ T → σ X u ∈ T) → v ∈ T → T = ⊤)
    (hs : ∀ T : Submodule ℂ W, (∀ X u, u ∈ T → τ X u ∈ T) → T = ⊥ ∨ T = ⊤) :
    ∃ f : V →ₗ[ℂ] W, f v = w ∧ ∀ X u, f (σ X u) = τ X (f u) := by
  have ha (i : ι) : (F i).Angular (diagonal σ τ) (v,w) :=
    fun X ↦ Prod.ext (hv' i X) (hw' i X)
  have hb (i : ι) : (F i).Angular (diagonal σ τ) (0,w) :=
    fun X ↦ Prod.ext ((map_zero (σ ((F i).incl ((F i).j X)))).trans (smul_zero ((F i).ζ X)).symm) (hw' i X)
  obtain ⟨N,hN,hI,hL⟩ := joint_line (diagonal σ τ) F
    (fun i ↦ diagonal_character σ τ _ (hc i) (hd i)) ho hp (v,w) ha
  refine graph σ τ v w hgen hs N hN hI ?_
  intro h
  obtain ⟨c,he⟩ := hL _ h hb
  have hz : c = 0 := (smul_eq_zero.mp (show c • v = 0 from congrArg Prod.fst he)).resolve_right hv
  have he' : c • w = w := congrArg Prod.snd he
  rw [hz,zero_smul] at he'
  exact hw he'.symm

end CompactCharacter
end ABPTV

end ClassicalFPP
