import AlgebraicFPP.CompactEigenLift

/-! Cyclic generation by a supplement of the compact Lie algebra. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.HarishChandra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace Representations
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation] {X Y : Representations.{0} P}

/-- For a compact eigenvector, the enveloping algebra of a Lie
subalgebra supplementary to the compact algebra already generates
the entire cyclic module. The two algebras may intersect. -/
theorem InCyclic.supplement {v w : X.V} (hw : X.InCyclic v w)
    {χ : g → ℂ} (hv : X.CompactEigen χ v) (B : Submodule ℂ g)
    (hB : B ⊔ P.inclusion.range.toSubmodule = ⊤)
    (U : Submodule ℂ X.V) (hu : v ∈ U)
    (hs : ∀ x ∈ B, ∀ u ∈ U, X.action x u ∈ U) : w ∈ U := by
  let S : Submodule ℂ X.V := sInf {W : Submodule ℂ X.V |
    v ∈ W ∧ ∀ x ∈ B, ∀ u ∈ W, X.action x u ∈ W}
  have hS : v ∈ S := Submodule.mem_sInf.mpr fun _ h ↦ h.1
  have he (x) (hx : x ∈ B) (u) (h : u ∈ S) : X.action x u ∈ S :=
    Submodule.mem_sInf.mpr fun _ hW ↦ hW.2 _ hx _ (Submodule.mem_sInf.mp h _ hW)
  let T : Submodule ℂ X.V := S ⊓ ⨅ x : g, S.comap (X.action x)
  have hT (u : X.V) : u ∈ T ↔ u ∈ S ∧ ∀ x, X.action x u ∈ S := by
    simp only [T,Submodule.mem_inf,Submodule.mem_iInf,Submodule.mem_comap]
  have hST : S ≤ T := by
    apply sInf_le
    constructor
    · refine (hT v).mpr ⟨hS,fun x ↦ ?_⟩
      obtain ⟨b,hb,k,hk,rfl⟩ := Submodule.mem_sup.mp
        (show x ∈ B ⊔ P.inclusion.range.toSubmodule by rw [hB]; exact Submodule.mem_top)
      rw [map_add,LinearMap.add_apply,hv k hk]
      exact S.add_mem (he b hb _ hS) (S.smul_mem _ hS)
    intro b hb u h
    obtain ⟨h₁,h₂⟩ := (hT u).mp h
    refine (hT _).mpr ⟨he b hb u h₁,fun x ↦ ?_⟩
    have e := LinearMap.congr_fun (X.action.map_lie x b) u
    rw [Ring.lie_def,LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply] at e
    rw [sub_eq_iff_eq_add.mp e.symm]
    exact S.add_mem (h₂ _) (he b hb _ (h₂ _))
  have hSU : S ≤ U := sInf_le (show v ∈ U ∧ _ from ⟨hu,hs⟩)
  exact hSU (hw S (fun x u h ↦ ((hT u).mp (hST h)).2 x) hS)

end Representations

end ClassicalFPP
