import ClassicalFPP.RationalIsotypicExhaustion
import ClassicalFPP.CompactHopfIntegral
import ClassicalFPP.SectionSixCompactAction

/-! Projection of a nonzero functional to an occurring compact
type. We use the rational compact action on the whole tensor. -/

noncomputable section
open Representation Module ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven

variable {A K V W : Type} [CommRing A] [HopfAlgebra ℝ A] [Group K]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def dualIntertwiner {ρ : Representation ℂ K V} {σ : Representation ℂ K W}
    (f : ρ.IntertwiningMap σ) : σ.dual.IntertwiningMap ρ.dual where
  toLinearMap := f.toLinearMap.dualMap
  isIntertwining' k := by
    apply LinearMap.ext
    intro a
    apply LinearMap.ext
    intro v
    change a (σ k⁻¹ (f v)) = a (f (ρ k⁻¹ v))
    rw [f.isIntertwining _ _]

theorem rational_projection (c : RationalRepresentation A V)
    (hred : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A))
    (a : Dual ℂ V) (ha : a ≠ 0) :
    ∃ τ : CompactType A, τ.Occurs c ∧
      letI := τ.action
      letI := c
      ∃ f : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A) (Fin τ.dim → ℂ) V, f.toLinearMap.dualMap a ≠ 0 := by
  let _ := c
  by_contra hn
  have hh : (⨆ τ : CompactType A, τ.isotypic c) ≤ LinearMap.ker a := by
    apply iSup_le
    intro τ
    let _ := τ.action
    unfold CompactType.isotypic
    refine iSup_le fun f y hy ↦ ?_
    obtain ⟨v,rfl⟩ := hy
    apply LinearMap.mem_ker.mpr
    by_contra h
    refine hn ⟨τ,⟨f,?_⟩,f,fun he ↦ h (LinearMap.congr_fun he v)⟩
    intro he
    exact h (by rw [he, LinearMap.zero_apply, map_zero])
  rw [CompactType.iSup_isotypic_eq_top c hred] at hh
  exact ha (LinearMap.ker_eq_top.mp (top_unique hh))

variable [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
  (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))

theorem compact_projection (hsep : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (hc : ∀ a, Continuous fun k ↦ (κ k).ofConv a) (c : RationalRepresentation A V)
    {σ : Representation ℂ K W} (e : σ.Equiv (Representation.dual ((pointRepresentation c).comp κ)))
    (w : W) (hw : w ≠ 0) :
    ∃ τ : CompactType A, τ.Occurs c ∧ ∃ q : σ.IntertwiningMap (typeAt κ τ).dual, q w ≠ 0 := by
  have hn : e w ≠ 0 := fun h ↦ hw (e.toLinearEquiv.injective (h.trans e.toLinearEquiv.map_zero.symm))
  obtain ⟨τ,ht,f,hf⟩ := rational_projection c
    (CompactHecke.isLinearlyReductive_of_compactPoints κ hc hsep) (e w) hn
  let _ := c
  let _ := τ.action
  exact ⟨τ,ht,(dualIntertwiner (restrictionHomEquiv κ hsep τ.action c f)).comp
    e.toIntertwiningMap,hf⟩

end ClassicalFPP.SectionSeven
