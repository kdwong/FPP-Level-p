import AlgebraicFPP.ChamberConjugacy

/-! Change of positive Cartan for a real infinitesimal character.
All simple-coroot values are preserved, including those equal to zero. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 2400

namespace ClassicalFPP.PositiveCartan

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  {C J : PositiveCartan g}

namespace ChamberConjugacy

variable (c : ChamberConjugacy C J)

/-- The map on real spans of roots is the restriction of the map
on the complex duals of the Cartans. -/
def realWeight (x : C.rootSystem.rootSpan ℝ) : J.rootSystem.rootSpan ℝ := by
  let L := c.dual.toLinearMap.restrictScalars ℝ
  have h : C.rootSystem.rootSpan ℝ ≤ (J.rootSystem.rootSpan ℝ).comap L := by
    rw [Submodule.span_le]
    rintro _ ⟨α,rfl⟩
    change c.dual (C.rootSystem.root α) ∈ J.rootSystem.rootSpan ℝ
    rw [← c.root]
    exact Submodule.subset_span ⟨_,rfl⟩
  exact ⟨c.dual x.val, h x.property⟩

private theorem pair (x : C.rootSystem.rootSpan ℝ) (α : C.h.root) :
    (C.realRootSystem.coroot' α x : ℂ) = x.val (C.rootSystem.coroot α) := by
  let _ := RootPairing.IsValuedIn.trans C.rootSystem ℝ ℤ
  exact C.rootSystem.restrictScalars_toLinearMap_apply_apply ℝ x (C.realRootSystem.coroot α)

theorem pairing (x : C.rootSystem.rootSpan ℝ) (α : C.h.root) :
    J.realRootSystem.coroot' (c.roots α) (c.realWeight x) = C.realRootSystem.coroot' α x := by
  apply Complex.ofReal_injective
  rw [pair, pair, c.coroot]
  exact c.dual_apply x.val _

def parameter (Λ : C.DominantRealParameter) : J.DominantRealParameter :=
  ⟨c.realWeight Λ.val, by
    intro β hb
    obtain ⟨α, rfl⟩ := c.roots.surjective β
    rw [c.pairing]
    exact Λ.property α ((c.simple α).mp hb)⟩

variable (Λ : C.DominantRealParameter)

theorem character : (c.parameter Λ).centralCharacter = Λ.centralCharacter :=
  c.centralCharacter Λ.val.val

theorem pairCoroot (α : C.h.root) :
    (c.parameter Λ).pairCoroot (c.roots α) = Λ.pairCoroot α :=
  c.pairing Λ.val α

/-- The exterior of the fundamental parallelepiped is invariant
under the chosen conjugation. -/
theorem outside_iff : (c.parameter Λ).OutsideFPP ↔ Λ.OutsideFPP := by
  constructor
  · rintro ⟨β,hβ,h⟩
    obtain ⟨α,rfl⟩ := c.roots.surjective β
    exact ⟨α,(c.simple α).mp hβ,by rwa [c.pairCoroot] at h⟩
  · rintro ⟨α,hα,h⟩
    exact ⟨c.roots α,(c.simple α).mpr hα,by rwa [c.pairCoroot]⟩

theorem inside_iff : (c.parameter Λ).InFPP ↔ Λ.InFPP :=
  not_iff_not.mp ((c.parameter Λ).outsideFPP_iff.symm.trans
    ((c.outside_iff Λ).trans Λ.outsideFPP_iff))

end ChamberConjugacy
end ClassicalFPP.PositiveCartan
