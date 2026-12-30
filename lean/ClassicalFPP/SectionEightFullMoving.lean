import ClassicalFPP.SectionEightSelected
import ClassicalFPP.SectionEightIntervalSpectrum

/-! Spectral separation when the entire row is retained. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 810000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open SectionThree SectionSix SectionSix.IntegralDatum

variable {g : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {n r δ : ℕ} {S : Sites (Fin n)} {t : ℤ}
  {x : Fin r → ℝ}

/-- For a full residual interval the separation alternative is
impossible, since all contracted heights vanish. -/
theorem Longest.full_moving (L : Longest S n t) (e : Fin r ⊕ (Fin r ⊕ Fin δ) ≃ Fin n)
    (hδ : δ ≤ 1) (hn : ∀ i, 0 ≤ x i)
    (G : PositiveCartan (ℂ ⊗[ℝ] g))
    (b : Module.Basis (Fin n) ℂ (Module.Dual ℂ G.h))
    (hb : Set.range G.rootSystem.root = compactRowCoordinateRoots (Fin 0) b)
    (Λ : G.DominantRealParameter) (ψ : Module.Dual ℂ G.h)
    (hc : G.centralCharacter ψ = G.centralCharacter Λ.val.val)
    (ha : ∀ j, |(b.repr ψ (L.index (e j))).re| = entry x δ ((t:ℝ)/2) j)
    (hout : Λ.OutsideFPP) :
    ∃ I, Moving x (δ:ℝ) ((t:ℝ)/2) I := by
  obtain ⟨α,_,hα⟩ := character_simpleViolation G Λ ψ hc hout
  have hm' : G.rootSystem.root α ∈ compactRowCoordinateRoots (Fin 0) b :=
    hb ▸ Set.mem_range_self α
  let _ : Nonempty (Fin n) := hm'.2.elim (fun h ↦ ⟨h.2.choose⟩) (fun h ↦ ⟨h.choose⟩)
  let v := fun i ↦ (b.repr ψ i).re
  have out : Violation 0 v := hα.orthogonal (d := 0) b hb
  let R := L.spectrum (v := v) e hδ hn ha
  have hz (i : Fin n) : Longest.height (S) n i = 0 := by
    obtain ⟨j,rfl⟩ := Finite.surjective_of_injective L.injective i
    exact (abs_eq_zero.mpr (L.contracted_inside j))
  have nh (i : Fin n) : ¬0 < Longest.height (S) n i := by rw [hz]; exact lt_irrefl _
  rcases R.alternatives out (fun _ _ _ _ i hi ↦ (nh i hi).elim)
      (fun hp _ ↦ (nh (Classical.arbitrary _) (hp _)).elim) with sep|⟨I,move⟩
  · obtain ⟨u,_,_,hu,_,_,⟨i,hi⟩,_⟩ := sep
    exact (nh i (hu.trans_le hi)).elim
  exact ⟨I,move⟩

end ClassicalFPP.SectionEight
