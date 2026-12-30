import ClassicalFPP.OrthogonalSeparatedRoots
import ClassicalFPP.SectionSixNativeViolation

/-! The fundamental parallelepiped in arbitrary signed coordinates,
including the terminal inequality in even orthogonal rank. -/
noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups
open Module LieAlgebra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxRecDepth 2600
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
namespace OrthogonalSpectrum
open SectionSix SectionSix.IntegralDatum

variable {I E : Type*} {v : I → ℝ}

theorem separated_of_gap {ℓ h : ℝ} (gap : AbsoluteSpectralGap (Set.range fun i ↦ |v i|) ℓ h) :
    Separated E v {i | h ≤ |v i|} := by
  obtain ⟨i,hi⟩ := gap.upper_mem
  have hh : 1 < h := by linarith [gap.width,gap.nonneg]
  refine ⟨⟨i,le_of_eq (Eq.symm hi)⟩,?_,?_,?_⟩
  · intro _ j hj
    exact lt_of_lt_of_le (by linarith : 1/2 < h) hj
  · intro j hj k hk
    have hk' : |v k| ≤ ℓ := (gap.separates _ ⟨k,rfl⟩).resolve_right hk
    exact lt_of_lt_of_le (show |v k| + 1 < h by linarith [gap.width]) hj
  intro j hj k _ _
  exact (hh.trans_le hj).trans_le (le_add_of_nonneg_right (abs_nonneg _))

theorem separated_of_short [Nonempty I] (h : ∀ i, 1/2 < |v i|) :
    Separated E v Set.univ := by
  refine ⟨Set.univ_nonempty,fun _ i _ ↦ h i,fun _ _ _ hno ↦ (hno trivial).elim,?_⟩
  intro i _ j _ _
  linarith [h i,h j]

theorem separated_of_terminal [Nonempty I] (hE : IsEmpty E)
    (h : ∀ i j, i ≠ j → 1 < |v i| + |v j|) : Separated E v Set.univ := by
  exact ⟨Set.univ_nonempty,fun he ↦ (hE.false he.some).elim,
    fun _ _ _ hno ↦ (hno trivial).elim,fun i _ j _ ↦ h i j⟩

variable [Fintype I] [DecidableEq I] [Nonempty I]
  {g : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] (G : PositiveCartan (ℂ ⊗[ℝ] g))
  (e : Basis I ℂ (Dual ℂ G.h)) (Λ : G.DominantRealParameter) (x : Dual ℂ G.h)
  (hc : G.centralCharacter x = G.centralCharacter Λ.val.val)
include hc

/-- The orthogonal separation alternatives are equivalent to failure
of the original simple-coroot inequalities. -/
theorem outside_iff_violation {d : ℕ}
    (he : Set.range G.rootSystem.root = compactRowCoordinateRoots (Fin (d % 2)) e) :
    Λ.OutsideFPP ↔ Violation d (fun i ↦ (e.repr x i).re) := by
  constructor
  · intro h
    obtain ⟨α,_,hα⟩ := character_simpleViolation G Λ x hc h
    exact hα.orthogonal (d := d) e he
  rintro (⟨ℓ,h,hg⟩ | ⟨_,hs⟩ | ⟨hd,_,ht⟩)
  · exact outside_of_separated G e he Λ x hc (separated_of_gap hg)
  · exact outside_of_separated G e he Λ x hc (separated_of_short hs)
  have hi : IsEmpty (Fin (d % 2)) := ⟨fun i ↦ by have := i.isLt; omega⟩
  exact outside_of_separated G e he Λ x hc (separated_of_terminal hi ht)

/-- The even orthogonal test requires the sum of two *distinct*
coordinates in absolute value. No nonvanishing assumption is needed. -/
theorem outside_iff_typeD
    (he : Set.range G.rootSystem.root = compactRowCoordinateRoots (Fin 0) e) :
    Λ.OutsideFPP ↔
      (∃ ℓ h, AbsoluteSpectralGap (Set.range fun i ↦ |(e.repr x i).re|) ℓ h) ∨
        ∀ i j, i ≠ j → 1 < |(e.repr x i).re| + |(e.repr x j).re| := by
  constructor
  · intro h
    rcases (outside_iff_violation G e Λ x hc (d := 0) he).mp h with
      gap | ⟨hodd,_⟩ | ⟨_,_,hs⟩
    · exact Or.inl gap
    · omega
    exact Or.inr hs
  rintro (⟨ℓ,h,gap⟩ | h)
  · exact outside_of_separated G e he Λ x hc (separated_of_gap gap)
  exact outside_of_separated G e he Λ x hc (separated_of_terminal inferInstance h)

end OrthogonalSpectrum
end ClassicalFPP
