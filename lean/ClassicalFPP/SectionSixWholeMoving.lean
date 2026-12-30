import ClassicalFPP.SectionSixPositiveChains
import ClassicalFPP.SectionSixMovingLines
import ClassicalFPP.SectionSixRetainedCoordinates
import ClassicalFPP.SectionSixOddZero

/-! The limiting case of the spectral argument when the grading vanishes. -/

noncomputable section
open Module LieAlgebra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

variable {g I : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [Fintype I] [DecidableEq I]
  (G : PositiveCartan (ℂ ⊗[ℝ] g)) (e : Basis I ℂ (Dual ℂ G.h))

/-- The residual criterion in odd split rank on any positive Cartan with
one sign reversed by the involution. -/
theorem splitZero_of_character (R : IntegralDatum) (x : Dual ℂ G.h)
    (a : R.Index ≃ I) (hv : R.Character (fun i ↦ (e.repr x (a i)).re))
    (hodd : R.d = 0 → R.c % 2 = 1 →
      Set.range G.rootSystem.root = compactRowCoordinateRoots (Fin 0) e ∧
        ∃ i y, G.centralCharacter y = G.centralCharacter x ∧
          ∀ j, e.repr y j = if j = i then -e.repr x j else e.repr x j) :
    R.SplitZero := by
  apply hv.splitZero
  intro hd hc
  obtain ⟨he, i, y, hy, hθ⟩ := hodd hd hc
  obtain ⟨w, hw⟩ := (G.centralCharacter_eq_iff _ _).mp hy
  obtain ⟨k, hk⟩ := odd_sign_zero G.rootSystem e he x i w (by rw [← hw]; exact hθ)
  exact ⟨a.symm k, by rw [a.apply_symm_apply, hk]; rfl⟩

/-- When there is no positive content the argument uses neither
unitary witnesses nor a proper parabolic. -/
theorem whole_moving_lines (R : IntegralDatum)
    (he : Set.range G.rootSystem.root = compactRowCoordinateRoots (Fin (R.d % 2)) e)
    (hz : R.SplitZero)
    (Λ : G.DominantRealParameter) (x : Dual ℂ G.h)
    (hc : G.centralCharacter x = G.centralCharacter Λ.val.val)
    (hv : R.InCoordinates (fun _ ↦ 0) (fun i ↦ (e.repr x i).re))
    (hout : Λ.OutsideFPP) : ∃ S, R.Admissible S := by
  obtain ⟨α, pos, hα⟩ := character_simpleViolation G Λ x hc hout
  have hm : G.rootSystem.root α ∈ compactRowCoordinateRoots (Fin (R.d % 2)) e :=
    he ▸ Set.mem_range_self α
  have : Nonempty I := hm.2.elim (fun h ↦ ⟨h.2.choose⟩) (fun h ↦ ⟨h.choose⟩)
  exact hv.moving_zero hz (hα.orthogonal e he)

end ClassicalFPP.SectionSix
