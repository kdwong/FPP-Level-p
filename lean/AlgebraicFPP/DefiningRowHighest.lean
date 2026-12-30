import AlgebraicFPP.CompactTensorWeight
import ClassicalFPP.SectionSevenDefiningRow

/-! A dominant shift by a weight of the defining row. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.RootData
open ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2850
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
open Module ClassicalFPP.SectionSix

variable {ε a : ℕ} {μ : CompactType A₀} {χ : Dual ℂ D.h}

theorem DefiningRow.highest {w : Fin a → Dual ℂ D.h}
    {c : RationalRepresentation A₀ (RowSpace ε a)} (hc : DefiningRow w c)
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hconn : ∀ e : ℂ ⊗[ℝ] A₀, e * e = e → e = 0 ∨ e = 1)
    (hμ : D.IsHighestWeight μ χ) (s : CompactRowIndex (Fin ε) (Fin a))
    (bounds : ∀ γ : D.h.root, 0 < (γ.1 D.positiveElement).re →
      0 ≤ ((χ + compactRowCartanWeight w s) (D.coroot γ)).re ∧
      ∀ i : CompactRowIndex (Fin ε) (Fin a),
        (compactRowCartanWeight (fun k ↦ w k (D.coroot γ)) i).re < (χ (D.coroot γ)).re + 2) :
    ∃ τ : CompactType A₀, D.IsHighestWeight τ (χ + compactRowCartanWeight w s) := by
  let u : RowSpace ε a := Pi.single s (1 : ℂ)
  have hu : u ≠ 0 := by
    intro h
    have := congrFun h s
    simp [u] at this
  have hw (Y : D.h) : P.compactRationalAction c Y u = compactRowCartanWeight w s Y • u := by
    funext i
    rw [hc, Pi.smul_apply,smul_eq_mul]
    by_cases hi : i = s
    · subst i
      congr 1
      rcases s with j | j | j <;> rfl
    simp [u,hi]
  suffices hb : ∀ γ : D.h.root, 0 < (γ.1 D.positiveElement).re →
      0 ≤ ((χ + compactRowCartanWeight w s) (D.coroot γ)).re ∧
      ∀ (t : ℂ) (v : RowSpace ε a), v ≠ 0 → P.compactRationalAction c (D.coroot γ) v = t • v →
        t.re < (χ (D.coroot γ)).re + 2 by
    obtain ⟨τ,hτ,_⟩ := compact_tensor_highest_type D hA hconn μ
      (ν := compactRowCartanWeight w s) hμ c u hu hw hb
    exact ⟨τ,hτ⟩
  intro γ hγ
  refine ⟨(bounds γ hγ).1,fun t v hv ht ↦ ?_⟩
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  have he := congrFun ht i
  rw [hc,Pi.smul_apply,smul_eq_mul] at he
  have eq : compactRowCartanWeight (fun k ↦ w k (D.coroot γ)) i = t :=
    mul_right_cancel₀ (show v i ≠ 0 from hi) he
  rw [← eq]
  exact (bounds γ hγ).2 i

end ClassicalFPP.SectionSeven
