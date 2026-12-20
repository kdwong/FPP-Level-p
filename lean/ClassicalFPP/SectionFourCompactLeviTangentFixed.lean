import ClassicalFPP.SectionFourRationalTangentFixed
import ClassicalFPP.SectionFourConstantCompactLevi
import ClassicalFPP.SectionFourConnectedEnvelopingCenter
import ClassicalFPP.SectionFourContentLeviProductCoordinates
import ClassicalFPP.SectionFourOriginalCompactConnected

noncomputable section
open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

theorem compactConstantLevel_rationalTangentFixed (n : ℕ) (a : ℝ) :
    RationalTangentFixed (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n (fun _ ↦ a)) :=
  rationalTangentFixed_equiv (compactConstantLevelOriginalEquiv n a)
    (fun V _ _ d v hv p ↦ originalCompact_fixed_of_tangent_zero n d v hv p)

/-- For every original signed-level compact Levi, infinitesimal
fixedness of a rational vector implies fixedness by all complex points. -/
theorem compactLevi_rationalTangentFixed (n : ℕ) (c : Fin n → ℝ) :
    RationalTangentFixed (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      have hc : c = fun _ ↦ (0 : ℝ) := funext fun i ↦ Fin.elim0 i
      rw [hc]
      exact compactConstantLevel_rationalTangentFixed 0 0
    let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    let S := {i : Fin n // c i = c i₀}
    let T := {i : Fin n // ¬c i = c i₀}
    let p := Fintype.card S
    let q := Fintype.card T
    let e : Fin n ≃ Fin p ⊕ Fin q :=
      (Equiv.sumCompl (fun i : Fin n ↦ c i = c i₀)).symm.trans
        (Equiv.sumCongr (Fintype.equivFin S) (Fintype.equivFin T))
    have hl (i : Fin p) : c (e.symm (.inl i)) = c i₀ := by
      change c (((Fintype.equivFin S).symm i).val) = c i₀
      exact ((Fintype.equivFin S).symm i).property
    have hr (j : Fin q) : c (e.symm (.inr j)) ≠ c i₀ := by
      change c (((Fintype.equivFin T).symm j).val) ≠ c i₀
      exact ((Fintype.equivFin T).symm j).property
    have hsep (i : Fin p) (j : Fin q) : c (e.symm (.inl i)) ≠ c (e.symm (.inr j)) := by
      rw [hl]
      exact (hr j).symm
    have hp : 0 < p := Fintype.card_pos_iff.mpr ⟨⟨i₀, rfl⟩⟩
    have hcard : n = p + q := by simpa [p, q] using Fintype.card_congr e
    have hq : q < n := by omega
    have hleft : c ∘ e.symm ∘ Sum.inl = fun _ ↦ c i₀ := funext hl
    have h₁ : RationalTangentFixed
        (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra p (c ∘ e.symm ∘ Sum.inl)) := by
      rw [hleft]
      exact compactConstantLevel_rationalTangentFixed p (c i₀)
    exact rationalTangentFixed_equiv (compactLeviProductComplexHopfEquiv c e hsep).symm
      (rationalTangentFixed_product _ _ h₁ (ih q hq (c ∘ e.symm ∘ Sum.inr)))

/-- The full enveloping centre is fixed by the actual compact coaction
whenever its differential consists of inner derivations. -/
theorem compactLevi_envelopingCenter_fixed (n : ℕ) (c : Fin n → ℝ)
    {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    (d : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c) g)
    (hd : EnvelopingCoaction.PreservesBracket d)
    (hder : ∀ D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c),
      ∃ a : g, ∀ x : g,
        LinearMap.tensorComponent (tangentFunctional _ D) (d.coact x) = ⁅a, x⁆)
    (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g)) :
    (EnvelopingCoaction.comodule d hd).coact z.val = z.val ⊗ₜ[ℂ] 1 := by
  apply tensor_eq_of_algebraicPoints (compactLeviComplexAlgebraicPointsSeparate n c)
  intro p
  simp only [LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply, map_one, one_smul]
  apply compactLevi_rationalTangentFixed n c _ (EnvelopingCoaction.comodule d hd) z.val
  intro D
  obtain ⟨a, ha⟩ := hder D
  have he := EnvelopingCoaction.differential_adjoint d hd D a ha z.val
  change LinearMap.tensorComponent (tangentFunctional _ D)
    ((EnvelopingCoaction.comodule d hd).coact z.val) = _ at he
  rw [he, Subalgebra.mem_center_iff.mp z.property (UniversalEnvelopingAlgebra.ι ℂ a), sub_self]

end ClassicalFPP.SectionFour
