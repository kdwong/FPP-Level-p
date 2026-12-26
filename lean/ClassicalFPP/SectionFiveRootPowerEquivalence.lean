import ClassicalFPP.SectionFivePowerRelations
import Mathlib.Algebra.Lie.Weights.Killing
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexCartanRootSpaces
import TauCeti.Algebra.Lie.UniversalEnveloping.Functoriality

/-! Root-space proportionality identifies simple-root-power quotients. -/

noncomputable section
open LieAlgebra LieModule TauCeti.UniversalEnvelopingAlgebra

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g] [IsKilling ℂ g]

theorem rootSpace_nonzero_smul
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (α : h.root)
    (X Y : g) (hX : X ∈ rootSpace h (α.val : h → ℂ))
    (hY : Y ∈ rootSpace h (α.val : h → ℂ)) (hneX : X ≠ 0) (hneY : Y ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ X = c • Y := by
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' ⟨Y, hY⟩ (by simpa using hneY)).mp
    (IsKilling.finrank_rootSpace_eq_one _ (h.isNonZero_coe_root α)) ⟨X, hX⟩
  have he : X = c • Y := congrArg Subtype.val hc.symm
  exact ⟨c, fun hz ↦ hneX (by simpa only [hz, zero_smul] using he), he⟩

theorem exists_root_power_quotient_equiv
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] {S : Type*} (α : S → h.root)
    (p q : LieSubalgebra ℂ g) (e : p ≃ₗ⁅ℂ⁆ q) (F : S → p) (Y : S → q)
    (hneF : ∀ s, F s ≠ 0) (hneY : ∀ s, (Y s : g) ≠ 0)
    (hF : ∀ s, (e (F s) : g) ∈ rootSpace h ((α s).val : h → ℂ))
    (hY : ∀ s, (Y s : g) ∈ rootSpace h ((α s).val : h → ℂ)) (m : S → ℕ) :
    let J := Submodule.span (UniversalEnvelopingAlgebra ℂ p)
      (Set.range fun s ↦ (UniversalEnvelopingAlgebra.ι ℂ (F s)) ^ (m s + 1))
    let K := Submodule.span (UniversalEnvelopingAlgebra ℂ q)
      (Set.range fun s ↦ (UniversalEnvelopingAlgebra.ι ℂ (Y s)) ^ (m s + 1))
    ∃ Q : (UniversalEnvelopingAlgebra ℂ p ⧸ J) ≃ₗ[ℂ] (UniversalEnvelopingAlgebra ℂ q ⧸ K),
      (∀ u, Q (J.mkQ u) = K.mkQ (mapEquiv ℂ e u)) ∧
      ∀ a x, Q (a • x) = mapEquiv ℂ e a • Q x := by
  intro J K
  have hs (s : S) : ∃ c : ℂ, c ≠ 0 ∧ e (F s) = c • Y s := by
    have hn : (e (F s) : g) ≠ 0 := by
      intro hz
      apply hneF s
      exact e.injective ((show e (F s) = 0 from Subtype.ext hz).trans e.map_zero.symm)
    obtain ⟨c, hc, he⟩ := rootSpace_nonzero_smul h (α s) _ _ (hF s) (hY s) hn (hneY s)
    exact ⟨c, hc, Subtype.ext he⟩
  choose c hc he using hs
  let f := mapEquiv ℂ e
  have hr (s : S) : f ((UniversalEnvelopingAlgebra.ι ℂ (F s)) ^ (m s + 1)) =
      (c s) ^ (m s + 1) • (UniversalEnvelopingAlgebra.ι ℂ (Y s)) ^ (m s + 1) := by
    simp only [f, map_pow, mapEquiv_ι, he, map_smul, smul_pow]
  exact exists_scaled_relation_quotient_equiv f _ _ (fun s ↦ (c s) ^ (m s + 1))
    (fun s ↦ pow_ne_zero _ (hc s)) hr

end ClassicalFPP.SectionFive
