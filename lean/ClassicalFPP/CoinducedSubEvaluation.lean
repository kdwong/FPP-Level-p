import SharedGK.Modules.Basic
import ClassicalFPP.CoinducedSections

/-! Evaluation at the identity separates compact intertwiners into any
subrepresentation of a coinduced representation. -/

noncomputable section

open Representation Langlands.RealCoveringGroups

set_option autoImplicit false

namespace ClassicalFPP.CompactSections

variable {C K U H : Type*} [Group C] [Group K]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup H] [Module ℂ H]

/-- If two compact intertwiners into a subrepresentation of coinduction
agree after evaluation at the identity, then they agree everywhere.
Indeed, evaluation at $k$ equals evaluation at the identity after
translation by $k$ on the source. -/
theorem subCoinduced_intertwiner_eq_of_evaluation
    (i : C →* K) (σ : Representation ℂ C H)
    (S : Subrepresentation (coind i σ)) (τ : Representation ℂ K U)
    {F G : τ.IntertwiningMap S.toRepresentation}
    (h : ∀ v, (F v).val.val 1 = (G v).val.val 1) : F = G := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  apply Subtype.ext
  funext k
  have hk := h (τ k v)
  rw [F.isIntertwining, G.isIntertwining] at hk
  change (F v).val.val (1 * k) = (G v).val.val (1 * k) at hk
  change (F v).val.val k = (G v).val.val k
  simpa only [one_mul] using hk

/-- A scalar identity after evaluation at the identity holds for the
entire compact intertwiner. -/
theorem subCoinduced_intertwiner_eq_smul_of_evaluation
    (i : C →* K) (σ : Representation ℂ C H)
    (S : Subrepresentation (coind i σ)) (τ : Representation ℂ K U)
    (F G : τ.IntertwiningMap S.toRepresentation) (a : ℂ)
    (h : ∀ v, (F v).val.val 1 = a • (G v).val.val 1) :
    F = a • G := by
  apply subCoinduced_intertwiner_eq_of_evaluation i σ S τ
  intro v
  change (F v).val.val 1 = a • (G v).val.val 1
  exact h v

end ClassicalFPP.CompactSections
