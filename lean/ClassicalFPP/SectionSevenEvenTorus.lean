import ClassicalFPP.SectionSevenEvenRow

/-! The doubled Cartan operators of an even spin row. -/

noncomputable section
open scoped Classical
open LieAlgebra LieModule Module Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven

variable {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

def EvenRow.HasTorus {l : Fin r → ℕ} {u : V} (U : EvenRow l u)
    (T : Fin r → End ℂ V) : Prop :=
  ∀ w, ∀ v ∈ U.space w, ∀ i, T i v = (w i : ℂ) • v

theorem EvenRow.circle_hasTorus {u : V} (l : Fin 1 → ℕ) (hu : u ≠ 0)
    (hline : ℂ ∙ u = ⊤) :
    (EvenRow.circle l hu hline).HasTorus
      (fun i ↦ (highestRow l ∅ i : ℂ) • LinearMap.id) := by
  intro w v hv i
  by_cases he : w = highestRow l ∅
  · subst w
    rfl
  have h : v = 0 := by simpa only [EvenRow.circle, if_neg he, Submodule.mem_bot] using hv
  simp [h]

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g] [IsKilling ℂ g]
    {h : LieSubalgebra ℂ g} [h.IsCartanSubalgebra] {H : h}
    {e : Basis (Fin r) ℂ (Dual ℂ h)} [LieRingModule g V] [LieModule ℂ g V]
    [Module.Finite ℂ V] [LieModule.IsIrreducible ℂ g V]

/-- Twice the infinitesimal action of the coordinate Cartan vector. -/
def evenTorus (e : Basis (Fin r) ℂ (Dual ℂ h)) (i : Fin r) : End ℂ V :=
  (2 : ℂ) • LieModule.toEnd ℂ g V (((Module.evalEquiv ℂ h).symm (e.coord i) : h) : g)

theorem StandardD.row_hasTorus (D : StandardD h e H) (b : (IsKilling.rootSystem h).Base)
    {l : Fin r → ℕ} {u : V}
    (hu : IsHighestWeightVector h (positiveRootSubalgebra h H)
      (halfRow e (highestRow l ∅)) u) : (D.row b hu).HasTorus (evenTorus e) := by
  intro w v hv i
  have he := (LieModule.mem_weightSpace (fun Y : h ↦ halfRow e w Y) v).mp hv
    ((Module.evalEquiv ℂ h).symm (e.coord i))
  change ⁅(((Module.evalEquiv ℂ h).symm (e.coord i) : h) : g),v⁆ =
    halfRow e w ((Module.evalEquiv ℂ h).symm (e.coord i)) • v at he
  rw [Module.apply_evalEquiv_symm_apply, Basis.coord_apply, halfRow_repr] at he
  rw [evenTorus,LinearMap.smul_apply, LieModule.toEnd_apply_apply,he,smul_smul]
  congr 1
  ring

end ClassicalFPP.SectionSeven
