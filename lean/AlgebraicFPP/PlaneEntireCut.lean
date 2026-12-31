import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneFamilySeries
import AlgebraicFPP.PlaneCutSupport

/-! The cut without exterior sites acts identically on the compact rows. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option Elab.async false

namespace ClassicalFPP.SectionSeven
open SectionSix
variable {s t r u : ℕ} {α : Weight s} {β : Weight t} {A g : Type}
  [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P}
  {e : Basis (Fin s ⊕ Fin t) ℂ (Dual ℂ D.h)}
  {f : Basis (Fin r ⊕ Fin u) ℂ (Dual ℂ D.h)}

theorem tail_self {n : ℕ} (i : Fin n) : tailIndex (le_refl n) i = i := by
  apply Fin.ext
  change n - n + i.val = _
  rw [Nat.sub_self,zero_add]

theorem TailProjection.self (e : Basis (Fin s ⊕ Fin t) ℂ (Dual ℂ D.h)) :
    TailProjection e e LinearMap.id (le_refl s) (le_refl t) :=
  ⟨fun i ↦ by rw [tail_self,LinearMap.comp_id],fun i ↦ by rw [tail_self,LinearMap.comp_id]⟩

theorem TailProjection.all_rows {hr : r ≤ s} {hu : u ≤ t}
    (p : TailProjection e f LinearMap.id hr hu) (h₁ : r = s) (h₂ : u = t) :
    spinRows f (tailWeight α hr) (tailWeight β hu) = spinRows e α β := by
  subst r u
  have hf : f = e := by
    ext i : 1
    cases i with
    | inl i => simpa only [LinearMap.comp_id, tail_self] using p.left i
    | inr i => simpa only [LinearMap.comp_id, tail_self] using p.right i
  have hx : tailWeight α hr = α := funext fun i ↦ congrArg α (tail_self i)
  have hy : tailWeight β hu = β := funext fun i ↦ congrArg β (tail_self i)
  rw [hf,hx,hy]

variable (C : Cut α β)

theorem Cut.entire (h : ¬ C.Proper) : rank α β = s ∧ zeroLength β = t :=
  ⟨le_antisymm C.size (le_of_not_gt fun he ↦ h (.inl he)),
    le_antisymm (SectionFive.zeroLength_le β) (le_of_not_gt fun he ↦ h (.inr he))⟩

theorem Cut.initial_whole {b : Basis (Fin (rank α β) ⊕ Fin (zeroLength β)) ℂ (Dual ℂ D.h)}
    (p : TailProjection e b LinearMap.id C.size (SectionFive.zeroLength_le β))
    (h : ¬ C.Proper) : C.initial b = spinRows e α β := by
  have z := p.all_rows (α := α) (β := β) (C.entire h).1 (C.entire h).2
  rw [show tailWeight β (SectionFive.zeroLength_le β) = 0 from SectionFive.zero_tailWeight C.odd] at z
  exact z

#print axioms Cut.initial_whole
end ClassicalFPP.SectionSeven
