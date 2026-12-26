import ClassicalFPP.LowestWeightCentralCharacter

noncomputable section

open LieAlgebra UniversalEnvelopingAlgebra Langlands.RealCoveringGroups

namespace ClassicalFPP.PositiveCartan

universe u

variable {g : Type u} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  (C : PositiveCartan g)

/-- The same Cartan subalgebra with the opposite positive root system. -/
abbrev oppositeChamber : PositiveCartan g where
  h := C.h
  positiveElement := -C.positiveElement
  regular α := by
    rw [map_neg, Complex.neg_re]
    exact neg_ne_zero.mpr (C.regular α)

theorem oppositeChamber_rho : C.oppositeChamber.rho = -C.rho := by
  classical
  let R := C.rootSystem
  let _ := R.indexNeg
  let n : Equiv.Perm C.h.root := Function.Involutive.toPerm (fun α ↦ -α) neg_neg
  let p := fun α : C.h.root ↦ 0 < (α.1 C.positiveElement).re
  let q := fun α : C.h.root ↦ 0 < (α.1 (-C.positiveElement)).re
  have hneg (α : C.h.root) : R.root (-α) = -R.root α := R.root_eq_neg_iff.mpr rfl
  have hsign (α : C.h.root) : q (-α) ↔ p α := by
    change 0 < ((R.root (-α)) (-C.positiveElement)).re ↔
      0 < ((R.root α) C.positiveElement).re
    rw [hneg, LinearMap.neg_apply, map_neg, neg_neg]
  change (1 / 2 : ℂ) • (∑ α ∈ Finset.univ.filter q, R.root α) =
    -((1 / 2 : ℂ) • (∑ α ∈ Finset.univ.filter p, R.root α))
  simp only [Finset.sum_filter, ← smul_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Fintype.sum_equiv n.symm
  intro α
  change (if q α then R.root α else 0) = -(if p (-α) then R.root (-α) else 0)
  have hs : q α ↔ p (-α) := by simpa only [neg_neg] using hsign (-α)
  by_cases hα : q α
  · rw [if_pos hα, if_pos (hs.mp hα), hneg, neg_neg]
  · rw [if_neg hα, if_neg (fun h ↦ hα (hs.mpr h)), neg_zero]

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (UniversalEnvelopingAlgebra ℂ g) V]
  [IsScalarTower ℂ (UniversalEnvelopingAlgebra ℂ g) V]
  [SMulCommClass (UniversalEnvelopingAlgebra ℂ g) ℂ V]

/-- On a highest vector of weight λ, the centre acts through
Harish--Chandra evaluation at λ + ρ for the opposite positive chamber. -/
theorem centralCharacter_smul_of_highestWeight
    (lam : Module.Dual ℂ C.h) (v : V)
    (hw : ∀ x : C.h, ι ℂ (x : g) • v = lam x • v)
    (hp : ∀ x : positiveRootSubalgebra C.h C.positiveElement, ι ℂ (x : g) • v = 0)
    (z : C.Center) : z.val • v = C.oppositeChamber.centralCharacter (lam + C.rho) z • v := by
  apply C.oppositeChamber.centralCharacter_smul_of_lowestWeight
  · have he : lam + C.rho + C.oppositeChamber.rho = lam := by
      rw [C.oppositeChamber_rho, add_neg_cancel_right]
    intro x
    exact (hw x).trans (congrArg (fun f : Module.Dual ℂ C.h ↦ f x • v) he.symm)
  · change ∀ x : positiveRootSubalgebra C.h (-(-C.positiveElement)), ι ℂ (x : g) • v = 0
    rw [neg_neg]
    exact hp

end ClassicalFPP.PositiveCartan

