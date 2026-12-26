import ClassicalFPP.SectionSixOrthogonalRestriction
import Mathlib.Algebra.Lie.Semisimple.Basic

/-! Irreducibility under the residual orthogonal algebra on the zero
grading coordinates, after the nonzero plane characters have been fixed. -/

noncomputable section
open Matrix Langlands.RealCoveringGroups
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

/-- Restriction preserves irreducibility when the omitted directions
act by scalars modulo the retained Lie algebra. -/
theorem restriction_irreducible_of_scalar_complement
    {L V : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
    [LieModule.IsIrreducible ℂ L V] (r : LieSubalgebra ℂ L)
    (hscalar : ∀ X : L, ∃ Y : r, ∃ c : ℂ, ∀ v : V, ⁅X, v⁆ = ⁅Y, v⁆ + c • v) :
    LieModule.IsIrreducible ℂ r V := by
  letI : Nontrivial V := LieModule.nontrivial_of_isIrreducible ℂ L V
  apply LieModule.IsIrreducible.mk
  intro N hN
  let M : LieSubmodule ℂ L V :=
    { N.toSubmodule with
      lie_mem := by
        intro X v hv
        obtain ⟨Y, c, he⟩ := hscalar X
        rw [he v]
        exact N.add_mem (N.lie_mem (x := Y) hv) (N.smul_mem c hv) }
  have hM : M ≠ ⊥ := by
    intro he
    have he' := congrArg (fun A : LieSubmodule ℂ L V ↦ A.toSubmodule) he
    exact hN (LieSubmodule.toSubmodule_injective he')
  exact LieSubmodule.toSubmodule_injective
    (congrArg (fun A : LieSubmodule ℂ L V ↦ A.toSubmodule)
      ((eq_bot_or_eq_top M).resolve_left hM))

attribute [local instance] LieRing.ofAssociativeRing

variable {J : Type*} [Fintype J] [DecidableEq J]
variable (opp : J → J) (ho : Function.Involutive opp)
  (g : J → ℝ) (hg : ∀ i, g (opp i) = -g i)

local notation "L[" σ "]" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix σ)
abbrev orthogonalRealGradingElement : L[opp] :=
  orthogonalPairingDiagonal opp ho (fun i ↦ (g i : ℂ)) (by
    intro i
    rw [hg, Complex.ofReal_neg])

local notation "G" => orthogonalRealGradingElement opp ho g hg

/-- The actual residual orthogonal algebra consists of the matrices
supported on the zero grading coordinates, inside the grading centralizer. -/
def orthogonalResidualLevi : LieSubalgebra ℂ (gradingCentralizer G) where
  carrier := {X | ∀ i j, g i ≠ 0 ∨ g j ≠ 0 → X.val.val i j = 0}
  zero_mem' := by intro i j _; rfl
  add_mem' := by
    intro X Y hX hY i j hij
    change X.val.val i j + Y.val.val i j = 0
    rw [hX i j hij, hY i j hij, add_zero]
  smul_mem' := by
    intro c X hX i j hij
    change c * X.val.val i j = 0
    rw [hX i j hij, mul_zero]
  lie_mem' := by
    intro X Y hX hY i j hij
    change (X.val.val * Y.val.val - Y.val.val * X.val.val) i j = 0
    rcases hij with hi | hj
    · have hx : ∀ k, X.val.val i k = 0 := fun k ↦ hX i k (Or.inl hi)
      have hy : ∀ k, Y.val.val i k = 0 := fun k ↦ hY i k (Or.inl hi)
      simp [Matrix.mul_apply, hx, hy]
    · have hx : ∀ k, X.val.val k j = 0 := fun k ↦ hX k j (Or.inr hj)
      have hy : ∀ k, Y.val.val k j = 0 := fun k ↦ hY k j (Or.inr hj)
      simp [Matrix.mul_apply, hx, hy]

/-- When every nonzero grading level is a singleton, the centralizer
is the sum of the residual orthogonal algebra and central diagonals. -/
theorem orthogonal_centralizer_residual_decomposition
    (hiso : ∀ i j, g i ≠ 0 → g i = g j → i = j)
    (X : gradingCentralizer G) :
    ∃ (d : J → ℂ) (hd : ∀ i, d (opp i) = -d i),
      (∀ i j, g i = g j → d i = d j) ∧
      ∃ Y : orthogonalResidualLevi opp ho g hg,
        X = Y.val + (⟨orthogonalPairingDiagonal opp ho d hd,
          orthogonal_diagonal_mem_gradingCentralizer opp ho _ d _ hd⟩ : gradingCentralizer G) := by
  let d (i : J) : ℂ := if g i = 0 then 0 else X.val.val i i
  have hd : ∀ i, d (opp i) = -d i := by
    intro i
    have he := (mem_orthogonalPairingLieAlgebra_iff opp ho X.val.val).mp X.val.property i i
    by_cases hi : g i = 0
    · simp [d, hg i, hi]
    · simp [d, hg i, hi, he]
  have hlevel : ∀ i j, g i = g j → d i = d j := by
    intro i j he
    by_cases hi : g i = 0
    · have hj : g j = 0 := he.symm.trans hi
      simp [d, hi, hj]
    · rw [hiso i j hi he]
  let D : gradingCentralizer G :=
    ⟨orthogonalPairingDiagonal opp ho d hd,
      orthogonal_diagonal_mem_gradingCentralizer opp ho _ d _ hd⟩
  have hR : X - D ∈ orthogonalResidualLevi opp ho g hg := by
    intro i j hij
    change X.val.val i j - (Matrix.diagonal d) i j = 0
    by_cases he : i = j
    · subst j
      have hi : g i ≠ 0 := hij.elim id id
      simp [d, hi]
    · have hne : g i ≠ g j := by
        intro hgij
        have hi : g i ≠ 0 := by
          rcases hij with hi | hj
          · exact hi
          · intro hi
            exact hj (hgij ▸ hi)
        exact he (hiso i j hi hgij)
      rw [Matrix.diagonal_apply_ne _ he, sub_zero]
      exact orthogonal_gradingCentralizer_entry_eq_zero opp ho g hg X.val X.property i j hne
  refine ⟨d, hd, hlevel, ⟨X - D, hR⟩, ?_⟩
  change X = X - D + D
  module

/-- The maximal eigenspace is irreducible for the actual zero-coordinate
orthogonal algebra when every nonzero grading level is isolated. -/
theorem orthogonal_maximal_eigenspace_residual_irreducible
    {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule L[opp] V]
    [LieModule ℂ L[opp] V] [LieModule.IsIrreducible ℂ L[opp] V]
    (hiso : ∀ i j, g i ≠ 0 → g i = g j → i = j) (z : ℂ)
    (hmax : ∀ t : ℂ, z.re < t.re → (LieModule.toEnd ℂ L[opp] V G).eigenspace t = ⊥)
    (v : V) (hv : v ≠ 0) (hvG : v ∈ (LieModule.toEnd ℂ L[opp] V G).eigenspace z)
    (hdiag : ∀ (d : J → ℂ) (hd : ∀ i, d (opp i) = -d i),
      ∃ c : ℂ, ⁅orthogonalPairingDiagonal opp ho d hd, v⁆ = c • v) :
    LieModule.IsIrreducible ℂ (orthogonalResidualLevi opp ho g hg)
      (gradingEigenspace (V := V) (gradingCentralizer G) G z (fun _ hX ↦ hX)) := by
  let W := gradingEigenspace (V := V) (gradingCentralizer G) G z (fun _ hX ↦ hX)
  have hne : (LieModule.toEnd ℂ L[opp] V G).eigenspace z ≠ ⊥ := by
    intro he
    exact hv (show v ∈ (⊥ : Submodule ℂ V) from he ▸ hvG)
  letI : LieModule.IsIrreducible ℂ (gradingCentralizer G) W :=
    orthogonal_maximal_eigenspace_levi_irreducible opp ho g hg z hmax hne
  apply restriction_irreducible_of_scalar_complement
  intro X
  obtain ⟨d, hd, hlevel, Y, hsplit⟩ := orthogonal_centralizer_residual_decomposition opp ho g hg hiso X
  obtain ⟨c, hvD⟩ := hdiag d hd
  have hD := orthogonal_maximal_eigenspace_fixed_diagonal opp ho g hg d hd hlevel z c v hv
    hmax hvG hvD
  refine ⟨Y, c, ?_⟩
  intro w
  apply Subtype.ext
  change ⁅(X : L[opp]), (w : V)⁆ = ⁅(Y.val : L[opp]), (w : V)⁆ + c • (w : V)
  have hsplit' : (X : L[opp]) = (Y.val : L[opp]) + orthogonalPairingDiagonal opp ho d hd :=
    congrArg Subtype.val hsplit
  rw [hsplit', add_lie, hD w.val w.property]

/-- The highest grading eigenspace is irreducible under the residual
orthogonal algebra for a weakly dominant grading with isolated nonzero levels. -/
theorem orthogonal_highest_eigenspace_residual_irreducible
    {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule L[opp] V]
    [LieModule ℂ L[opp] V] [LieModule.IsIrreducible ℂ L[opp] V]
    (h : J → ℝ) (hh : ∀ i, h (opp i) = -h i) (hinj : Function.Injective h)
    (hmono : ∀ i j, h i < h j → g i ≤ g j)
    (hiso : ∀ i j, g i ≠ 0 → g i = g j → i = j)
    (v : V) (hv : v ≠ 0)
    (hdiag : ∀ (a : J → ℂ) (ha : ∀ i, a (opp i) = -a i),
      ∃ c : ℂ, ⁅orthogonalPairingDiagonal opp ho a ha, v⁆ = c • v)
    (hpos : ∀ i j, h j < h i → ⁅orthogonalPairingRootVector opp ho i j, v⁆ = 0)
    (z : ℂ) (hvG : ⁅G, v⁆ = z • v) :
    LieModule.IsIrreducible ℂ (orthogonalResidualLevi opp ho g hg)
      (gradingEigenspace (V := V) (gradingCentralizer G) G z (fun _ hX ↦ hX)) := by
  have hmax : ∀ t : ℂ, z.re < t.re → (LieModule.toEnd ℂ L[opp] V G).eigenspace t = ⊥ := by
    intro t ht
    apply le_antisymm _ bot_le
    intro w hw
    change w = 0
    by_contra hw0
    have hbound := ClassicalFPP.orthogonal_highest_diagonal_weight_upper opp ho
      h hh hinj g hg hmono v hv hdiag hpos z t w hw0 hvG
      (Module.End.mem_eigenspace_iff.mp hw)
    exact (not_le_of_gt ht) hbound
  exact orthogonal_maximal_eigenspace_residual_irreducible opp ho g hg hiso z hmax v hv
    (Module.End.mem_eigenspace_iff.mpr hvG) hdiag

end ClassicalFPP.SectionSix
