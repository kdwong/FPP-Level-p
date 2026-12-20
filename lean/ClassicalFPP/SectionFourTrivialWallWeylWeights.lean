import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FinCases
import ClassicalFPP.SectionFourTrivialWallRotationWeight
import ClassicalFPP.SectionFourLemma47Original
import ClassicalFPP.SectionFourLemma47MatrixBlockPoints
import ClassicalFPP.SectionFourLemma47PermutedDiagonalWeight
import ClassicalFPP.DiagonalWeightSubmodule

/-! Dominance and rotation-weight bounds for actual compact block constituents. -/

noncomputable section
open Matrix LieAlgebra LieModule WithConv Langlands.RealCoveringGroups ClassicalFPP.RationalComodule

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance] lemma47_matrixDiagonal_nilpotent

section CompactPoints

variable {r : ℕ} {G : Type} [Fintype G] [DecidableEq G]
local notation "I₀" => Fin (r + 1)
local notation "A₀" => compactSymplecticCoordinateAlgebra (r + 1)
local notation "H₀" => matrixDiagonalLie (r + 1)
local notation "Q" β => (matrixRowWeight (r + 1) (fun i ↦ ((β i : ℤ) : ℂ)) : H₀ → ℂ)

private local instance (k : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin k) ℝ) := isKilling_sp

local notation "Vec" τ => (Fin (τ).dim → ℂ)
private local instance (τ : CompactType (compactSymplecticCoordinateAlgebra (r + 1))) :
    LieRingModule (Matrix I₀ I₀ ℂ) (Vec τ) :=
  LieRingModule.compLieHom (Vec τ) (originalCompactMatrixAction (r + 1) τ.action)
private local instance (τ : CompactType (compactSymplecticCoordinateAlgebra (r + 1))) :
    LieModule ℂ (Matrix I₀ I₀ ℂ) (Vec τ) :=
  LieModule.compLieHom (Vec τ) (originalCompactMatrixAction (r + 1) τ.action)

variable (τ : CompactType (compactSymplecticCoordinateAlgebra (r + 1)))
local notation "U" => Vec τ
local notation "c" => τ.action
local notation "ρB" label => (matrixBlockPointRepresentation (n := r + 1) (J := G) label (V := U) c)

/-- The diagonal weights of a compact block constituent are stable under
every coordinate permutation that preserves the blocks. -/
theorem matrixBlockPointSubrepresentation_weight_perm (label : I₀ → G)
    (S : Subrepresentation (ρB label))
    (σ : Equiv.Perm I₀) (hσ : ∀ i, label (σ i) = label i)
    (β : I₀ → ℤ) (z : U) (hz : z ∈ S.toSubmodule) (hz0 : z ≠ 0)
    (hzD : z ∈ weightSpace U (Q β)) :
    ∃ y ∈ S.toSubmodule, y ≠ 0 ∧ y ∈ weightSpace U (Q (β ∘ σ)) := by
  let g := lemma47PermutationUnit σ
  have hsupport (π : Equiv.Perm I₀) (hπ : ∀ i, label (π i) = label i) :
      π.permMatrix ℂ ∈ matrixBlockLie label := by
    intro i j hij
    have hne : π i ≠ j := fun he ↦ hij ((hπ i).symm.trans (congrArg label he))
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, hne]
  obtain ⟨x, hx⟩ := matrixBlockPointsEmbedding_of_supported label g (hsupport σ hσ)
    (hsupport σ⁻¹ (fun i ↦ by
      change label (σ.symm i) = label i
      simpa using (hσ (σ.symm i)).symm))
  let ρ := ρB label
  let y := ρ x z
  have hy0 : y ≠ 0 := by
    intro hy
    have h : ρ x⁻¹ y = z := by
      change ρ x⁻¹ (ρ x z) = z
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
      rfl
    exact hz0 (h.symm.trans (hy ▸ map_zero (ρ x⁻¹)))
  refine ⟨y, S.apply_mem_toSubmodule x hz, hy0, (mem_weightSpace _ _).mpr ?_⟩
  let p := lemma47NativePointOfMatrix (r + 1) g
  have hp : ((originalNativeSymplecticMatrixCoordinates (r + 1)).points p).val = σ.permMatrix ℂ :=
    congrArg Units.val (lemma47NativePointOfMatrix_apply (r + 1) g)
  have hy : y = atPoint p.ofConv c z := by
    change atPoint (lemma47NativePointOfMatrix (r + 1) (matrixBlockPointsEmbedding label x)).ofConv c z = _
    rw [hx]
  rw [hy]
  apply (lemma47_original_diagonal_units_iff c (β ∘ σ) _).mpr
  exact lemma47OriginalDiagonalWeight_perm (r + 1) c β z
    ((lemma47_original_diagonal_units_iff c β z).mp ((mem_weightSpace _ _).mp hzD)) p σ hp

omit [Fintype G] [DecidableEq G] in
private theorem block_swap_preserves_label (label : I₀ → G) (i j : I₀)
    (hij : label i = label j) (k : I₀) : label (Equiv.swap i j k) = label k := by
  by_cases hi : k = i
  · subst k
    simpa using hij.symm
  by_cases hj : k = j
  · subst k
    simpa using hij
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]

/-- The absolute difference of the first and last coordinates of every
diagonal weight is bounded by their difference at the highest weight. -/
theorem matrixBlockPointSubrepresentation_abs_first_sub_last_le (label : I₀ → G) (ord : I₀ → ℕ)
    (hord : ∀ i j, label i = label j → ord i = ord j → i = j)
    (S : Subrepresentation (ρB label)) (hS : IsAtom S)
    (μ : I₀ → ℤ) (u : U) (hu : u ∈ S.toSubmodule) (hu0 : u ≠ 0) (hμ : u ∈ weightSpace U (Q μ))
    (hupper : ∀ i j, label i = label j → ord i < ord j → ⁅Matrix.single i j (1 : ℂ), u⁆ = 0)
    (β : I₀ → ℤ) (z : U) (hz : z ∈ S.toSubmodule) (hz0 : z ≠ 0) (hzβ : z ∈ weightSpace U (Q β))
    (i j : I₀) (hij : label i = label j)
    (hi : ∀ a, label a = label i → ord i ≤ ord a)
    (hj : ∀ a, label a = label j → ord a ≤ ord j) :
    |β i - β j| ≤ μ i - μ j := by
  let E := matrixBlockPointSubspaceEquiv (n := r + 1) (J := G) label (V := U) c
  have ht : IsAtom (E S) := (E.isAtom_iff S).mpr hS
  refine abs_le.mpr ⟨?_, matrixBlock_weight_first_sub_last_le label ord hord (E S) ht
    μ u hu hu0 hμ hupper β z hz hz0 hzβ i j hi hj⟩
  obtain ⟨y, hy, hy0, hyD⟩ := matrixBlockPointSubrepresentation_weight_perm τ label S
    (Equiv.swap i j) (block_swap_preserves_label label i j hij) β z hz hz0 hzβ
  have h := matrixBlock_weight_first_sub_last_le label ord hord (E S) ht
    μ u hu hu0 hμ hupper (β ∘ Equiv.swap i j) y hy hy0 hyD i j hi hj
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at h
  omega

/-- Extract an integral compact weight from an eigenvector for the
difference of two diagonal generators. -/
theorem matrixBlockPointSubrepresentation_diagonal_eigenvalue_weight
    (label : I₀ → G) (S : Subrepresentation (ρB label))
    (hspan : (⨆ β : I₀ → ℤ, weightSpace U (Q β)) = ⊤)
    (i j : I₀) (s : ℂ) (v : U) (hvS : v ∈ S.toSubmodule) (hv : v ≠ 0)
    (hvD : ⁅Matrix.single i i (1 : ℂ) - Matrix.single j j 1, v⁆ = s • v) :
    ∃ (β : I₀ → ℤ) (z : U), z ∈ S.toSubmodule ∧ z ≠ 0 ∧
      z ∈ weightSpace U (Q β) ∧ s = ((β i - β j : ℤ) : ℂ) := by
  let Y : H₀ := matrixDiagonalParameter (r + 1) fun k ↦
    (if k = i then 1 else 0) - (if k = j then 1 else 0)
  let E := originalCompactMatrixAction (r + 1) c Y.val
  let W : LieSubmodule ℂ H₀ U :=
    { S.toSubmodule with
      lie_mem := fun {h} {x} hx ↦ matrixBlockPointRepresentation_lie_of_stable
        (n := r + 1) label c S.toSubmodule (fun p _ hz ↦ S.apply_mem_toSubmodule p hz)
        h.val (fun k l hkl ↦ h.property (fun h' ↦ hkl (congrArg label h'))) x hx }
  have hY : Y.val = Matrix.single i i (1 : ℂ) - Matrix.single j j 1 := by
    ext a b
    by_cases he : a = b
    · subst b
      simp [Y, matrixDiagonalParameter, Matrix.single_apply, eq_comm]
    · have hi' : ¬(i = a ∧ i = b) := fun h ↦ he (h.1.symm.trans h.2)
      have hj' : ¬(j = a ∧ j = b) := fun h ↦ he (h.1.symm.trans h.2)
      simp [Y, matrixDiagonalParameter, Matrix.diagonal_apply_ne _ he, hi', hj']
  have hcomm (h : H₀) (z : U) : E ⁅h, z⁆ = ⁅h, E z⁆ := by
    have hh : ⁅Y.val, h.val⁆ = 0 := by
      rw [← Y.property.diagonal_diag, ← h.property.diagonal_diag]
      simp only [LieRing.of_associative_ring_bracket, Matrix.diagonal_mul_diagonal, mul_comm, sub_self]
    change ⁅Y.val, ⁅h.val, z⁆⁆ = ⁅h.val, ⁅Y.val, z⁆⁆
    simpa only [hh, zero_lie, zero_add] using leibniz_lie Y.val h.val z
  have hvE : E v = s • v := by
    change ⁅Y.val, v⁆ = s • v
    rw [hY]
    exact hvD
  obtain ⟨β, z, hzW, hz, hzβ, hzE⟩ :=
    ClassicalFPP.lieSubmodule_exists_weight_in_eigenspace (fun β : I₀ → ℤ ↦ Q β) hspan W E hcomm
      s v hvS hv hvE
  have hrow : (Q β) Y = ((β i - β j : ℤ) : ℂ) := by
    change (∑ k, (β k : ℂ) * Y.val k k) = _
    simp [Y, matrixDiagonalParameter, mul_sub, mul_ite, Finset.sum_sub_distrib, Int.cast_sub]
  have hs : s = ((β i - β j : ℤ) : ℂ) :=
    (smul_left_inj (R := ℂ) (m := z) hz).mp (hzE.symm.trans (((mem_weightSpace _ _).mp hzβ Y).trans
      (congrArg (fun a : ℂ ↦ a • z) hrow)))
  exact ⟨β, z, hzW, hz, hzβ, hs⟩

/-- An eigenvalue of the diagonal generator with entries one and minus
one at the ends of a compact block has norm at most the highest-weight
spread of the block. -/
theorem matrixBlockPointSubrepresentation_diagonal_generator_norm_le
    (label : I₀ → G) (ord : I₀ → ℕ)
    (hord : ∀ i j, label i = label j → ord i = ord j → i = j)
    (S : Subrepresentation (ρB label)) (hS : IsAtom S)
    (μ : I₀ → ℤ) (u : U) (hu : u ∈ S.toSubmodule) (hu0 : u ≠ 0) (hμ : u ∈ weightSpace U (Q μ))
    (hupper : ∀ i j, label i = label j → ord i < ord j → ⁅Matrix.single i j (1 : ℂ), u⁆ = 0)
    (hspan : (⨆ β : I₀ → ℤ, weightSpace U (Q β)) = ⊤)
    (i j : I₀) (hij : label i = label j)
    (hi : ∀ a, label a = label i → ord i ≤ ord a)
    (hj : ∀ a, label a = label j → ord a ≤ ord j)
    (s : ℂ) (v : U) (hvS : v ∈ S.toSubmodule) (hv : v ≠ 0)
    (hvD : ⁅Matrix.single i i (1 : ℂ) - Matrix.single j j 1, v⁆ = s • v) :
    ‖s‖ ≤ ((μ i - μ j : ℤ) : ℝ) := by
  obtain ⟨β, z, hzW, hz, hzβ, hs⟩ :=
    matrixBlockPointSubrepresentation_diagonal_eigenvalue_weight
      τ label S hspan i j s v hvS hv hvD
  rw [hs, Complex.norm_intCast, ← Int.cast_abs]
  exact_mod_cast matrixBlockPointSubrepresentation_abs_first_sub_last_le τ label ord hord S hS
    μ u hu hu0 hμ hupper β z hzW hz hzβ i j hij hi hj

/-- A highest diagonal weight is dominant on each of its ordered blocks. -/
theorem matrixBlockPointSubrepresentation_highest_dominant (label : I₀ → G) (ord : I₀ → ℕ)
    (hord : ∀ i j, label i = label j → ord i = ord j → i = j)
    (S : Subrepresentation (ρB label)) (hS : IsAtom S)
    (μ : I₀ → ℤ) (u : U) (hu : u ∈ S.toSubmodule) (hu0 : u ≠ 0) (hμ : u ∈ weightSpace U (Q μ))
    (hupper : ∀ i j, label i = label j → ord i < ord j → ⁅Matrix.single i j (1 : ℂ), u⁆ = 0)
    (i j : I₀) (hij : label i = label j) (hlt : ord i < ord j) : μ j ≤ μ i := by
  let E := matrixBlockPointSubspaceEquiv (n := r + 1) (J := G) label (V := U) c
  have ht : IsAtom (E S) := (E.isAtom_iff S).mpr hS
  obtain ⟨y, hy, hy0, hyD⟩ := matrixBlockPointSubrepresentation_weight_perm τ label S
    (Equiv.swap i j) (block_swap_preserves_label label i j hij) μ u hu hu0 hμ
  have h := matrixBlock_weight_cut_le label ord hord (E S) ht μ u hu hu0 hμ hupper
    (μ ∘ Equiv.swap i j) y hy hy0 hyD (label i) (ord i)
  have hterm (k : I₀) :
      (if label k = label i ∧ ord k ≤ ord i then (μ ∘ Equiv.swap i j) k else 0) =
        (if label k = label i ∧ ord k ≤ ord i then μ k else 0) +
          (if k = i then μ j - μ i else 0) := by
    by_cases hi : k = i
    · subst k
      simp [add_sub_cancel]
    by_cases hj : k = j
    · subst k
      simp [hi, not_le_of_gt hlt]
    simp [hi, Equiv.swap_apply_of_ne_of_ne hi hj]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  omega

private theorem exists_block_permutation_of_two_axes {I G : Type*}
    [DecidableEq G] (label : I → G) (a : G) (i j p q : I)
    (hi : label i = a) (hj : label j = a) (hp : label p = a) (hq : label q = a)
    (hij : i ≠ j) (hpq : p ≠ q) :
    ∃ σ : Equiv.Perm I, (∀ x, label (σ x) = label x) ∧ σ i = p ∧ σ j = q := by
  classical
  let B := {x : I // label x = a}
  let f : Fin 2 → B := ![⟨i, hi⟩, ⟨j, hj⟩]
  let h : Fin 2 → B := ![⟨p, hp⟩, ⟨q, hq⟩]
  have hf : Function.Injective f := by
    intro x y hxy
    fin_cases x <;> fin_cases y
    · rfl
    · exact (hij (congrArg Subtype.val hxy)).elim
    · exact (hij (congrArg Subtype.val hxy).symm).elim
    · rfl
  have hh : Function.Injective h := by
    intro x y hxy
    fin_cases x <;> fin_cases y
    · rfl
    · exact (hpq (congrArg Subtype.val hxy)).elim
    · exact (hpq (congrArg Subtype.val hxy).symm).elim
    · rfl
  obtain ⟨s, hs⟩ := Equiv.Perm.exists_extending_pair f h hf hh
  let σ := s.extendDomain (Equiv.refl B)
  refine ⟨σ, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : label x = a
    · dsimp only [σ]
      rw [Equiv.Perm.extendDomain_apply_subtype s (f := Equiv.refl B) (b := x) hx]
      exact (s ⟨x, hx⟩).property.trans hx.symm
    · dsimp only [σ]
      rw [Equiv.Perm.extendDomain_apply_not_subtype s (f := Equiv.refl B) (b := x) hx]
  · have he := Equiv.Perm.extendDomain_apply_image s (Equiv.refl B) (f 0)
    exact he.trans (congrArg Subtype.val (hs 0))
  · have he := Equiv.Perm.extendDomain_apply_image s (Equiv.refl B) (f 1)
    exact he.trans (congrArg Subtype.val (hs 1))

/-- The highest-weight spread bounds the difference of any two weight
coordinates in the active block. The first and last axes determine the
bound, while the tested pair may be the two original plane axes. -/
theorem matrixBlockPointSubrepresentation_abs_sub_le_spread
    (label : I₀ → G) (ord : I₀ → ℕ)
    (hord : ∀ i j, label i = label j → ord i = ord j → i = j)
    (S : Subrepresentation (ρB label)) (hS : IsAtom S)
    (μ : I₀ → ℤ) (u : U) (hu : u ∈ S.toSubmodule) (hu0 : u ≠ 0) (hμ : u ∈ weightSpace (U) (Q μ))
    (hupper : ∀ i j, label i = label j → ord i < ord j → ⁅Matrix.single i j (1 : ℂ), u⁆ = 0)
    (β : I₀ → ℤ) (z : U) (hz : z ∈ S.toSubmodule) (hz0 : z ≠ 0) (hzβ : z ∈ weightSpace (U) (Q β))
    (i j p q : I₀) (hij : label i = label j) (hpi : label p = label i) (hqi : label q = label i)
    (hne : i ≠ j) (hpq : p ≠ q)
    (hi : ∀ a, label a = label i → ord i ≤ ord a)
    (hj : ∀ a, label a = label j → ord a ≤ ord j) :
    |β p - β q| ≤ μ i - μ j := by
  obtain ⟨σ, hσ, hσi, hσj⟩ := exists_block_permutation_of_two_axes label (label i)
    i j p q rfl hij.symm hpi hqi hne hpq
  obtain ⟨y, hy, hy0, hyD⟩ := matrixBlockPointSubrepresentation_weight_perm τ label S
    σ hσ β z hz hz0 hzβ
  simpa only [Function.comp_apply, hσi, hσj] using
    matrixBlockPointSubrepresentation_abs_first_sub_last_le τ label ord hord S hS
      μ u hu hu0 hμ hupper (β ∘ σ) y hy hy0 hyD i j hij hi hj

end CompactPoints

end ClassicalFPP.SectionFour
