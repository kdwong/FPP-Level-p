import ClassicalFPP.SectionSixLeviRestriction
import ClassicalFPP.SectionSixPositiveRoots
import ClassicalFPP.OrthogonalHighestSpectralBound

/-! The maximal compact grading eigenspace is irreducible for the
actual degree-zero orthogonal Levi algebra, including singular gradings. -/

noncomputable section
open Matrix Langlands.RealCoveringGroups
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance] LieRing.ofAssociativeRing

variable {J : Type*} [Fintype J] [DecidableEq J]

local notation "L[" opp "]" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp)

theorem orthogonal_borel_le_centralizer_sup_positive
    (opp : J → J) (ho : Function.Involutive opp)
    (h : J → ℝ) (hh : ∀ i, h (opp i) = -h i) :
    let H := orthogonalPairingDiagonal opp ho (fun i ↦ (h i : ℂ)) (by
      intro i
      rw [hh, Complex.ofReal_neg])
    (orthogonalPairingBorel opp h).toSubmodule ≤ (gradingCentralizer H).toSubmodule ⊔
      ⨆ p : {p : J × J // h p.2 < h p.1},
        (LieModule.toEnd ℂ L[opp] L[opp] H).eigenspace ((h p.val.1 : ℂ) - (h p.val.2 : ℂ)) := by
  intro H A hA
  let S := (gradingCentralizer H).toSubmodule ⊔
    ⨆ p : {p : J × J // h p.2 < h p.1},
      (LieModule.toEnd ℂ L[opp] L[opp] H).eigenspace ((h p.val.1 : ℂ) - (h p.val.2 : ℂ))
  have hs : (2 : ℂ)⁻¹ • ∑ i, ∑ j, A.val i j • orthogonalPairingRootVector opp ho i j ∈ S := by
    apply S.smul_mem
    apply Submodule.sum_mem
    intro i _
    apply Submodule.sum_mem
    intro j _
    by_cases hij : h i < h j
    · have hzero : A.val i j = 0 := hA (i := i) (j := j) hij
      rw [hzero, zero_smul]
      exact S.zero_mem
    · apply S.smul_mem
      by_cases he : h i = h j
      · apply Submodule.mem_sup_left
        change ⁅H, orthogonalPairingRootVector opp ho i j⁆ = 0
        rw [lie_orthogonalPairingDiagonal_rootVector]
        simp [he]
      · have hji : h j < h i := lt_of_le_of_ne (le_of_not_gt hij) (Ne.symm he)
        apply Submodule.mem_sup_right
        apply Submodule.mem_iSup_of_mem (⟨(i, j), hji⟩ : {p : J × J // h p.2 < h p.1})
        apply Module.End.mem_eigenspace_iff.mpr
        exact lie_orthogonalPairingDiagonal_rootVector opp ho _ _ i j
  rwa [← orthogonalPairing_eq_sum_rootVectors opp ho A] at hs

theorem orthogonal_maximal_eigenspace_levi_irreducible
    (opp : J → J) (ho : Function.Involutive opp)
    (h : J → ℝ) (hh : ∀ i, h (opp i) = -h i)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule L[opp] V]
    [LieModule ℂ L[opp] V] [LieModule.IsIrreducible ℂ L[opp] V] (z : ℂ) :
    let H := orthogonalPairingDiagonal opp ho (fun i ↦ (h i : ℂ)) (by
      intro i
      rw [hh, Complex.ofReal_neg])
    (∀ t : ℂ, z.re < t.re → (LieModule.toEnd ℂ L[opp] V H).eigenspace t = ⊥) →
    (LieModule.toEnd ℂ L[opp] V H).eigenspace z ≠ ⊥ →
      LieModule.IsIrreducible ℂ (gradingCentralizer H)
        (gradingEigenspace (V := V) (gradingCentralizer H) H z (fun _ hX ↦ hX)) := by
  intro H hmax hne
  let α (p : {p : J × J // h p.1 < h p.2}) : ℂ := (h p.val.2 : ℂ) - (h p.val.1 : ℂ)
  let β (p : {p : J × J // h p.2 < h p.1}) : ℂ := (h p.val.1 : ℂ) - (h p.val.2 : ℂ)
  have hα (p) : 0 < (α p).re := by
    simpa only [α, Complex.sub_re, Complex.ofReal_re] using sub_pos.mpr p.property
  have hβ (p) : 0 < (β p).re := by
    simpa only [β, Complex.sub_re, Complex.ofReal_re] using sub_pos.mpr p.property
  have hn : (orthogonalPairingNegative opp h).toSubmodule ≤
      ⨆ p, (LieModule.toEnd ℂ L[opp] L[opp] H).eigenspace (-α p) := by
    simpa only [α, neg_sub] using!
      orthogonalPairingNegative_le_iSup_eigenspace (opp := opp) (hopp := ho) h hh
  have hb : (orthogonalPairingBorel opp h).toSubmodule ≤
      (gradingCentralizer H).toSubmodule ⊔
        ⨆ p, (LieModule.toEnd ℂ L[opp] L[opp] H).eigenspace (β p) :=
    orthogonal_borel_le_centralizer_sup_positive opp ho h hh
  exact maximal_eigenspace_levi_irreducible (orthogonalPairingNegative opp h)
    (orthogonalPairingBorel opp h) (gradingCentralizer H)
    (orthogonalPairingNegative_sup_borel (opp := opp) (hopp := ho) h hh)
    H α β hα hβ hn hb (fun _ hX ↦ hX) z hmax hne

/-- A matrix commuting with a diagonal grading has no entries between
distinct grading levels. -/
theorem orthogonal_gradingCentralizer_entry_eq_zero
    (opp : J → J) (ho : Function.Involutive opp)
    (h : J → ℝ) (hh : ∀ i, h (opp i) = -h i) (X : L[opp]) :
    let H := orthogonalPairingDiagonal opp ho (fun i ↦ (h i : ℂ)) (by
      intro i
      rw [hh, Complex.ofReal_neg])
    X ∈ gradingCentralizer H → ∀ i j, h i ≠ h j → X.val i j = 0 := by
  intro H hX i j hij
  change ⁅H, X⁆ = 0 at hX
  have he := congrArg (fun Y : L[opp] ↦ Y.val i j) hX
  change (Matrix.diagonal (fun k ↦ (h k : ℂ)) * X.val -
    X.val * Matrix.diagonal (fun k ↦ (h k : ℂ))) i j = 0 at he
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at he
  have he' : ((h i : ℂ) - (h j : ℂ)) * X.val i j = 0 := by
    linear_combination he
  exact (mul_eq_zero.mp he').resolve_left
    (sub_ne_zero.mpr (Complex.ofReal_injective.ne hij))

/-- Diagonal elements belong to the centralizer of every diagonal grading. -/
theorem orthogonal_diagonal_mem_gradingCentralizer
    (opp : J → J) (ho : Function.Involutive opp)
    (h d : J → ℂ) (hh : ∀ i, h (opp i) = -h i) (hd : ∀ i, d (opp i) = -d i) :
    orthogonalPairingDiagonal opp ho d hd ∈
      gradingCentralizer (orthogonalPairingDiagonal opp ho h hh) := by
  change ⁅orthogonalPairingDiagonal opp ho h hh, orthogonalPairingDiagonal opp ho d hd⁆ = 0
  apply Subtype.ext
  change ⁅Matrix.diagonal h, Matrix.diagonal d⁆ = 0
  simp [Ring.lie_def, Matrix.diagonal_mul_diagonal, mul_comm]

/-- A diagonal constant on every grading level is central in the
degree-zero orthogonal Levi algebra. -/
theorem orthogonal_level_diagonal_central
    (opp : J → J) (ho : Function.Involutive opp)
    (h : J → ℝ) (hh : ∀ i, h (opp i) = -h i)
    (d : J → ℂ) (hd : ∀ i, d (opp i) = -d i)
    (hlevel : ∀ i j, h i = h j → d i = d j) :
    let H := orthogonalPairingDiagonal opp ho (fun i ↦ (h i : ℂ)) (by
      intro i
      rw [hh, Complex.ofReal_neg])
    ∀ X ∈ gradingCentralizer H, ⁅orthogonalPairingDiagonal opp ho d hd, X⁆ = 0 := by
  intro H X hX
  apply Subtype.ext
  ext i j
  change (Matrix.diagonal d * X.val - X.val * Matrix.diagonal d) i j = 0
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hij : h i = h j
  · rw [hlevel i j hij]
    ring
  · rw [orthogonal_gradingCentralizer_entry_eq_zero opp ho h hh X hX i j hij]
    simp

/-- Every level-constant Cartan direction acts by its highest-vector
eigenvalue on a nonzero maximal orthogonal grading eigenspace. -/
theorem orthogonal_maximal_eigenspace_fixed_diagonal
    (opp : J → J) (ho : Function.Involutive opp)
    (h : J → ℝ) (hh : ∀ i, h (opp i) = -h i)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule L[opp] V]
    [LieModule ℂ L[opp] V] [LieModule.IsIrreducible ℂ L[opp] V]
    (d : J → ℂ) (hd : ∀ i, d (opp i) = -d i)
    (hlevel : ∀ i j, h i = h j → d i = d j) (z c : ℂ) (v : V) (hv : v ≠ 0) :
    let H := orthogonalPairingDiagonal opp ho (fun i ↦ (h i : ℂ)) (by
      intro i
      rw [hh, Complex.ofReal_neg])
    (∀ t : ℂ, z.re < t.re → (LieModule.toEnd ℂ L[opp] V H).eigenspace t = ⊥) →
    v ∈ (LieModule.toEnd ℂ L[opp] V H).eigenspace z →
    ⁅orthogonalPairingDiagonal opp ho d hd, v⁆ = c • v →
    ∀ w ∈ (LieModule.toEnd ℂ L[opp] V H).eigenspace z,
      ⁅orthogonalPairingDiagonal opp ho d hd, w⁆ = c • w := by
  intro H hmax hvH hvD
  have hne : (LieModule.toEnd ℂ L[opp] V H).eigenspace z ≠ ⊥ := by
    intro he
    exact hv (show v ∈ (⊥ : Submodule ℂ V) from he ▸ hvH)
  exact central_action_on_grading_eigenspace (gradingCentralizer H) H z (fun _ hX ↦ hX)
    (orthogonal_maximal_eigenspace_levi_irreducible opp ho h hh z hmax hne)
    (orthogonalPairingDiagonal opp ho d hd)
    (orthogonal_diagonal_mem_gradingCentralizer opp ho _ d _ hd)
    (orthogonal_level_diagonal_central opp ho h hh d hd hlevel) c v hv hvH hvD

/-- On a weakly dominant grading, the highest-vector eigenspace has
fixed eigenvalues for all Cartan directions constant on grading levels. -/
theorem orthogonal_highest_eigenspace_fixed_diagonal
    (opp : J → J) (ho : Function.Involutive opp)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule L[opp] V]
    [LieModule ℂ L[opp] V] [LieModule.IsIrreducible ℂ L[opp] V]
    (h : J → ℝ) (hh : ∀ i, h (opp i) = -h i) (hinj : Function.Injective h)
    (g : J → ℝ) (hg : ∀ i, g (opp i) = -g i)
    (hmono : ∀ i j, h i < h j → g i ≤ g j)
    (v : V) (hv : v ≠ 0)
    (hdiag : ∀ (a : J → ℂ) (ha : ∀ i, a (opp i) = -a i),
      ∃ c : ℂ, ⁅orthogonalPairingDiagonal opp ho a ha, v⁆ = c • v)
    (hpos : ∀ i j, h j < h i → ⁅orthogonalPairingRootVector opp ho i j, v⁆ = 0)
    (d : J → ℂ) (hd : ∀ i, d (opp i) = -d i)
    (hlevel : ∀ i j, g i = g j → d i = d j) (z c : ℂ) :
    let G := orthogonalPairingDiagonal opp ho (fun i ↦ (g i : ℂ)) (by
      intro i
      rw [hg, Complex.ofReal_neg])
    ⁅G, v⁆ = z • v → ⁅orthogonalPairingDiagonal opp ho d hd, v⁆ = c • v →
    ∀ w ∈ (LieModule.toEnd ℂ L[opp] V G).eigenspace z,
      ⁅orthogonalPairingDiagonal opp ho d hd, w⁆ = c • w := by
  intro G hvG hvD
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
  exact orthogonal_maximal_eigenspace_fixed_diagonal opp ho g hg d hd hlevel z c v hv
    hmax (Module.End.mem_eigenspace_iff.mpr hvG) hvD

/-- The diagonal coordinate of one oriented orthogonal plane. -/
def pairedCartanCoordinate (opp : J → J) (i j : J) : ℂ :=
  if j = i then 1 else if j = opp i then -1 else 0

theorem pairedCartanCoordinate_antisymmetric
    (opp : J → J) (ho : Function.Involutive opp) (i : J) (hi : opp i ≠ i) :
    ∀ j, pairedCartanCoordinate opp i (opp j) = -pairedCartanCoordinate opp i j := by
  intro j
  by_cases hji : j = i
  · subst j
    simp [pairedCartanCoordinate, hi]
  · by_cases hjo : j = opp i
    · subst j
      simp [pairedCartanCoordinate, ho i, hi]
    · have h1 : opp j ≠ i := by
        intro he
        exact hjo (by simpa only [ho j] using congrArg opp he)
      have h2 : opp j ≠ opp i := ho.injective.ne hji
      simp [pairedCartanCoordinate, hji, hjo, h1, h2]

/-- An isolated nonzero grading coordinate and its opposite determine a
diagonal that is constant on every grading level. -/
theorem pairedCartanCoordinate_constant_on_levels
    (opp : J → J) (ho : Function.Involutive opp)
    (g : J → ℝ) (hg : ∀ j, g (opp j) = -g j) (i : J)
    (hiso : ∀ j, g j = g i → j = i) :
    ∀ j k, g j = g k → pairedCartanCoordinate opp i j = pairedCartanCoordinate opp i k := by
  have hisoOpp : ∀ j, g j = g (opp i) → j = opp i := by
    intro j hj
    have he : opp j = i := hiso (opp j) (by rw [hg, hj, hg, neg_neg])
    simpa only [ho j] using congrArg opp he
  intro j k hjk
  have he1 : j = i ↔ k = i :=
    ⟨fun hj ↦ hiso k (hjk.symm.trans (congrArg g hj)),
      fun hk ↦ hiso j (hjk.trans (congrArg g hk))⟩
  have he2 : j = opp i ↔ k = opp i :=
    ⟨fun hj ↦ hisoOpp k (hjk.symm.trans (congrArg g hj)),
      fun hk ↦ hisoOpp j (hjk.trans (congrArg g hk))⟩
  simp only [pairedCartanCoordinate, he1, he2]

/-- Each isolated nonzero plane coordinate is fixed on the highest
grading eigenspace of the actual irreducible orthogonal representation. -/
theorem orthogonal_highest_eigenspace_plane_character
    (opp : J → J) (ho : Function.Involutive opp)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule L[opp] V]
    [LieModule ℂ L[opp] V] [LieModule.IsIrreducible ℂ L[opp] V]
    (h : J → ℝ) (hh : ∀ i, h (opp i) = -h i) (hinj : Function.Injective h)
    (g : J → ℝ) (hg : ∀ i, g (opp i) = -g i)
    (hmono : ∀ i j, h i < h j → g i ≤ g j)
    (v : V) (hv : v ≠ 0)
    (hdiag : ∀ (a : J → ℂ) (ha : ∀ i, a (opp i) = -a i),
      ∃ c : ℂ, ⁅orthogonalPairingDiagonal opp ho a ha, v⁆ = c • v)
    (hpos : ∀ i j, h j < h i → ⁅orthogonalPairingRootVector opp ho i j, v⁆ = 0)
    (i : J) (hi : g i ≠ 0) (hiso : ∀ j, g j = g i → j = i) (z c : ℂ) :
    let G := orthogonalPairingDiagonal opp ho (fun j ↦ (g j : ℂ)) (by
      intro j
      rw [hg, Complex.ofReal_neg])
    let hpair : opp i ≠ i := by
      intro he
      have he' := hg i
      rw [he] at he'
      exact hi (by linarith)
    let D := orthogonalPairingDiagonal opp ho (pairedCartanCoordinate opp i)
      (pairedCartanCoordinate_antisymmetric opp ho i hpair)
    ⁅G, v⁆ = z • v → ⁅D, v⁆ = c • v →
    ∀ w ∈ (LieModule.toEnd ℂ L[opp] V G).eigenspace z, ⁅D, w⁆ = c • w := by
  intro G hpair D hvG hvD
  exact orthogonal_highest_eigenspace_fixed_diagonal opp ho h hh hinj g hg hmono v hv
    hdiag hpos (pairedCartanCoordinate opp i)
    (pairedCartanCoordinate_antisymmetric opp ho i hpair)
    (pairedCartanCoordinate_constant_on_levels opp ho g hg i hiso) z c hvG hvD

end ClassicalFPP.SectionSix
