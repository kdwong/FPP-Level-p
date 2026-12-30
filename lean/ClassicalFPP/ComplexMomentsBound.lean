import ClassicalFPP.ComplexMomentsBidegree

/-! A bound on the first bidegree in a finite-dimensional space. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ComplexMoments
open SphericalMoments

variable {a : ℝ} {x y : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  {P T : Module.End ℂ V} {u : ℕ → ℕ → V}

/-- The first nonzero term has bounded total degree. The bound depends
only on the spectrum of the ordinary spherical Laplacian. -/
theorem degree_bound [FiniteDimensional ℂ V] (ha : 0 ≤ a) (P T : Module.End ℂ V) :
    ∃ N : ℕ, ∀ u, Recurs a P T u →
      (∀ i j, i+j < N → u i j = 0) → ∀ m n, u m n = 0 := by
  let D := laplace a P T
  have hd : 0 < 2*a+1 := by positivity
  have hf := D.finite_hasEigenvalue.preimage (eigen_injective hd).injOn
  obtain ⟨N,hN⟩ := hf.bddAbove
  refine ⟨N+1,fun u hu hz m n ↦ ?_⟩
  suffices ∀ k i j : ℕ, i+j = k → u i j = 0 from this (m+n) m n rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rintro i j rfl
    by_contra hne
    have he : D.HasEigenvalue (eigen (2*a+1) (i+j)) :=
      Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr
          (hu.laplace_at_first ha i j fun l r h ↦ ih (l+r) h l r rfl),hne⟩
    have hj : i+j ≤ N :=
      hN (show i+j ∈ eigen (2*a+1) ⁻¹' {μ | D.HasEigenvalue μ} from he)
    exact hne (hz i j (Nat.lt_succ_of_le hj))

/-- Subtraction of the term of bidegree $(n,m)$ preserves both
difference equations. -/
theorem Recurs.remove (hu : Recurs a P T u) (ha : 0 ≤ a) (m n : ℕ)
    (hz : ∀ i j, i+j < m+n → u i j = 0) :
    Recurs a P T (fun i j ↦ u i j - quotient a n m i j •
      ((quotient a n m m n)⁻¹ • u m n)) := by
  obtain ⟨ht,hp⟩ := hu.bidegree ha m n hz
  apply hu.sub
  exact of_bidegree ha n m (by rw [map_smul,ht,smul_comm]) (by rw [map_smul,hp,smul_comm])

end ClassicalFPP.ComplexMoments
