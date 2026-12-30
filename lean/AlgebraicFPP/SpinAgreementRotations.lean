import AlgebraicFPP.SpinPairSurjection
import AlgebraicFPP.GeneratedTangentSpan

/-! Closed subgroups containing the simultaneous compact rotations
can be intersected before passing to the two compact projections. -/

noncomputable section
open Module Representation CliffordAlgebra Langlands.RealCoveringGroups
  Langlands.ClassicalAndExceptionalGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.Axes
open SpinClifford
variable {n c : ℕ}

open CompactFactor RationalComodule Langlands.LinearAlgebraicGroups
variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  (K : ABPTV.CompactRealization A)
  (D : SpinPlanes n c → AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))

theorem spinRotation_zero (i : SpinPlanes n c) : spinRotation i 0 = 1 := by
  cases i <;> simp [spinRotation]

theorem spinRotation_add (i : SpinPlanes n c) (t u : ℝ) :
    spinRotation i (t+u) = spinRotation i t * spinRotation i u := by
  have h : Multiplicative.ofAdd (t+u) = Multiplicative.ofAdd t * Multiplicative.ofAdd u := rfl
  cases i <;> simp [spinRotation,h]

structure ContainsCompactRotations (L : Subgroup (K.K × spinProduct n c)) : Prop where
  closed : IsClosed (L : Set (K.K × spinProduct n c))
  kernel : ∀ k, K.point k = 1 → (k,1) ∈ L
  rotations : ∀ i Z, RealLift (D i) Z → ∀ t k, K.point k = exponentialPoint Z t →
    (k,spinRotation i t) ∈ L

variable {K D}

theorem ContainsCompactRotations.inf {L S : Subgroup (K.K × spinProduct n c)}
    (h : ContainsCompactRotations K D L) (g : ContainsCompactRotations K D S) :
    ContainsCompactRotations K D (L ⊓ S) :=
  ⟨h.closed.inter g.closed,fun k hk ↦ ⟨h.kernel k hk,g.kernel k hk⟩,
    fun i Z hz t k hk ↦ ⟨h.rotations i Z hz t k hk,g.rotations i Z hz t k hk⟩⟩

theorem ContainsCompactRotations.cover
    [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))]
    {L : Subgroup (K.K × spinProduct n c)} (h : ContainsCompactRotations K D L)
    (hc : ∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1)
    (hs : Submodule.span ℂ (Set.range D) = ⊤)
    (hr : ∀ i, (CoordinateConjugation.complexification A).tangent (D i) = D i) :
    ∃ Ω : SpinPairMap n c K.K, ∀ g, (Ω.p g,Ω.q g) ∈ L := by
  refine spinPairMap_of_rotations K hc D hs L h.closed h.kernel ?_
  intro i
  have he (a : A) : ∃ r : ℝ, realEvaluation a (D i) = (r : ℂ) := by
    have hx := realEvaluation_conj a (D i)
    rw [hr] at hx
    exact ⟨(realEvaluation a (D i)).re,(Complex.conj_eq_iff_re.mp hx.symm).symm⟩
  obtain ⟨Z,hZ⟩ := ClassicalLinearRealGroup.real_tangent (D i) he
  refine ⟨Z,hZ,fun t ↦ ?_⟩
  obtain ⟨k,hk⟩ := K.point_onto (exponentialPoint Z t)
  exact ⟨k,hk,h.rotations i Z hZ t k hk⟩

end ClassicalFPP.SectionSeven.Axes
