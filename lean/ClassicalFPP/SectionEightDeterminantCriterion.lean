import ClassicalFPP.OrthogonalSpectralCriterion
import ClassicalFPP.SectionEightExponentBounds
import ClassicalFPP.SectionEightOrdinarySpectrum

/-! Exact numerical form of the fundamental parallelepiped condition in
Lemma 8.1. The parameter may be singular and the two plane entries may
coincide. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open SectionSix

theorem signed_spectrum_reindex {I J : Type*} (e : J ≃ I) (v : I → ℝ) (u : J → ℝ)
    (he : ∀ i, v (e i) = u i) :
    ((∃ ℓ h, AbsoluteSpectralGap (Set.range v) ℓ h) ∨
        ∀ i j, i ≠ j → 1 < v i + v j) ↔
      ((∃ ℓ h, AbsoluteSpectralGap (Set.range u) ℓ h) ∨
        ∀ i j, i ≠ j → 1 < u i + u j) := by
  have hr : Set.range v = Set.range u := by
    ext a
    constructor
    · rintro ⟨i,rfl⟩
      obtain ⟨j,rfl⟩ := e.surjective i
      exact ⟨j,(he j).symm⟩
    rintro ⟨j,rfl⟩
    exact ⟨e j,he j⟩
  rw [hr]
  apply or_congr Iff.rfl
  constructor
  · intro h i j hij
    rw [← he i,← he j]
    exact h (e i) (e j) (e.injective.ne hij)
  intro h i j hij
  obtain ⟨k,rfl⟩ := e.surjective i
  obtain ⟨l,rfl⟩ := e.surjective j
  rw [he,he]
  exact h k l (fun hkl ↦ hij (congrArg e hkl))

namespace DiagonalChamber
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {D : CompactWeightData P} {n : ℕ} [Nontrivial (Fin n)]
  {C : StarCoordinates D n} {z : Fin n → ℝ}
  (T : DiagonalChamber C z) {r δ : ℕ} (hd : n = 2*(r+1)+δ)
  {x : Fin (r+1) → ℝ} {t : ℤ}

/-- The central character determines the exact gap test in the
absolute spectrum of the inducing exponents. -/
theorem outside_iff_determinant (hδ : δ ≤ 1) (hn : ∀ i, 0 ≤ x i)
    (Λ : T.ordinaryCartan.DominantRealParameter)
    (hc : T.ordinaryCartan.centralCharacter (T.ordinaryParameter hd ((t:ℂ)/2) x) =
      Λ.centralCharacter) :
    Λ.OutsideFPP ↔ OutsideDeterminantSpectrum x δ t := by
  let ψ := T.ordinaryParameter hd ((t:ℂ)/2) x
  refine (OrthogonalSpectrum.outside_iff_typeD T.ordinaryCartan T.basis Λ ψ hc
    T.root_range).trans ?_
  refine signed_spectrum_reindex (residualOrdering hd)
    (fun i ↦ |(T.basis.repr ψ i).re|) (SectionEight.entry x δ ((t:ℝ)/2)) ?_
  intro j
  have h := T.ordinary_absolute_spectrum hd hδ x ((t:ℝ)/2) hn j
  have he : (((t:ℝ)/2 : ℝ) : ℂ) = (t:ℂ)/2 := by push_cast <;> rfl
  rw [he] at h
  exact h

/-- The parallelepiped conditions on the actual ordered exponents
need no signed permutation or choice of the last coordinate. -/
theorem inFPP_iff_exponent_bounds (hδ : δ ≤ 1) (ht : -1 ≤ t ∧ t ≤ 1)
    (hx : Antitone x) (hn : ∀ i, 0 ≤ x i)
    (Λ : T.ordinaryCartan.DominantRealParameter)
    (hc : T.ordinaryCartan.centralCharacter (T.ordinaryParameter hd ((t:ℂ)/2) x) =
      Λ.centralCharacter) :
    Λ.InFPP ↔ Exponents.Bounds x δ ((t:ℝ)/2) := by
  rw [← Exponents.no_violation_iff hδ ht hx hn, ← T.outside_iff_determinant hd hδ hn Λ hc,
    Λ.outsideFPP_iff,not_not]

end DiagonalChamber
end ClassicalFPP.SectionEight
