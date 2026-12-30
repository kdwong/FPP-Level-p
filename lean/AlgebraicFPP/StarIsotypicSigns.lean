import AlgebraicFPP.Symplectic.Scalar
import AlgebraicFPP.HCRealPointHermitianPairForm
import AlgebraicFPP.CompactRealization

/-! The sign of a normalized invariant Hermitian form. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
open RationalComodule

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  [R : P.pairCoordinates.Presentation] {X : HC.{0} R.pair}
  {μ τ : CompactType A}

local notation "Y" => inCoordinates R X

/-- An opposition of signs for one invariant form determines the
negative direction for every invariant form positive on the first type. -/
theorem negative_of_isotypic_product (K : CompactRealization A)
    (hP : P.AdjointDefinedOverReal) (hX : Simple X)
    (H : InvariantHermitianForm (P := P) R X)
    (hpos : ∀ u : μ.isotypic (Y).coaction, u.val ≠ 0 → 0 < (H.toForm u u).re)
    (F : (Y).InvariantHermitianForm (P.pairCoordinatesConjugation hP))
    (h : ∃ u : μ.isotypic (Y).coaction, ∃ v : τ.isotypic (Y).coaction,
      (F.toForm u u).re * (F.toForm v v).re < 0) :
    ∃ v : τ.isotypic (Y).coaction, (H.toForm v v).re < 0 := by
  obtain ⟨u,v,huv⟩ := h
  have hu : u.val ≠ 0 := by intro he; simp [he] at huv
  have hp := hpos u hu
  have hH : H.toForm ≠ 0 := by
    intro hz
    rw [hz] at hp
    exact (lt_irrefl (0 : ℝ)) hp
  have hF : F.toForm ≠ 0 := by
    intro hz
    rw [hz] at huv
    change (0 : ℂ).re * (0 : ℂ).re < 0 at huv
    simp at huv
  letI : MeasurableSpace K.K := borel K.K
  letI : BorelSpace K.K := ⟨rfl⟩
  let G := InvariantHermitianForm.ofPairForm X hP F
  obtain ⟨r,hr,he⟩ := InvariantHermitianForm.exists_nonzero_real_scalar G
    K.complexPoints K.separating (fun k ↦ (K.point k).ofConv) (fun _ ↦ rfl)
    H K.regular ((inCoordinates_simple R X).mp hX) hF hH
  have hv : (H.toForm u u).re * (H.toForm v v).re < 0 := by
    rw [he]
    change ((r : ℂ) * F.toForm u u).re * ((r : ℂ) * F.toForm v v).re < 0
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      mul_mul_mul_comm r _ r]
    exact mul_neg_of_pos_of_neg (mul_self_pos.mpr hr) huv
  refine ⟨v,lt_of_not_ge fun h₀ ↦ ?_⟩
  exact hv.not_ge (mul_nonneg hp.le h₀)

end ClassicalFPP.ABPTV
