import ClassicalFPP.SectionSixOriginalFullBasis

/-! Nonvanishing of every original full root on the compact Cartan. -/

noncomputable section
open Matrix LieAlgebra LieModule Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable (E I F K : Type u) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]
  [Subsingleton E] [Subsingleton F]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)]
  [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K)]
  (P : CartanPair A₀ (SignatureRealLieAlgebra E I F K))
  (hθ : P.theta = signatureRealCartan E I F K)
  {B : Type u} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan E I F K P)

include hθ hD in
theorem signature_bottomLayer_root_nonzero (α : Q.C.h.root) : C.root α ≠ 0 := by
  intro hz
  obtain ⟨X, hX, hX0⟩ := α.val.exists_ne_zero
  have hZ : X ∈ signatureAmbientCompactCentralizer E I F K P hθ := by
    intro t
    let T : D.h := ⟨signatureCompactDiagonalMap P hθ t, by
      rw [hD]
      exact signatureCompactDiagonal_mem_standardCartan E I F K P hθ t⟩
    have hv := LinearMap.congr_fun hz T
    change α.val (C.includeCompact T) = 0 at hv
    have he := IsKilling.lie_eq_smul_of_mem_rootSpace hX (C.includeCompact T)
    rw [hv, zero_smul] at he
    change ⁅(C.includeCompact T : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K), X⁆ = 0 at he
    have hi := C.include_eq T
    change (C.includeCompact T : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) =
      signatureAmbientCompactDiagonal E I F K P hθ t at hi
    simpa only [hi] using he
  have hXC : X ∈ Q.C.h := by
    rw [signature_bottomLayer_fullCartan_eq E I F K P hθ D Q C hD]
    exact hZ
  have hα : α.val.IsNonZero := Q.C.h.isNonZero_coe_root α
  have hT : ∃ T : Q.C.h, α.val T ≠ 0 := by
    by_contra! he
    exact hα (funext he)
  obtain ⟨T, hT⟩ := hT
  have he := IsKilling.lie_eq_smul_of_mem_rootSpace hX T
  have hzero := lie_eq_zero_of_mem_abelian_subalgebra Q.C.h T.property hXC
  exact smul_ne_zero hT hX0 (he.symm.trans hzero)

include hθ hD in
theorem signature_bottomLayer_full_positive_iff (α : Q.C.h.root) :
    Q.C.rootBase.IsPos α ↔ 0 < (α.val (C.includeCompact C.positiveElement)).re :=
  C.positive_full α (signature_bottomLayer_root_nonzero E I F K P hθ D Q C hD α)

include hθ hD in
theorem signature_bottomLayer_compact_positiveElement_regular (α : Q.C.h.root) :
    (α.val (C.includeCompact C.positiveElement)).re ≠ 0 :=
  C.regular α (signature_bottomLayer_root_nonzero E I F K P hθ D Q C hD α)

theorem signatureNormalizedFullCartanCoordinateEquiv_include (S : D.h) :
    signatureNormalizedFullCartanCoordinateEquiv E I F K P hθ D Q C hD (C.includeCompact S) =
      (signatureChosenCompactCartanEquiv E I F K P D hθ hD S, 0) := by
  change ((signatureOriginalFullCartanCoordinateEquiv E I F K P hθ D Q C hD (C.includeCompact S)).1,
    Complex.I • (signatureOriginalFullCartanCoordinateEquiv E I F K P hθ D Q C hD (C.includeCompact S)).2) = _
  rw [signatureOriginalFullCartanCoordinateEquiv_include]
  simp only [smul_zero]

end ClassicalFPP.SectionSix
