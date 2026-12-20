import ClassicalFPP.SectionSixRealWeightCoordinates

/-! Extension of real compact weights and comparison with the actual full invariant form. -/

noncomputable section
open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct BigOperators
set_option maxRecDepth 2048
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

theorem fullDualBasis_extension_plane {I J H K : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [AddCommGroup H] [Module ℂ H]
    [AddCommGroup K] [Module ℂ K]
    (q : H ≃ₗ[ℂ] ((I → ℂ) × (J → ℂ))) (qc : K ≃ₗ[ℂ] (I → ℂ)) (p : H →ₗ[ℂ] K)
    (hp : ∀ T, (q T).1 = qc (p T)) (i : I) :
    ((Basis.ofEquivFun qc).dualBasis i).comp p =
      (Basis.ofEquivFun (q.trans (LinearEquiv.sumArrowLequivProdArrow I J ℂ ℂ).symm)).dualBasis (.inl i) := by
  ext T
  simp only [LinearMap.comp_apply, Basis.dualBasis_apply, Basis.ofEquivFun_repr_apply]
  change qc (p T) i = (q T).1 i
  rw [hp]

theorem basis_fixed_of_zero_right_coordinates {I J V : Type*} [Fintype I] [Fintype J]
    [AddCommGroup V] [Module ℂ V] (e : Basis (I ⊕ J) ℂ V) (A : V →ₗ[ℂ] V)
    (hfix : ∀ i, A (e (.inl i)) = e (.inl i)) (x : V)
    (hzero : ∀ j, e.repr x (.inr j) = 0) : A x = x := by
  calc
    A x = A (∑ k, e.repr x k • e k) := congrArg A (e.sum_repr x).symm
    _ = ∑ k, e.repr x k • A (e k) := by rw [map_sum]; simp only [map_smul]
    _ = ∑ k, e.repr x k • e k := by
      apply Finset.sum_congr rfl
      intro k _
      rcases k with i | j
      · rw [hfix]
      · rw [hzero, zero_smul, zero_smul]
    _ = x := e.sum_repr x

section Signature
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

theorem signature_compact_dualBasis_extension_plane (p : I ⊕ K) :
    (signatureChosenCompactDualBasis E I F K P D hθ hD p).comp C.projectCompact =
      signatureOriginalFullCartanDualBasis E I F K P hθ D Q C hD (.inl p) :=
  fullDualBasis_extension_plane (signatureNormalizedFullCartanCoordinateEquiv E I F K P hθ D Q C hD)
    (signatureChosenCompactCartanEquiv E I F K P D hθ hD) C.projectCompact
    (signatureNormalizedFullCartanCoordinateEquiv_first E I F K P hθ D Q C hD) p

theorem signature_full_weight_retraction_of_zero_extra (μ : Module.Dual ℂ Q.C.h)
    (hzero : ∀ z : E × F,
      (signatureOriginalFullCartanDualBasis E I F K P hθ D Q C hD).repr μ (.inr z) = 0) :
    (μ.comp C.includeCompact).comp C.projectCompact = μ := by
  let A := C.projectCompact.dualMap.comp C.includeCompact.dualMap
  apply basis_fixed_of_zero_right_coordinates
    (signatureOriginalFullCartanDualBasis E I F K P hθ D Q C hD) A _ μ hzero
  intro p
  change ((signatureOriginalFullCartanDualBasis E I F K P hθ D Q C hD (.inl p)).comp
    C.includeCompact).comp C.projectCompact = _
  rw [signature_full_dualBasis_restrict_plane E I F K P hθ D Q C hD,
    signature_compact_dualBasis_extension_plane E I F K P hθ D Q C hD]

theorem signature_isRealWeight_compact_basis (p : I ⊕ K) :
    C.IsRealWeight (signatureChosenCompactDualBasis E I F K P D hθ hD p) := by
  apply (signature_isRealWeight_iff_real_coefficients E I F K P hθ D Q C hD _).mpr
  intro k
  simp only [Basis.repr_self, Finsupp.single_apply]
  split_ifs <;> rfl

theorem signature_weightForm_compact_basis_agrees (p q : I ⊕ K) :
    D.weightForm (signatureChosenCompactDualBasis E I F K P D hθ hD p)
        (signatureChosenCompactDualBasis E I F K P D hθ hD q) =
      (C.form.form (signatureOriginalFullCartanDualBasis E I F K P hθ D Q C hD (.inl p))
        (signatureOriginalFullCartanDualBasis E I F K P hθ D Q C hD (.inl q))).re := by
  have he := C.form_agrees
    (signatureChosenCompactDualBasis E I F K P D hθ hD p)
    (signatureChosenCompactDualBasis E I F K P D hθ hD q)
    (signature_isRealWeight_compact_basis E I F K P hθ D Q C hD p)
    (signature_isRealWeight_compact_basis E I F K P hθ D Q C hD q)
  exact he.trans (congrArg Complex.re (congrArg₂
    (fun x y : Module.Dual ℂ Q.C.h ↦ C.form.form x y)
    (signature_compact_dualBasis_extension_plane E I F K P hθ D Q C hD p)
    (signature_compact_dualBasis_extension_plane E I F K P hθ D Q C hD q)))

end Signature

section Parities
variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

include hθ hD in
theorem signature_full_rho_eq_restricted_extension (hε : ε ≤ 1) (hδ : δ ≤ 1) :
    (C.rho (fun _ ↦ True)).comp C.projectCompact = cartanRootHalfSum Q.C.h Q.C.rootBase.IsPos := by
  rw [bottomLayer_rho_all_eq_full_restriction]
  exact signature_full_weight_retraction_of_zero_extra (Fin ε) (Fin a) (Fin δ) (Fin b)
    P hθ D Q C hD _ (signature_original_full_rho_extra_zero P hθ D Q C hD hε hδ)

end Parities
end ClassicalFPP.SectionSix
