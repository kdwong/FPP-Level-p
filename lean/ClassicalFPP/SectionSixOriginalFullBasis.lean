import ClassicalFPP.SectionSixOriginalFullCoordinates

/-! A normalized full-Cartan basis and the actual zero extension of compact weights. -/

noncomputable section
open Matrix LieAlgebra LieModule Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

def imaginaryScalarEquiv (V : Type*) [AddCommGroup V] [Module ℂ V] : V ≃ₗ[ℂ] V where
  toFun x := Complex.I • x
  invFun x := (-Complex.I) • x
  left_inv x := by simp only [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  right_inv x := by simp only [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  map_add' x y := smul_add Complex.I x y
  map_smul' z x := smul_comm Complex.I z x

theorem sumArrow_single_left {I J : Type*} [DecidableEq I] [DecidableEq J] (i : I) :
    LinearEquiv.sumArrowLequivProdArrow I J ℂ ℂ (Pi.single (.inl i) 1) = (Pi.single i 1, 0) := by
  apply Prod.ext <;> ext j <;> simp [Pi.single_apply]

theorem sumArrow_single_right {I J : Type*} [DecidableEq I] [DecidableEq J] (j : J) :
    LinearEquiv.sumArrowLequivProdArrow I J ℂ ℂ (Pi.single (.inr j) 1) = (0, Pi.single j 1) := by
  apply Prod.ext <;> ext i <;> simp [Pi.single_apply]

theorem fullDualBasis_zero_extension {I J H K : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [AddCommGroup H] [Module ℂ H]
    [AddCommGroup K] [Module ℂ K]
    (q : H ≃ₗ[ℂ] ((I → ℂ) × (J → ℂ))) (qc : K ≃ₗ[ℂ] (I → ℂ)) (p : H →ₗ[ℂ] K)
    (hp : ∀ t u, p (q.symm (t, u)) = qc.symm t) (μ : Module.Dual ℂ K) :
    let b := (Basis.ofEquivFun (q.trans (LinearEquiv.sumArrowLequivProdArrow I J ℂ ℂ).symm)).dualBasis
    let c := (Basis.ofEquivFun qc).dualBasis
    (∀ i, b.repr (μ.comp p) (.inl i) = c.repr μ i) ∧
      (∀ j, b.repr (μ.comp p) (.inr j) = 0) := by
  constructor
  · intro i
    simp only [Basis.dualBasis_repr, Basis.coe_ofEquivFun, LinearMap.comp_apply]
    change μ (p (q.symm (LinearEquiv.sumArrowLequivProdArrow I J ℂ ℂ (Pi.single (.inl i) 1)))) =
      μ (qc.symm (Pi.single i 1))
    rw [sumArrow_single_left, hp]
  · intro j
    simp only [Basis.dualBasis_repr, Basis.coe_ofEquivFun, LinearMap.comp_apply]
    change μ (p (q.symm (LinearEquiv.sumArrowLequivProdArrow I J ℂ ℂ (Pi.single (.inr j) 1)))) = 0
    rw [sumArrow_single_right, hp, map_zero, map_zero]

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

def signatureNormalizedFullCartanCoordinateEquiv :
    Q.C.h ≃ₗ[ℂ] ((I ⊕ K → ℂ) × (E × F → ℂ)) :=
  (signatureOriginalFullCartanCoordinateEquiv E I F K P hθ D Q C hD).trans
    ((LinearEquiv.refl ℂ (I ⊕ K → ℂ)).prodCongr (imaginaryScalarEquiv (E × F → ℂ)))

theorem signatureNormalizedFullCartanCoordinateEquiv_first (T : Q.C.h) :
    (signatureNormalizedFullCartanCoordinateEquiv E I F K P hθ D Q C hD T).1 =
      signatureChosenCompactCartanEquiv E I F K P D hθ hD (C.projectCompact T) :=
  signatureOriginalFullCartanCoordinateEquiv_first E I F K P hθ D Q C hD T

theorem signatureNormalizedFullCartanCoordinateEquiv_project (t : I ⊕ K → ℂ) (u : E × F → ℂ) :
    C.projectCompact ((signatureNormalizedFullCartanCoordinateEquiv E I F K P hθ D Q C hD).symm (t, u)) =
      (signatureChosenCompactCartanEquiv E I F K P D hθ hD).symm t := by
  apply (signatureChosenCompactCartanEquiv E I F K P D hθ hD).injective
  rw [← signatureNormalizedFullCartanCoordinateEquiv_first E I F K P hθ D Q C hD,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

def signatureOriginalFullFunctionEquiv : Q.C.h ≃ₗ[ℂ] ((I ⊕ K) ⊕ (E × F) → ℂ) :=
  (signatureNormalizedFullCartanCoordinateEquiv E I F K P hθ D Q C hD).trans
    (LinearEquiv.sumArrowLequivProdArrow (I ⊕ K) (E × F) ℂ ℂ).symm

def signatureOriginalFullCartanBasis : Basis ((I ⊕ K) ⊕ (E × F)) ℂ Q.C.h :=
  Basis.ofEquivFun (signatureOriginalFullFunctionEquiv E I F K P hθ D Q C hD)

def signatureOriginalFullCartanDualBasis : Basis ((I ⊕ K) ⊕ (E × F)) ℂ (Module.Dual ℂ Q.C.h) :=
  (signatureOriginalFullCartanBasis E I F K P hθ D Q C hD).dualBasis

theorem signatureOriginalFullFunctionEquiv_plane (T : Q.C.h) (p : I ⊕ K) :
    signatureOriginalFullFunctionEquiv E I F K P hθ D Q C hD T (.inl p) =
      signaturePlaneCoordinates E I F K (signaturePairedComplexificationEquiv E I F K T.val).val p := rfl

theorem signatureOriginalFullFunctionEquiv_unpaired (T : Q.C.h) (z : E × F) :
    signatureOriginalFullFunctionEquiv E I F K P hθ D Q C hD T (.inr z) =
      Complex.I * signatureUnpairedCoordinates E I F K
        (signaturePairedComplexificationEquiv E I F K T.val).val z := rfl

theorem signature_original_full_weight_extension_coordinates (μ : Module.Dual ℂ D.h) :
    (∀ p, (signatureOriginalFullCartanDualBasis E I F K P hθ D Q C hD).repr
      (μ.comp C.projectCompact) (.inl p) =
        (signatureChosenCompactDualBasis E I F K P D hθ hD).repr μ p) ∧
    (∀ z, (signatureOriginalFullCartanDualBasis E I F K P hθ D Q C hD).repr
      (μ.comp C.projectCompact) (.inr z) = 0) := by
  exact fullDualBasis_zero_extension (signatureNormalizedFullCartanCoordinateEquiv E I F K P hθ D Q C hD)
    (signatureChosenCompactCartanEquiv E I F K P D hθ hD) C.projectCompact
    (signatureNormalizedFullCartanCoordinateEquiv_project E I F K P hθ D Q C hD) μ

include C hθ hD in
theorem signature_original_fullCartan_finrank :
    Module.finrank ℂ Q.C.h = Fintype.card I + Fintype.card K + Fintype.card E * Fintype.card F := by
  rw [(signatureOriginalFullCartanCoordinateEquiv E I F K P hθ D Q C hD).finrank_eq]
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Fintype.card_sum, Fintype.card_prod]

end ClassicalFPP.SectionSix
