import ClassicalFPP.SectionSevenNoncompactWeights

/-! Evaluation of compact coroots by the trace pairing on the two
orthogonal blocks. The argument also covers a reducible root system
of type D₂ and a central orthogonal plane. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2500
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven
attribute [local instance 100] LieRing.ofAssociativeRing

variable (E I F K : Type) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)]
  [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)]
  (P : CartanPair A₀ (SignatureRealLieAlgebra E I F K)) (D : CompactWeightData P)
  (hθ : P.theta = signatureRealCartan E I F K)
  (hD : D.h = signatureStandardCompactCartan E I F K P)

local notation "J" => OrthogonalCompactIndex E I F K
local notation "opp" => orthogonalCompactOpposite E I F K
local notation "opinv" => orthogonalCompactOpposite_involutive E I F K
local notation "color" => orthogonalRowColor E I F K
local notation "𝔤" => ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K
local notation "Φ" => signaturePairedComplexificationEquiv E I F K
local notation "ψ" => signatureCompactLieHom E I F K P
local notation "coords" => signatureChosenCompactCartanEquiv E I F K P D hθ hD
local notation "e₀" => signatureChosenCompactDualBasis E I F K P D hθ hD
local notation "wt" => signatureChosenCompactWeight E I F K P D hθ hD

theorem trace_commutator {n : Type} [Fintype n] (T X Y : Matrix n n ℂ) (a : ℂ)
    (h : ⁅T,X⁆ = a • X) : (T * ⁅X,Y⁆).trace = a * (X * Y).trace := by
  calc
    _ = (⁅T,X⁆ * Y).trace := by
      simp only [Ring.lie_def, mul_sub, sub_mul, trace_sub, ← Matrix.mul_assoc]
      rw [trace_mul_cycle T Y X]
    _ = _ := by rw [h, smul_mul_assoc, trace_smul, smul_eq_mul]

omit [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)]
  [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)] in
theorem trace_signature_diagonal (x y : I ⊕ K → ℂ) :
    ((diagonal (signatureCartanDiagonalCoordinate x) : Matrix J J ℂ) *
      diagonal (signatureCartanDiagonalCoordinate y)).trace = 2 * ∑ j, x j * y j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Matrix.diagonal_apply_eq,
    Fintype.sum_sum_type, signatureCartanDiagonalCoordinate, signatureCartanWeight,
    compactRowCartanWeight, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero,
    zero_add, neg_mul_neg]
  ring

theorem compact_diagonal_trace (T U : D.h) :
    ((ψ T.val).val * (ψ U.val).val).trace = 2 * ∑ j, coords T j * coords U j := by
  rw [signature_paired_diagonal E I F K P D hθ hD T,
    signature_paired_diagonal E I F K P D hθ hD U]
  exact trace_signature_diagonal E I F K (coords T) (coords U)

theorem trace_root_bracket {g ι : Type} [LieRing g] [LieAlgebra ℂ g] [Fintype ι]
    (f : g →ₗ⁅ℂ⁆ Matrix ι ι ℂ) (T X Y H : g) (a : ℂ)
    (hv : ⁅T,X⁆ = a • X) (hy : ⁅X,Y⁆ = H) :
    (f T * f H).trace = a * (f X * f Y).trace := by
  rw [← hy,f.map_lie]
  exact trace_commutator _ _ _ _ (by rw [← f.map_lie, hv, map_smul])

theorem trace_coordinates {U ι : Type} [AddCommGroup U] [Module ℂ U] [Fintype ι]
    [DecidableEq ι] (b : U ≃ₗ[ℂ] (ι → ℂ)) (Y : U) (α : Module.Dual ℂ U)
    (c : ℂ) (hc : ∀ T, 2 * ∑ j, b T j * b Y j = α T * c) :
    ∃ d : ℂ, ∀ j, (Module.Basis.ofEquivFun b).dualBasis j Y =
      d * (Module.Basis.ofEquivFun b).dualBasis.repr α j := by
  refine ⟨c / 2,fun j ↦ ?_⟩
  let B := Module.Basis.ofEquivFun b
  have ht (i : ι) : b (B j) i = if j = i then 1 else 0 := by
    have h : B.repr (B j) i = if j = i then 1 else 0 := by
      rw [Module.Basis.repr_self, Finsupp.single_apply]
    simpa only [B, Module.Basis.ofEquivFun_repr_apply] using h
  have hh := hc (B j)
  simp only [ht, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at hh
  rw [Module.Basis.dualBasis_apply,Module.Basis.ofEquivFun_repr_apply,Module.Basis.dualBasis_repr]
  change b Y j = c / 2 * α (B j)
  linear_combination hh / 2

include hθ hD in
theorem compact_trace_proportional (α : D.h.root) :
    ∃ c : ℂ, ∀ T : D.h,
      ((ψ T.val).val * (ψ (D.coroot α).val).val).trace = α.1 T * c := by
  obtain ⟨X,Y,hxy⟩ := D.coroot_bracket α
  let f : P.k →ₗ[ℂ] Matrix J J ℂ :=
    (skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (opp))).incl.toLinearMap.comp
      (ψ).toLinearMap
  have hf : Function.Injective f := fun x y he ↦
    signatureCompactLieHom_injective E I F K P (Subtype.ext he)
  let w : J → Module.Dual ℂ D.h :=
    signatureCartanWeight (fun i ↦ wt (.inl i)) (fun k ↦ wt (.inr k))
  have hb : ∀ (T : D.h) (x : P.k) i j, f ⁅T,x⁆ i j = (w i T - w j T) * f x i j :=
    fun T x i j ↦ pairedCartan_bracket_entry D.h (opp) (ψ) w
      (signatureChosenCompactWeight_diagonal E I F K P D hθ hD) T x i j
  refine ⟨(f X.val * f Y.val).trace,fun T ↦ ?_⟩
  have he : ⁅T.val,X.val⁆ = α.1 T • X.val :=
    matrix_genWeight_lie_eq_smul f hf w hb α.1 X.val X.property T
  let ρ := (skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (opp))).incl.comp (ψ)
  exact trace_root_bracket ρ _ _ _ _ _ he hxy

theorem compact_coroot_proportional (α : D.h.root) :
    ∃ c : ℂ, ∀ j, e₀ j (D.coroot α) = c * (e₀).repr α.1.toLinear j := by
  obtain ⟨c,hc⟩ := compact_trace_proportional E I F K P D hθ hD α
  exact trace_coordinates (coords) (D.coroot α) α.1.toLinear c
    (fun T ↦ (compact_diagonal_trace E I F K P D hθ hD T (D.coroot α)).symm.trans (hc T))

end ClassicalFPP.SectionSeven
