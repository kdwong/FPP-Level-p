import ClassicalFPP.SectionEightCoordinates

/-! Compact roots and their coroots for the quaternionic orthogonal pair. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix ClassicalFPP.SectionSeven
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2400
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {n : ℕ}

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "J" => Fin n ⊕ Fin n
namespace StarCoordinates
variable (C : StarCoordinates D n)
local notation "opp" => opposite (n := n)
local notation "color" => side (n := n)
local notation "L" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (opp))

theorem diagonal_trace (T U : D.h) :
    ((C.compact T.val).val * (C.compact U.val).val).trace = 2 * ∑ i, C.coords T i * C.coords U i := by
  change ((C.phi ((T : P.k) : 𝔤)).val * (C.phi ((U : P.k) : 𝔤)).val).trace = _
  rw [C.diag,C.diag]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.diagonal_mul,Matrix.diagonal_apply_eq,
    Fintype.sum_sum_type,diagonalEntries,Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,neg_mul_neg,two_mul]

theorem trace_proportional (α : D.h.root) :
    ∃ c : ℂ, ∀ T : D.h,
      ((C.compact T.val).val * (C.compact (D.coroot α).val).val).trace = α.1 T * c := by
  obtain ⟨X,Y,hxy⟩ := D.coroot_bracket α
  let f : P.k →ₗ[ℂ] Matrix J J ℂ := (L).incl.toLinearMap.comp C.compact.toLinearMap
  have hf : Function.Injective f := fun x y h ↦ C.compact_injective (Subtype.ext h)
  have hb : ∀ (T : D.h) (x : P.k) i j, f ⁅T,x⁆ i j = (C.weights i T - C.weights j T) * f x i j :=
    fun T x i j ↦ pairedCartan_bracket_entry D.h (opp) C.compact C.weights C.compact_diagonal T x i j
  refine ⟨(f X.val * f Y.val).trace,fun T ↦ ?_⟩
  have he : ⁅T.val,X.val⁆ = α.1 T • X.val :=
    matrix_genWeight_lie_eq_smul f hf C.weights hb α.1 X.val X.property T
  exact trace_root_bracket ((L).incl.comp C.compact) _ _ _ _ _ he hxy

theorem proportional (α : D.h.root) :
    ∃ c : ℂ, ∀ j, C.basis j (D.coroot α) = c * C.basis.repr α.1.toLinear j := by
  obtain ⟨c,hc⟩ := C.trace_proportional α
  exact trace_coordinates C.coords (D.coroot α) α.1.toLinear c
    (fun T ↦ (C.diagonal_trace T (D.coroot α)).symm.trans (hc T))

/-- The coroot of a compact coordinate difference. -/
theorem coroot_of_difference (α : D.h.root) {i j : Fin n} (hij : i ≠ j)
    (he : α.1.toLinear = C.basis i - C.basis j) :
    ∀ k, C.basis k (D.coroot α) =
      (if i = k then 1 else 0) - (if j = k then 1 else 0) := by
  obtain ⟨c,hc⟩ := C.proportional α
  have hn : (α.1 : Module.Dual ℂ D.h) (D.coroot α) = 2 := D.coroot_normalized α
  rw [he,LinearMap.sub_apply,hc,hc,he] at hn
  simp only [map_sub,Module.Basis.repr_self,Finsupp.sub_apply,Finsupp.single_apply,
    hij,hij.symm,↓reduceIte] at hn
  have h1 : c = 1 := by linear_combination hn / 2
  intro k
  rw [hc,h1,one_mul,he,map_sub,Finsupp.sub_apply,Module.Basis.repr_self,Module.Basis.repr_self,
    Finsupp.single_apply,Finsupp.single_apply]

/-- The positive compact coroot is a diagonal difference with entries 1 and -1. -/
theorem positive_coroot (α : D.h.root) (ha : 0 < (α.1 D.positiveElement).re) :
    ∃ i j : Fin n, i < j ∧ ∀ k, C.basis k (D.coroot α) =
      (if i = k then 1 else 0) - (if j = k then 1 else 0) := by
  obtain ⟨i,j,hij,he⟩ := C.positive_root α ha
  exact ⟨i,j,hij,C.coroot_of_difference α hij.ne he⟩

end StarCoordinates
end ClassicalFPP.SectionEight
