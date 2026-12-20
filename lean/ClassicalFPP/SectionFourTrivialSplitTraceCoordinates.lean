import ClassicalFPP.SectionFourTrivialModularTrace
import ClassicalFPP.SectionFourOriginalCompactRealConjugation
import ClassicalFPP.SectionFourCompactTangentRange
import ClassicalFPP.ComplexPointHom
import ClassicalFPP.RealPointHermitianAlgebraic

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

private def complexifyRealFunctional {U : Type*} [AddCommGroup U] [Module ℝ U]
    (f : U →ₗ[ℝ] ℝ) : ℂ ⊗[ℝ] U →ₗ[ℂ] ℂ :=
  TensorProduct.AlgebraTensorModule.lift
    ((LinearMap.lsmul ℂ (U →ₗ[ℝ] ℂ)).flip ((Algebra.ofId ℝ ℂ).toLinearMap.comp f))

@[simp] private theorem complexifyRealFunctional_tmul {U : Type*} [AddCommGroup U] [Module ℝ U]
    (f : U →ₗ[ℝ] ℝ) (z : ℂ) (u : U) :
    complexifyRealFunctional f (z ⊗ₜ[ℝ] u) = z * (f u : ℂ) := by
  simp [complexifyRealFunctional, smul_eq_mul]

variable {n : ℕ}

local notation "G" => LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "g" => ℂ ⊗[ℝ] G
local notation "P" => originalSymplecticCartanPair n
local notation "A" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n
local notation "γ" => originalSymplecticPairConjugation n

/-- Real parabolic and compact projections, with the trace identity
written in the original complexified pair. The compact directions are
real tangent vectors of its algebraic compact group. -/
theorem exists_lemma47Split_traceCoordinates (d : Fin n → ℝ) :
    let q := lemma47SplitParabolicMatrixLie (S := ℝ) d
    ∃ (m : ℕ) (D : Fin m → AlgebraicGroupLieAlgebra ℂ A)
      (r : G →ₗ[ℝ] q) (a : g →ₗ[ℂ] g) (c : Fin m → g →ₗ[ℂ] ℂ) (tr : g →ₗ[ℂ] ℂ),
      (∀ i, (γ).coordinate.functional (tangentFunctional A (D i)) = tangentFunctional A (D i)) ∧
      (∀ Z : G, a ((1 : ℂ) ⊗ₜ[ℝ] Z) = (lemma47SplitRealParabolicTangent d (r Z)).val) ∧
      (∀ i (Z : G), conj (c i ((1 : ℂ) ⊗ₜ[ℝ] Z)) = c i ((1 : ℂ) ⊗ₜ[ℝ] Z)) ∧
      (∀ Z : G, tr ((1 : ℂ) ⊗ₜ[ℝ] Z) = (LinearMap.trace ℝ q (LieAlgebra.ad ℝ q (r Z)) : ℂ)) ∧
      (∀ X, X = a X + ∑ i, c i X • (P).inclusion (D i)) ∧
      ∀ X, ∑ i, c i ⁅(P).inclusion (D i), X⁆ = tr X := by
  intro q
  let K := (P).kReal
  let i := (P).kReal.incl
  have hfix (X : K) : (P).theta (i X) = i X :=
    (mem_fixedLieSubalgebra (P).theta _).mp X.property
  have hspan : q.toSubmodule ⊔ i.toLinearMap.range = ⊤ := by
    apply top_unique
    intro X _
    obtain ⟨Y, Z, hY, hZ, hXZ⟩ := lemma47_real_parabolic_compact_tangent_span d X
    have hK : Z ∈ K := by
      apply (mem_fixedLieSubalgebra (P).theta Z).mpr
      apply Subtype.ext
      change -Z.val.transpose = Z.val
      rw [hZ, neg_neg]
    exact Submodule.mem_sup.mpr ⟨Y, hY, i ⟨Z, hK⟩, ⟨⟨Z, hK⟩, rfl⟩, hXZ⟩
  obtain ⟨hGtr, hKtr, b, hs, hb, hinv⟩ :=
    exists_cartanFixed_invariant_form_and_adjoint_traces (P).theta (P).isCartan i Subtype.val_injective hfix
  let C := (q.comap i).toSubmodule
  let W := b.orthogonal C
  obtain ⟨rP, rW, rC, sW, hG, hK, hP, hW, hC⟩ :=
    exists_parabolicCompactSplittings_of_invariant_form q i Subtype.val_injective hspan b hs hb hinv
  let m := Module.finrank ℝ W
  let e := Module.finBasis ℝ W
  let j := i.toLinearMap.comp W.subtype
  let J (l : Fin m) : G := j (e l)
  have hJ (l : Fin m) : (P).theta (J l) = J l := hfix (e l).val
  let u (l : Fin m) : (P).k := ⟨(1 : ℂ) ⊗ₜ[ℝ] J l, by
    refine ⟨(1 : ℂ) ⊗ₜ[ℝ] ((e l).val : K), ?_⟩
    rfl⟩
  let D (l : Fin m) := originalCompactTangentEquiv n (u l)
  have hD (l : Fin m) : (P).inclusion (D l) = (1 : ℂ) ⊗ₜ[ℝ] J l :=
    originalCompactTangentEquiv_inclusion n (u l)
  have hreal (l : Fin m) : (γ).coordinate.functional (tangentFunctional A (D l)) =
      tangentFunctional A (D l) := by
    rw [(γ).coordinate.functional_tangent]
    congr 1
    apply (P).injective_inclusion
    rw [← (γ).inclusion, hD]
    change complexificationConjugation G ((1 : ℂ) ⊗ₜ[ℝ] J l) = _
    rw [complexificationConjugation_tmul, map_one]
  let a := ((q.incl.toLinearMap).comp rP).baseChange ℂ
  let c (l : Fin m) := complexifyRealFunctional ((e.coord l).comp rW)
  let tr := complexifyRealFunctional ((LinearMap.trace ℝ q).comp
    ((LieAlgebra.ad ℝ q).toLinearMap.comp rP))
  refine ⟨m, D, rP, a, c, tr, hreal, ?_, ?_, ?_, ?_, ?_⟩
  · intro Z
    exact LinearMap.baseChange_tmul _ _ _
  · intro l Z
    simp only [c, complexifyRealFunctional_tmul, one_mul, Complex.conj_ofReal]
  · intro Z
    simp only [tr, complexifyRealFunctional_tmul, one_mul, LinearMap.comp_apply,
      LieHom.coe_toLinearMap]
  · intro X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add X Y hX hY =>
      simp only [map_add, add_smul, Finset.sum_add_distrib]
      exact (congrArg₂ (· + ·) hX hY).trans (add_add_add_comm _ _ _ _)
    | tmul z Z =>
      have h := DFunLike.congr_fun hG Z
      change ((rP Z : q) : G) + j (rW Z) = Z at h
      have hrepr := congrArg j (e.sum_repr (rW Z))
      have hZ : (rP Z : G) + ∑ l, (e.coord l (rW Z)) • J l = Z := by
        simpa only [map_sum, map_smul, Module.Basis.coord_apply, J] using
          ((congrArg ((rP Z : G) + ·) hrepr).trans h)
      have hu := congrArg (fun Z₀ : G ↦ z ⊗ₜ[ℝ] Z₀) hZ
      simpa [a, c, LinearMap.baseChange_tmul, TensorProduct.tmul_add, TensorProduct.tmul_sum,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul', hD, smul_eq_mul, mul_one, mul_comm z] using hu.symm
  · intro X
    let b (l : Fin m) : g →ₗ[ℂ] ℂ :=
      (c l).comp ((LieAlgebra.ad ℂ g) ((P).inclusion (D l)))
    change ∑ l, b l X = tr X
    induction X using TensorProduct.induction_on with
    | zero => simp only [map_zero, Finset.sum_const_zero]
    | add X Y hX hY => simp only [map_add, Finset.sum_add_distrib, hX, hY]
    | tmul z Z =>
      have h := DFunLike.congr_fun hG Z
      change (rP Z : G) + i (W.subtype (rW Z)) = Z at h
      have htrace := neg_trace_adjoint_parabolicComplement q i C.subtype W.subtype
        rP rW rC sW hG hK hP hW hGtr hKtr hC (rP Z) (rW Z)
      rw [h] at htrace
      have ht := (sum_parabolicComplement_bracket_coeff_eq_neg_trace e j rW Z).trans
        htrace
      have ht' := congrArg (fun v : ℝ ↦ z * (v : ℂ)) ht
      simpa [b, tr, c, hD, J, Module.Basis.coord_apply, LieAlgebra.ExtendScalars.bracket_tmul,
        Finset.mul_sum, mul_comm] using ht'

/-- The adjoint action at a real compact point preserves the real
symplectic Lie algebra inside its complexification. -/
theorem originalCompact_adjoint_real_tmul
    (k : WithConv (compactSymplecticCoordinateAlgebra n →ₐ[ℝ] ℝ)) (Z : G) :
    ∃ Z' : G,
      atPoint ((complexPointHom (compactSymplecticCoordinateAlgebra n) k)).ofConv
        (P).adjoint ((1 : ℂ) ⊗ₜ[ℝ] Z) = (1 : ℂ) ⊗ₜ[ℝ] Z' := by
  let p := complexPointHom (compactSymplecticCoordinateAlgebra n) k
  let W := atPoint p.ofConv (P).adjoint ((1 : ℂ) ⊗ₜ[ℝ] Z)
  have hp : (γ).coordinate.point p = p := complexificationConjugation_fixed_realPoint k.ofConv
  have hZ : (γ).lie ((1 : ℂ) ⊗ₜ[ℝ] Z) = (1 : ℂ) ⊗ₜ[ℝ] Z := by
    change complexificationConjugation G ((1 : ℂ) ⊗ₜ[ℝ] Z) = _
    rw [complexificationConjugation_tmul, map_one]
  have hW : complexificationConjugation G W = W := by
    change (γ).lie W = W
    rw [show W = atPoint p.ofConv (P).adjoint ((1 : ℂ) ⊗ₜ[ℝ] Z) from rfl,
      (γ).adjoint, hp, hZ]
  have hIm (X : g) :
      complexificationPart Complex.imLm (complexificationConjugation G X) =
        -complexificationPart Complex.imLm X := by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add X Y hX hY => simp only [map_add, hX, hY, neg_add]
    | tmul c X =>
      rw [complexificationConjugation_tmul, complexificationPart_tmul, complexificationPart_tmul]
      change (-c.im) • X = -(c.im • X)
      rw [neg_smul]
  have hz := hIm W
  rw [hW] at hz
  have ht : (2 : ℝ) • complexificationPart Complex.imLm W = 0 := by
    rw [two_smul]
    exact (congrArg (· + complexificationPart Complex.imLm W) hz).trans (neg_add_cancel _)
  refine ⟨complexificationPart Complex.reLm W, ?_⟩
  change W = _
  calc
    W = _ := complexification_eq_parts W
    _ = _ := by
      rw [(smul_eq_zero.mp ht).resolve_left (by norm_num), TensorProduct.tmul_zero, add_zero]

end ClassicalFPP.SectionFour
