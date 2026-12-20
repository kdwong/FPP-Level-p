import ClassicalFPP.SectionFourCentralOrdinaryCompactProjections
import ClassicalFPP.SectionFourCentralOrdinaryFiberPair

/-! The rational factor projections act on the actual ordinary-Levi Lie
factors by the prescribed orthogonal conjugations. -/

noncomputable section

open Matrix LieAlgebra WithConv ClassicalFPP.RationalComodule
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)

local notation "O" => centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "B" => ℂ ⊗[ℝ] O

/-- Complexification of the rational projection onto the specified
orthogonal factors of the actual compact ordinary Levi. -/
def centralOrdinaryCompactComplexProjection (U : Finset (Fin (n - s))) :
    B →ₐc[ℂ] B :=
  Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ)
    (centralOrdinaryCompactProjection s hs U).hom

/-- The complex universal fiber matrix is the scalar extension of the
same real universal fiber matrix. -/
theorem centralOrdinaryComplexFiberCoefficient_real (q : Fin (n - s)) :
    centralOrdinaryComplexFiberCoefficient s hs q =
      centralOriginalOrdinaryCompactPointFiberMatrix s hs B
        (Algebra.TensorProduct.includeRight : O →ₐ[ℝ] B) q := by
  let f : O →ₐ[ℝ] B := Algebra.TensorProduct.includeRight
  let C := (centralRealCartanChange s hs).val
  let Cinv := ((centralRealCartanChange s hs)⁻¹).val
  let M := centralOriginalOrdinaryGenericMatrix s hs
  have hcast (a : ℝ) : algebraMap ℂ B (a : ℂ) = f (algebraMap ℝ O a) := by
    rw [f.commutes]
    exact IsScalarTower.algebraMap_apply ℝ ℂ B a
  have hC : (C.map (algebraMap ℝ ℂ)).map (algebraMap ℂ B) =
      (C.map (algebraMap ℝ O)).map f := by
    ext i j
    exact hcast (C i j)
  have hCinv : (Cinv.map (algebraMap ℝ ℂ)).map (algebraMap ℂ B) =
      (Cinv.map (algebraMap ℝ O)).map f := by
    ext i j
    exact hcast (Cinv i j)
  have hmatrix : (Cinv.map (algebraMap ℝ ℂ)).map (algebraMap ℂ B) *
        centralOriginalOrdinaryComplexGenericMatrix s hs *
        (C.map (algebraMap ℝ ℂ)).map (algebraMap ℂ B) =
      (Cinv.map (algebraMap ℝ O) * M * C.map (algebraMap ℝ O)).map f := by
    rw [Matrix.map_mul, Matrix.map_mul, ← hC, ← hCinv]
    rfl
  let e := (Equiv.sigmaFiberEquiv (centralSplitAxis s hs)).symm
  change Matrix.blockDiag' (Matrix.reindex e e
      ((Cinv.map (algebraMap ℝ ℂ)).map (algebraMap ℂ B) *
        centralOriginalOrdinaryComplexGenericMatrix s hs *
        (C.map (algebraMap ℝ ℂ)).map (algebraMap ℂ B)).toBlocks₁₁) q = _
  rw [hmatrix]
  rfl

/-- The universal compact matrix on a retained fiber is unchanged; on
every complementary fiber the rational projection is the identity matrix. -/
theorem centralOrdinaryCompactComplexProjection_coefficient
    (U : Finset (Fin (n - s))) (q : Fin (n - s)) :
    (centralOrdinaryComplexFiberCoefficient s hs q).map
        (centralOrdinaryCompactComplexProjection s hs U) =
      if q ∈ U then centralOrdinaryComplexFiberCoefficient s hs q else 1 := by
  let f : O →ₐ[ℝ] B := Algebra.TensorProduct.includeRight
  let φ := centralOrdinaryCompactComplexProjection s hs U
  have hcomp : (φ.toAlgHom.restrictScalars ℝ).comp f =
      f.comp (centralOrdinaryCompactProjection s hs U).hom.toAlgHom := by
    ext a
    change φ (1 ⊗ₜ[ℝ] a) = 1 ⊗ₜ[ℝ] (centralOrdinaryCompactProjection s hs U).hom a
    dsimp only [φ, centralOrdinaryCompactComplexProjection]
    rw [Bialgebra.TensorProduct.map_tmul]
    rfl
  have h := centralOrdinaryCompactPointProjection_fiber s hs U B (toConv f) q
  rw [← centralOrdinaryCompactProjection_atPoint] at h
  rw [centralOrdinaryComplexFiberCoefficient_real]
  change (centralOriginalOrdinaryCompactPointFiberMatrix s hs B f q).map
      (φ.toAlgHom.restrictScalars ℝ) =
    if q ∈ U then centralOriginalOrdinaryCompactPointFiberMatrix s hs B f q else 1
  rw [← centralOrdinaryCompactFiberPoints_natural, hcomp]
  exact h

theorem centralOrdinaryCompactComplexProjection_atFiberPoint
    (U : Finset (Fin (n - s))) (K : centralOrdinaryCompactFiberGroups s hs ℂ) :
    (centralOrdinaryCompactComplexFiberPoint s hs K).comp
        (centralOrdinaryCompactComplexProjection s hs U).toAlgHom =
      centralOrdinaryCompactComplexFiberPoint s hs
        (centralOrdinaryCompactFiberMask s hs U ℂ K) := by
  let e := centralOrdinaryCompactFiberPointsMulEquiv s hs ℂ
  have hp : centralOrdinaryCompactPointProjection s hs U ℂ (e.symm K) =
      e.symm (centralOrdinaryCompactFiberMask s hs U ℂ K) := by
    apply e.injective
    rw [centralOrdinaryCompactPointProjection_factors, e.apply_symm_apply,
      e.apply_symm_apply]
  have h := centralOrdinaryCompactProjection_atPoint s hs U ℂ (e.symm K).ofConv
  rw [toConv_ofConv, hp] at h
  have he (L : centralOrdinaryCompactFiberGroups s hs ℂ) :
      centralOrdinaryCompactComplexFiberPoint s hs L =
        AlgHom.liftEquiv ℝ ℂ O ℂ (e.symm L).ofConv := rfl
  rw [he K, he _]
  apply Algebra.TensorProduct.ext_ring
  apply AlgHom.ext
  intro a
  change (AlgHom.liftEquiv ℝ ℂ O ℂ (e.symm K).ofConv)
      (centralOrdinaryCompactComplexProjection s hs U (1 ⊗ₜ[ℝ] a)) =
    (AlgHom.liftEquiv ℝ ℂ O ℂ
      (e.symm (centralOrdinaryCompactFiberMask s hs U ℂ K)).ofConv) (1 ⊗ₜ[ℝ] a)
  rw [centralOrdinaryCompactComplexProjection, Bialgebra.TensorProduct.map_tmul]
  simp only [BialgHom.id_apply, AlgHom.liftEquiv_tmul, one_smul]
  exact congrArg (fun p : O →ₐ[ℝ] ℂ ↦ p a) h

variable {j b : ℕ} (hpos : 0 < s) (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_complexification

/-- Differentiating the actual rational factor projection retains
precisely the corresponding compact Lie components. -/
theorem centralOriginalOrdinaryFiberPair_projection_inclusion
    (U : Finset (Fin (n - s))) (D : AlgebraicGroupLieAlgebra ℂ B)
    (q : Fin (n - s)) :
    (centralOriginalOrdinaryFiberPair s hs hpos μ hμ hlen hform).inclusion
        (coordinateTangentMap (centralOrdinaryCompactComplexProjection s hs U) D) q =
      if q ∈ U then
        (centralOriginalOrdinaryFiberPair s hs hpos μ hμ hlen hform).inclusion D q
      else 0 := by
  rw [centralOriginalOrdinaryFiberPair_inclusion,
    coordinateTangentMap_functional]
  have hmap : (centralOrdinaryComplexFiberCoefficient s hs q).map
        ((tangentFunctional B D).comp
          (centralOrdinaryCompactComplexProjection s hs U).toCoalgHom.toLinearMap) =
      ((centralOrdinaryComplexFiberCoefficient s hs q).map
        (centralOrdinaryCompactComplexProjection s hs U)).map (tangentFunctional B D) := rfl
  rw [hmap, centralOrdinaryCompactComplexProjection_coefficient]
  by_cases hq : q ∈ U
  · simp only [hq, if_true]
    exact (centralOriginalOrdinaryFiberPair_inclusion s hs hpos μ hμ hlen hform D q).symm
  · simp only [hq, if_false]
    have h1 : tangentFunctional B D 1 = 0 := by
      change Coalgebra.counit (R := ℂ) (D.val 1) = 0
      rw [D.val.map_one_eq_zero, map_zero]
    ext i j
    by_cases hij : i = j
    · subst j
      simpa using h1
    · simp [Matrix.one_apply, hij]

/-- A projected compact point conjugates precisely the retained Lie
factors and fixes all complementary factors. -/
theorem centralOriginalOrdinaryFiberPair_projection_adjoint
    (U : Finset (Fin (n - s))) (K : centralOrdinaryCompactFiberGroups s hs ℂ)
    (F : centralOrdinaryFiberLieAlgebras s hs) :
    atPoint ((centralOrdinaryCompactComplexFiberPoint s hs K).comp
        (centralOrdinaryCompactComplexProjection s hs U).toAlgHom)
      (centralOriginalOrdinaryFiberPair s hs hpos μ hμ hlen hform).adjoint F =
      fun q ↦ if q ∈ U then (K q).val * F q * (K q).val.transpose else F q := by
  rw [centralOrdinaryCompactComplexProjection_atFiberPoint,
    centralOriginalOrdinaryFiberPair_adjoint]
  funext q
  by_cases hq : q ∈ U <;>
    simp [centralOrdinaryCompactFiberMask, hq]

end ClassicalFPP.SectionFour
