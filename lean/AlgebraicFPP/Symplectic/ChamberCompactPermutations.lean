import ClassicalFPP.SectionFiveQuaternionicDefiningIrreducible
import ClassicalFPP.SectionFiveQuaternionicBlockDefiningType
import ClassicalFPP.SectionFiveQuaternionicCompactDiagonalWeights
import ClassicalFPP.SectionFiveExchangeOriginalCompact
import ClassicalFPP.SectionFiveQuaternionicIndependentProductHom
import ClassicalFPP.RationalCompactGKModule
import ClassicalFPP.SymplecticSignInnerConjugation

/-! Compact permutation and quarter-turn covariance on the quaternionic defining modules. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped TensorProduct BigOperators Quaternion DirectSum Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option maxRecDepth 4000
set_option maxHeartbeats 980000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive.Chamber
attribute [local instance 100] LieRing.ofAssociativeRing

theorem hNativePermutationValue {r : ℕ} (e : Equiv.Perm (Fin r))
    (v : PiLp 2 (fun _ : Fin r ↦ ℍ)) (j : Fin r) :
    endQuaternionComplexDefiningRepresentation (endQuaternionPermutation e, 1) v j =
      v (e.symm j) := by
  simp [endQuaternionComplexDefiningRepresentation, endQuaternionComplexDefiningAction,
    endQuaternionPermutation, Equiv.piCongrLeft']

theorem hNativePermutationMatrix {r : ℕ} (e : Equiv.Perm (Fin r))
    (z : Fin r ⊕ Fin r → ℂ) (j : Fin r ⊕ Fin r) :
    (endQuaternionMatrix r (endQuaternionPermutation e)).mulVec z j =
      z ((Equiv.sumCongr e.symm e.symm) j) := by
  rw [endQuaternionMatrix_mulVec]
  cases j with
  | inl j =>
    rw [endQuaternionCoordinates_inl, hNativePermutationValue]
    exact congrFun ((endQuaternionCoordinates r).apply_symm_apply z) (.inl (e.symm j))
  | inr j =>
    rw [endQuaternionCoordinates_inr, hNativePermutationValue]
    exact congrFun ((endQuaternionCoordinates r).apply_symm_apply z) (.inr (e.symm j))

theorem hNativePermutationEntry {r : ℕ} (e : Equiv.Perm (Fin r))
    (u v : Fin r ⊕ Fin r) :
    endQuaternionMatrix r (endQuaternionPermutation e) u v =
      (Pi.single v (1 : ℂ) : Fin r ⊕ Fin r → ℂ) ((Equiv.sumCongr e.symm e.symm) u) := by
  simpa only [Matrix.mulVec_single_one, Matrix.col, Matrix.transpose_apply] using
    hNativePermutationMatrix e (Pi.single v (1 : ℂ)) u

theorem hCompactMatrixCovariance {r : ℕ} {V : Type}
    [AddCommGroup V] [Module ℂ V]
    (c : RationalRepresentation (quaternionicCompactCoordinateAlgebra r) V)
    (G : Matrix.symplecticGroup (Fin r) ℂ) (X Y : LieAlgebra.Symplectic.sp (Fin r) ℂ)
    (hY : ∀ u, Y.val.mulVec (G.val.mulVec u) = G.val.mulVec (X.val.mulVec u)) (v : V) :
    quaternionicCompactMatrixAction r c Y (quaternionicCompactSymplecticRepresentation r c G v) =
      quaternionicCompactSymplecticRepresentation r c G (quaternionicCompactMatrixAction r c X v) := by
  let E := quaternionicCompactDefiningLieEquiv r
  let q := WithConv.toConv (quaternionicCompactComplexEval r G)
  let D := E.symm X
  have hsurj : Function.Surjective G.val.mulVec := by
    intro u
    refine ⟨(G⁻¹).val.mulVec u, ?_⟩
    have hi : G.val * (G⁻¹).val = 1 :=
      congrArg Subtype.val (mul_inv_cancel G)
    rw [Matrix.mulVec_mulVec, hi, Matrix.one_mulVec]
  have hmatrix : E (conjugateTangent q D) = Y := by
    letI := quaternionicCompactBlockDefining r
    have hpoint (u : Fin r ⊕ Fin r → ℂ) :
        atPoint q.ofConv (quaternionicCompactBlockDefining r) u =
          G.val.mulVec u := by
      rw [quaternionicCompactBlockDefining_atPoint,
        quaternionicCompactComplexEval_matrix]
    have hlie (Z : AlgebraicGroupLieAlgebra ℂ
        (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra r))
        (u : Fin r ⊕ Fin r → ℂ) :
        lieAction (Fin r ⊕ Fin r → ℂ) Z u = (E Z).val.mulVec u :=
      quaternionicCompactBlockDefining_symplecticAction r Z u
    have hcov (u : Fin r ⊕ Fin r → ℂ) :
        (E (conjugateTangent q D)).val.mulVec (G.val.mulVec u) =
          G.val.mulVec (X.val.mulVec u) := by
      have h := lieAction_conjugate_atPoint
        (quaternionicCompactBlockDefining r) q D u
      rw [hpoint, hlie, hlie, hpoint] at h
      simpa only [D, E.apply_symm_apply] using h
    have hall (u : Fin r ⊕ Fin r → ℂ) :
        (E (conjugateTangent q D)).val.mulVec u = Y.val.mulVec u := by
      obtain ⟨z, rfl⟩ := hsurj u
      exact (hcov z).trans (hY z).symm
    apply Subtype.ext
    ext i j
    simpa only [Matrix.mulVec_single_one, Matrix.col, Matrix.transpose_apply] using
      congrFun (hall (Pi.single j (1 : ℂ))) i
  have htangent : conjugateTangent q D = E.symm Y := by
    apply E.injective
    exact hmatrix.trans (E.apply_symm_apply Y).symm
  letI := c
  have h := lieAction_conjugate_atPoint c q D v
  rw [htangent] at h
  change quaternionicCompactMatrixAction r c Y (atPoint q.ofConv c v) =
    atPoint q.ofConv c (quaternionicCompactMatrixAction r c X v) at h
  simpa only [quaternionicCompactSymplecticRepresentation_apply] using h

theorem hNativePermutationCovariance {r : ℕ} {V : Type}
    [AddCommGroup V] [Module ℂ V]
    (c : RationalRepresentation (quaternionicCompactCoordinateAlgebra r) V)
    (e : Equiv.Perm (Fin r)) (X : LieAlgebra.Symplectic.sp (Fin r) ℂ)
    (v : V) :
    quaternionicCompactMatrixAction r c (symplecticCoordinateLieEquiv e X)
        (quaternionicCompactSymplecticRepresentation r c
          (endQuaternionSymplecticHom r (endQuaternionPermutation e)) v) =
      quaternionicCompactSymplecticRepresentation r c
        (endQuaternionSymplecticHom r (endQuaternionPermutation e))
        (quaternionicCompactMatrixAction r c X v) := by
  let G := endQuaternionSymplecticHom r (endQuaternionPermutation e)
  let Y := symplecticCoordinateLieEquiv e X
  let e' : (Fin r ⊕ Fin r) ≃ (Fin r ⊕ Fin r) := Equiv.sumCongr e e
  have hG (z : Fin r ⊕ Fin r → ℂ) (j : Fin r ⊕ Fin r) :
      G.val.mulVec z j = z (e'.symm j) :=
    hNativePermutationMatrix e z j
  have hY (u : Fin r ⊕ Fin r → ℂ) :
      Y.val.mulVec (G.val.mulVec u) = G.val.mulVec (X.val.mulVec u) := by
    have hround : LinearEquiv.funCongrLeft ℂ ℂ e' (G.val.mulVec u) = u := by
      ext j
      change G.val.mulVec u (e' j) = u j
      rw [hG, e'.symm_apply_apply]
    have h := LinearMap.congr_fun
      (Matrix.mulVecLin_reindex e' e' X.val) (G.val.mulVec u)
    change Y.val.mulVec (G.val.mulVec u) =
      LinearEquiv.funCongrLeft ℂ ℂ e'.symm
        (X.val.mulVec (LinearEquiv.funCongrLeft ℂ ℂ e'
          (G.val.mulVec u))) at h
    rw [hround] at h
    exact h.trans (funext fun j ↦ (hG (X.val.mulVec u) j).symm)
  exact hCompactMatrixCovariance c G X Y hY v

theorem hQuarterTurnCompactCovariance {r : ℕ} {V : Type}
    [AddCommGroup V] [Module ℂ V]
    (c : RationalRepresentation (quaternionicCompactCoordinateAlgebra r) V)
    (X : LieAlgebra.Symplectic.sp (Fin r) ℂ) (v : V) :
    quaternionicCompactMatrixAction r c X
        (quaternionicCompactSymplecticRepresentation r c (symplecticSignConjugatingElement (Fin r)) v) =
      quaternionicCompactSymplecticRepresentation r c (symplecticSignConjugatingElement (Fin r))
        (quaternionicCompactMatrixAction r c (exchangeSignLieEquiv (Fin r) X) v) := by
  let Q := symplecticSignConjugatingElement (Fin r)
  let D := symplecticSignMatrix (Fin r) ℂ
  have hM : X.val * Q.val = Q.val * (exchangeSignLieEquiv (Fin r) X).val := by
    rw [exchangeSignLieEquiv_val]
    change X.val * (Complex.I • D) = (Complex.I • D) * (D * X.val * D)
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc
      _ = (D * D) * (X.val * D) := by rw [symplecticSignMatrix_square, Matrix.one_mul]
      _ = _ := by noncomm_ring
  refine hCompactMatrixCovariance c Q (exchangeSignLieEquiv (Fin r) X) X ?_ v
  intro u
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hM]

theorem hLineProductValue {r : ℕ}
    (q : Fin r → Matrix.symplecticGroup (Fin 1) ℂ)
    (z : Fin r ⊕ Fin r → ℂ) (j : Fin r ⊕ Fin r) :
    (symplecticLineProduct (Fin r) ℂ q).val.mulVec z j =
      (q (Sum.elim id id j)).val
          (Sum.elim (fun _ ↦ Sum.inl (0 : Fin 1)) (fun _ ↦ Sum.inr (0 : Fin 1)) j)
          (.inl 0) * z (.inl (Sum.elim id id j)) +
        (q (Sum.elim id id j)).val
          (Sum.elim (fun _ ↦ Sum.inl (0 : Fin 1)) (fun _ ↦ Sum.inr (0 : Fin 1)) j)
          (.inr 0) * z (.inr (Sum.elim id id j)) := by
  cases j <;>
    simp [symplecticLineProduct, symplecticLineProductMatrix,
      Matrix.coe_reindexRingEquiv, Matrix.reindex_apply, symplecticLineIndices,
      Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.blockDiagonal_apply]

theorem hNativePermutationLineProduct {r : ℕ} (e : Equiv.Perm (Fin r))
    (q : Fin r → Matrix.symplecticGroup (Fin 1) ℂ) :
    endQuaternionSymplecticHom r (endQuaternionPermutation e) *
        symplecticLineProduct (Fin r) ℂ q =
      symplecticLineProduct (Fin r) ℂ (fun j ↦ q (e.symm j)) *
        endQuaternionSymplecticHom r (endQuaternionPermutation e) := by
  apply Subtype.ext
  have he (z : Fin r ⊕ Fin r → ℂ) (j : Fin r ⊕ Fin r) :
      (endQuaternionMatrix r (endQuaternionPermutation e)).mulVec
          ((symplecticLineProduct (Fin r) ℂ q).val.mulVec z) j =
        (symplecticLineProduct (Fin r) ℂ (fun i ↦ q (e.symm i))).val.mulVec
          ((endQuaternionMatrix r (endQuaternionPermutation e)).mulVec z) j := by
    cases j <;> simp [hNativePermutationMatrix, hLineProductValue]
  change endQuaternionMatrix r (endQuaternionPermutation e) *
      (symplecticLineProduct (Fin r) ℂ q).val =
    (symplecticLineProduct (Fin r) ℂ (fun j ↦ q (e.symm j))).val *
      endQuaternionMatrix r (endQuaternionPermutation e)
  ext u v
  have h := he (Pi.single v (1 : ℂ)) u
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h
  simpa only [Matrix.mulVec_single_one, Matrix.col, Matrix.transpose_apply] using h

theorem hNativePermutationSignMatrix {r : ℕ} (e : Equiv.Perm (Fin r)) :
    endQuaternionMatrix r (endQuaternionPermutation e) * symplecticSignMatrix (Fin r) ℂ =
      symplecticSignMatrix (Fin r) ℂ * endQuaternionMatrix r (endQuaternionPermutation e) := by
  have he (z : Fin r ⊕ Fin r → ℂ) (j : Fin r ⊕ Fin r) :
      (endQuaternionMatrix r (endQuaternionPermutation e)).mulVec
          ((symplecticSignMatrix (Fin r) ℂ).mulVec z) j =
        (symplecticSignMatrix (Fin r) ℂ).mulVec
          ((endQuaternionMatrix r (endQuaternionPermutation e)).mulVec z) j := by
    cases j <;> simp [hNativePermutationMatrix, symplecticSignMatrix, Matrix.fromBlocks_mulVec,
      Matrix.neg_mulVec, -Matrix.mulVec_mulVec]
  ext u v
  have h := he (Pi.single v (1 : ℂ)) u
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h
  simpa only [Matrix.mulVec_single_one, Matrix.col, Matrix.transpose_apply] using h

theorem hNativePermutationTwistedLineProduct {r : ℕ} (e : Equiv.Perm (Fin r))
    (q : Fin r → Matrix.symplecticGroup (Fin 1) ℂ) :
    endQuaternionMatrix r (endQuaternionPermutation e) *
        (symplecticSignConjugation (Fin r) ℂ (symplecticLineProduct (Fin r) ℂ q)).val =
      (symplecticSignConjugation (Fin r) ℂ
        (symplecticLineProduct (Fin r) ℂ (fun j ↦ q (e.symm j)))).val *
        endQuaternionMatrix r (endQuaternionPermutation e) := by
  let A := endQuaternionMatrix r (endQuaternionPermutation e)
  let D := symplecticSignMatrix (Fin r) ℂ
  let M := (symplecticLineProduct (Fin r) ℂ q).val
  let M' := (symplecticLineProduct (Fin r) ℂ (fun j ↦ q (e.symm j))).val
  have hD : A * D = D * A := hNativePermutationSignMatrix e
  have hM : A * M = M' * A := congrArg Subtype.val (hNativePermutationLineProduct e q)
  change A * (D * M * D) = (D * M' * D) * A
  calc
    A * (D * M * D) = (A * D) * M * D := by noncomm_ring
    _ = (D * A) * M * D := by rw [hD]
    _ = D * (A * M) * D := by noncomm_ring
    _ = D * (M' * A) * D := by rw [hM]
    _ = (D * M') * (A * D) := by noncomm_ring
    _ = (D * M') * (D * A) := by rw [hD]
    _ = (D * M' * D) * A := by noncomm_ring

end ClassicalFPP.SectionFive.Chamber
