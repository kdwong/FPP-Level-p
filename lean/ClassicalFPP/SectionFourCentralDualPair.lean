import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCForms
import ClassicalFPP.CompactCoordinateFromMatrix
import ClassicalFPP.SectionFourCoordinatePointPullback
import ClassicalFPP.SectionFourOriginalCompactRealConjugation
import ClassicalFPP.SectionFourOriginalFullCartan
import ClassicalFPP.SectionFourPairCoordinateHarishChandra
import ClassicalFPP.SectionFourPairCoordinateTransport
import ClassicalFPP.SectionFourPairConjugationTransport
import ClassicalFPP.SectionSixMatrixCongruence
import ClassicalFPP.SymplecticSignConjugation

/-! The real Lie and rational compact maps for the dual orientation of
the central symplectic module. -/

noncomputable section
open Langlands.HarishChandra

open Matrix LieAlgebra Langlands.RealCoveringGroups WithConv CategoryTheory
open ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.SectionFour

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] LieRing.ofAssociativeRing

private local instance (r : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) :=
  isKilling_sp

universe u

private theorem pairCoordinateTransport_prescribedQuotient
    {B C g h : Type u} [CommRing B] [HopfAlgebra ℂ B]
    [CommRing C] [HopfAlgebra ℂ C]
    [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
    (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates C h) [Q.Presentation]
    (φ : B →ₐc[ℂ] C) (j : h →ₗ⁅ℂ⁆ g)
    (hinc : ∀ D : AlgebraicGroupLieAlgebra ℂ C,
      j (Q.inclusion D) = P.inclusion (coordinateTangentMap φ D))
    (hadj : ∀ (k : C →ₐ[ℂ] ℂ) (z : h),
      j (atPoint k Q.adjoint z) = atPoint (k.comp φ.toAlgHom) P.adjoint (j z))
    (hC : AlgebraicPointsSeparate C)
    (hφ : Function.Injective φ) (hj : Function.Surjective j)
    {Y S : Representations.{u} P} (q : S ⟶ Y)
    (hq : Function.Surjective (Representations.linearMap q)) (hY : Y.IsIrreducible) :
    Function.Surjective (Representations.linearMap
      ((pairCoordinateTransportFunctor P Q φ j hinc hadj hC).map q)) ∧
      ((pairCoordinateTransportFunctor P Q φ j hinc hadj hC).obj Y).IsIrreducible := by
  refine ⟨?_, ?_⟩
  · change Function.Surjective (Representations.linearMap q)
    exact hq
  · change (pairCoordinateTransport P Q φ j hinc hadj hC Y).IsIrreducible
    exact pairCoordinateTransport_irreducible P Q φ j hinc hadj hC Y hY hφ hj

variable (r : ℕ)
local notation "D" => symplecticSignMatrix (Fin r) ℝ
local notation "J" => Matrix.J (Fin r) ℝ
local notation "K" => compactSymplecticCoordinateAlgebra r
local notation "A" => (ℂ ⊗[ℝ] K)
local notation "I" => Fin r ⊕ Fin r
local notation "g₀" => LieAlgebra.Symplectic.sp (Fin r) ℝ
local notation "g" => ℂ ⊗[ℝ] g₀
local notation "P" => (originalSymplecticCartanPair r).pairCoordinates
local notation "Γ" => originalSymplecticPairConjugation r

@[instance_reducible] private def signMatrixInvertible : Invertible D where
  invOf := D
  invOf_mul_self := symplecticSignMatrix_square (Fin r) ℝ
  mul_invOf_self := symplecticSignMatrix_square (Fin r) ℝ

private theorem signFormLie :
    skewAdjointMatricesLieSubalgebra (-J) = LieAlgebra.Symplectic.sp (Fin r) ℝ := by
  ext X
  simpa [LieAlgebra.Symplectic.sp, Units.smul_def] using
    mem_skewAdjointMatricesLieSubalgebra_unit_smul (-1 : ℝˣ) J X

def centralDualMatrix {S : Type*} [CommRing S] (X : Matrix I I S) : Matrix I I S :=
  symplecticSignMatrix (Fin r) S * X * symplecticSignMatrix (Fin r) S

private theorem centralDualMatrix_mul {S : Type*} [CommRing S] (X Y : Matrix I I S) :
    centralDualMatrix r (X * Y) = centralDualMatrix r X * centralDualMatrix r Y := by
  let E := symplecticSignMatrix (Fin r) S
  change E * (X * Y) * E = (E * X * E) * (E * Y * E)
  calc
    _ = E * (X * (E * E) * Y) * E := by rw [symplecticSignMatrix_square, Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

private theorem centralDualMatrix_twice {S : Type*} [CommRing S] (X : Matrix I I S) :
    centralDualMatrix r (centralDualMatrix r X) = X := by
  let E := symplecticSignMatrix (Fin r) S
  change E * (E * X * E) * E = X
  calc
    _ = (E * E) * X * (E * E) := by simp only [Matrix.mul_assoc]
    _ = X := by rw [symplecticSignMatrix_square, Matrix.one_mul, Matrix.mul_one]

private theorem centralDualRealMatrix_mem (X : g₀) : centralDualMatrix r X.val ∈ g₀ := by
  letI := signMatrixInvertible r
  let Y := skewAdjointMatricesLieSubalgebraEquiv J D (signMatrixInvertible r) X
  have hY : Y.val = centralDualMatrix r X.val := by
    calc
      _ = (D)⁻¹ * X.val * D := skewAdjointMatricesLieSubalgebraEquiv_apply J D (signMatrixInvertible r) X
      _ = _ := by rw [← Matrix.invOf_eq_nonsing_inv] <;> rfl
  have hm : centralDualMatrix r X.val ∈ skewAdjointMatricesLieSubalgebra ((D).transpose * J * D) :=
    hY ▸ Y.property
  rwa [symplecticSignMatrix_transpose, symplecticSignMatrix_form, signFormLie r] at hm

/-- Conjugation by the real anti-symplectic matrix defines a Lie
automorphism of the original real symplectic algebra. -/
def centralDualRealLie : g₀ ≃ₗ⁅ℝ⁆ g₀ where
  toFun X := ⟨centralDualMatrix r X.val, centralDualRealMatrix_mem r X⟩
  invFun X := ⟨centralDualMatrix r X.val, centralDualRealMatrix_mem r X⟩
  left_inv X := Subtype.ext (centralDualMatrix_twice r X.val)
  right_inv X := Subtype.ext (centralDualMatrix_twice r X.val)
  map_add' X Y := Subtype.ext (by
    change centralDualMatrix r (X.val + Y.val) = centralDualMatrix r X.val + centralDualMatrix r Y.val
    simp only [centralDualMatrix, Matrix.mul_add, Matrix.add_mul])
  map_smul' c X := Subtype.ext (by
    change centralDualMatrix r (c • X.val) = c • centralDualMatrix r X.val
    simp only [centralDualMatrix, Matrix.mul_smul, Matrix.smul_mul])
  map_lie' {X Y} := Subtype.ext (by
    change centralDualMatrix r (X.val * Y.val - Y.val * X.val) =
      centralDualMatrix r X.val * centralDualMatrix r Y.val - centralDualMatrix r Y.val * centralDualMatrix r X.val
    rw [← centralDualMatrix_mul, ← centralDualMatrix_mul]
    simp only [centralDualMatrix, Matrix.mul_sub, Matrix.sub_mul])

theorem centralDualRealLie_matrix (X : g₀) :
    (centralDualRealLie r X).val = D * X.val * D := rfl

theorem centralDualRealLie_involutive : Function.Involutive (centralDualRealLie r) :=
  fun X ↦ Subtype.ext (centralDualMatrix_twice r X.val)

private theorem centralDualMatrix_one {S : Type*} [CommRing S] :
    centralDualMatrix r (1 : Matrix I I S) = 1 := by
  rw [centralDualMatrix, Matrix.mul_one, symplecticSignMatrix_square]

private theorem centralDualMatrix_transpose {S : Type*} [CommRing S] (X : Matrix I I S) :
    (centralDualMatrix r X).transpose = centralDualMatrix r X.transpose := by
  simp only [centralDualMatrix, Matrix.transpose_mul, symplecticSignMatrix_transpose, Matrix.mul_assoc]

theorem centralDualMatrix_blocks {S : Type*} [CommRing S] (X : Matrix I I S) :
    centralDualMatrix r X = Matrix.fromBlocks X.toBlocks₁₁ (-X.toBlocks₁₂) (-X.toBlocks₂₁) X.toBlocks₂₂ := by
  unfold centralDualMatrix
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks X]
  simp [symplecticSignMatrix, Matrix.fromBlocks_multiply]

theorem centralDualMatrix_map {S T : Type*} [CommRing S] [CommRing T] {F : Type*}
    [FunLike F S T] [AddMonoidHomClass F S T] (f : F) (X : Matrix I I S) :
    (centralDualMatrix r X).map f = centralDualMatrix r (X.map f) := by
  rw [centralDualMatrix_blocks, centralDualMatrix_blocks]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.map_apply, Matrix.fromBlocks, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
      Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]

theorem centralDualMatrix_diagonal {S : Type*} [CommRing S] (d : I → S) :
    centralDualMatrix r (Matrix.diagonal d) = Matrix.diagonal d := by
  rw [centralDualMatrix_blocks]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.diagonal_apply, Matrix.fromBlocks, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
      Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]

private theorem centralDualMatrix_mem {S : Type*} [CommRing S] {X : Matrix I I S}
    (hX : X ∈ Matrix.symplecticGroup (Fin r) S) :
    centralDualMatrix r X ∈ Matrix.symplecticGroup (Fin r) S :=
  (symplecticSignConjugation (Fin r) S ⟨X, hX⟩).property

private theorem centralDualMatrix_orthogonal {S : Type*} [CommRing S] {X : Matrix I I S}
    (hX : X.transpose * X = 1) : (centralDualMatrix r X).transpose * centralDualMatrix r X = 1 := by
  rw [centralDualMatrix_transpose, ← centralDualMatrix_mul, hX, centralDualMatrix_one]

local notation "U" => compactComplexDefiningMatrix r

private def centralDualCompactMap : A →ₐc[ℂ] A :=
  compactComplexCoordinateOfMatrix r (centralDualMatrix r U)
    (centralDualMatrix_mem r (SymplecticGroup.mem_iff'.mpr (compactComplexDefiningMatrix_symplectic r)))
    (centralDualMatrix_orthogonal r (compactComplexDefiningMatrix_orthogonal r))
    (by
      rw [centralDualMatrix_map]
      have h : (U).map (Bialgebra.counitAlgHom ℂ A) = 1 := by
        ext i j
        rw [Matrix.map_apply, Bialgebra.counitAlgHom_apply, compactComplexDefiningMatrix_counit, Matrix.one_apply]
      rw [h, centralDualMatrix_one])
    (by
      rw [centralDualMatrix_map, centralDualMatrix_map, centralDualMatrix_map]
      exact (congrArg (centralDualMatrix r) (compactComplexDefiningMatrix_comul_matrix r)).trans
        (centralDualMatrix_mul r _ _))

private theorem centralDualCompactMap_matrix :
    (U).map (centralDualCompactMap r) = centralDualMatrix r U :=
  compactComplexCoordinateOfMatrix_matrix r _ _ _ _ _

private theorem centralDualCompactMap_square :
    (centralDualCompactMap r).comp (centralDualCompactMap r) = BialgHom.id ℂ A := by
  have h : (centralDualCompactMap r).toAlgHom.comp (centralDualCompactMap r).toAlgHom =
      AlgHom.id ℂ A := by
    apply compactComplexCoordinate_ext r
    change ((U).map (centralDualCompactMap r)).map (centralDualCompactMap r) = U
    rw [centralDualCompactMap_matrix, centralDualMatrix_map, centralDualCompactMap_matrix, centralDualMatrix_twice]
  exact DFunLike.ext _ _ (AlgHom.congr_fun h)

/-- The rational automorphism is determined on the original defining
matrix by conjugation by the same real sign matrix as on the Lie algebra. -/
def centralDualCompactCoordinate : A ≃ₐc[ℂ] A :=
  BialgEquiv.ofBialgHom (centralDualCompactMap r) (centralDualCompactMap r)
    (centralDualCompactMap_square r) (centralDualCompactMap_square r)

theorem centralDualCompactCoordinate_matrix :
    (U).map (centralDualCompactCoordinate r) = centralDualMatrix r U :=
  centralDualCompactMap_matrix r

theorem centralDualCompactCoordinate_involutive :
    Function.Involutive (centralDualCompactCoordinate r) :=
  fun x ↦ DFunLike.congr_fun (centralDualCompactMap_square r) x

private def centralDualRealCoordinate : K →ₐ[ℝ] K :=
  compactCoordinateEval r (centralDualMatrix r (compactSymplecticGenericMatrix r))
    (centralDualMatrix_mem r (SymplecticGroup.mem_iff'.mpr (compactSymplecticGenericMatrix_symplectic r)))
    (centralDualMatrix_orthogonal r (compactSymplecticGenericMatrix_orthogonal r))

private theorem centralDualCompactCoordinate_complexification :
    (centralDualCompactCoordinate r).toAlgEquiv.toAlgHom =
      AlgHom.liftEquiv ℝ ℂ K A
        ((Algebra.TensorProduct.includeRight : K →ₐ[ℝ] A).comp (centralDualRealCoordinate r)) := by
  let e : K →ₐ[ℝ] A := Algebra.TensorProduct.includeRight
  let f : A →ₐ[ℂ] A := AlgHom.liftEquiv ℝ ℂ K A (e.comp (centralDualRealCoordinate r))
  apply compactComplexCoordinate_ext r
  change (U).map (centralDualCompactMap r) = (U).map f
  rw [centralDualCompactMap_matrix]
  have he : (compactSymplecticGenericMatrix r).map (centralDualRealCoordinate r) =
      centralDualMatrix r (compactSymplecticGenericMatrix r) := by
    unfold centralDualRealCoordinate
    exact compactCoordinateEval_matrix r _ _ _
  have hf (x : K) : f (e x) = e (centralDualRealCoordinate r x) := by
    change f ((1 : ℂ) ⊗ₜ[ℝ] x) = _
    dsimp only [f]
    rw [AlgHom.liftEquiv_tmul, one_smul, AlgHom.comp_apply]
  calc
    centralDualMatrix r U = (centralDualMatrix r (compactSymplecticGenericMatrix r)).map e :=
      (centralDualMatrix_map r e (compactSymplecticGenericMatrix r)).symm
    _ = ((compactSymplecticGenericMatrix r).map (centralDualRealCoordinate r)).map e :=
      congrArg (fun M : Matrix I I K ↦ M.map e) he.symm
    _ = (U).map f := by
      ext i j
      exact (hf (compactSymplecticGenericMatrix r i j)).symm

theorem centralDualCompactCoordinate_conjugation (x : A) :
    centralDualCompactCoordinate r ((Γ).coordinate.equiv x) =
      (Γ).coordinate.equiv (centralDualCompactCoordinate r x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul z a =>
    change centralDualCompactCoordinate r
        ((CoordinateConjugation.complexification K).equiv (z ⊗ₜ[ℝ] a)) =
      (CoordinateConjugation.complexification K).equiv (centralDualCompactCoordinate r (z ⊗ₜ[ℝ] a))
    have ht (c : ℂ) :
        centralDualCompactCoordinate r (c ⊗ₜ[ℝ] a) =
          c ⊗ₜ[ℝ] centralDualRealCoordinate r a := by
      change (centralDualCompactCoordinate r).toAlgEquiv.toAlgHom (c ⊗ₜ[ℝ] a) = _
      rw [centralDualCompactCoordinate_complexification, AlgHom.liftEquiv_tmul, AlgHom.comp_apply]
      simp only [Algebra.TensorProduct.includeRight_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [CoordinateConjugation.complexification_tmul, ht, ht,
      CoordinateConjugation.complexification_tmul]

/-- The complex Lie map is the complexification of real sign
conjugation, so it commutes with the original real involution. -/
def centralDualLie : g ≃ₗ⁅ℂ⁆ g :=
  complexificationLieEquiv (centralDualRealLie r)

theorem centralDualLie_conjugation (z : g) :
    centralDualLie r ((Γ).lie z) = (Γ).lie (centralDualLie r z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a x =>
    change centralDualLie r ((starRingEnd ℂ) a ⊗ₜ[ℝ] x) =
      realLieConjugation g₀ (centralDualLie r (a ⊗ₜ[ℝ] x))
    rw [centralDualLie, complexificationLieEquiv_tmul, complexificationLieEquiv_tmul]
    rfl

theorem centralDualLie_involutive : Function.Involutive (centralDualLie r) := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a x =>
    simp only [centralDualLie, complexificationLieEquiv_tmul]
    rw [(centralDualRealLie_involutive r) x]

theorem centralDualLie_matrix (z : g) :
    (symplecticComplexification (centralDualLie r z)).val =
      centralDualMatrix r (symplecticComplexification z).val := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, Submodule.coe_zero, centralDualMatrix, Matrix.mul_zero, Matrix.zero_mul]
  | add x y hx hy =>
    simp only [map_add]
    change (symplecticComplexification (centralDualLie r x)).val +
      (symplecticComplexification (centralDualLie r y)).val =
      centralDualMatrix r ((symplecticComplexification x).val + (symplecticComplexification y).val)
    rw [hx, hy]
    simp only [centralDualMatrix, Matrix.mul_add, Matrix.add_mul]
  | tmul a x =>
    rw [centralDualLie, complexificationLieEquiv_tmul, symplecticComplexification_tmul,
      symplecticComplexification_tmul]
    change a • (centralDualRealLie r x).val.map (algebraMap ℝ ℂ) =
      centralDualMatrix r (a • x.val.map (algebraMap ℝ ℂ))
    have he : (centralDualRealLie r x).val = centralDualMatrix r x.val :=
      centralDualRealLie_matrix r x
    rw [he, centralDualMatrix_map]
    simp only [centralDualMatrix, Matrix.mul_smul, Matrix.smul_mul]

theorem centralDualPair_inclusion (Z : AlgebraicGroupLieAlgebra ℂ A) :
    centralDualLie r ((P).inclusion Z) =
      (P).inclusion (coordinateTangentMap (centralDualCompactCoordinate r).toBialgHom Z) := by
  let Z' := coordinateTangentMap (centralDualCompactCoordinate r).toBialgHom Z
  have hi (W : AlgebraicGroupLieAlgebra ℂ A) :
      (symplecticComplexification ((P).inclusion W)).val =
        (U).map (tangentFunctional A W) := by
    change (symplecticComplexification (symplecticComplexification.symm
      (compactDefiningSymplecticLieHom r W))).val = _
    rw [LieEquiv.apply_symm_apply]
    change compactDefiningMatrixLieHom r W = _
    rw [compactDefiningMatrixLieHom_apply]
    unfold rationalDefiningDifferentialMatrix
    rw [compactSymplecticDefiningRepresentation_coefficients]
    rfl
  apply symplecticComplexification.injective
  apply Subtype.ext
  calc
    (symplecticComplexification (centralDualLie r ((P).inclusion Z))).val =
        centralDualMatrix r ((U).map (tangentFunctional A Z)) :=
      (centralDualLie_matrix r ((P).inclusion Z)).trans (congrArg (centralDualMatrix r) (hi Z))
    _ = (centralDualMatrix r U).map (tangentFunctional A Z) :=
      (centralDualMatrix_map r (tangentFunctional A Z) U).symm
    _ = ((U).map (centralDualCompactCoordinate r)).map (tangentFunctional A Z) :=
      congrArg (fun M : Matrix I I A ↦ M.map (tangentFunctional A Z))
        (centralDualCompactCoordinate_matrix r).symm
    _ = (U).map (tangentFunctional A Z') := by
      ext i j
      exact (LinearMap.congr_fun
        (coordinateTangentMap_functional (centralDualCompactCoordinate r).toBialgHom Z) (U i j)).symm
    _ = (symplecticComplexification ((P).inclusion Z')).val := (hi Z').symm

private theorem centralDualCompactPoint_matrix (p : WithConv (A →ₐ[ℂ] ℂ)) :
    (compactSymplecticDefiningPoints r (toConv
      (p.ofConv.comp (centralDualCompactCoordinate r).toAlgEquiv.toAlgHom))).val.val =
      centralDualMatrix r (compactSymplecticDefiningPoints r p).val.val := by
  rw [compactSymplecticDefiningPoints_matrix, compactSymplecticDefiningPoints_matrix, ← centralDualMatrix_map,
    ← centralDualCompactMap_matrix]
  rfl

theorem centralDualPair_adjoint (p : A →ₐ[ℂ] ℂ) (z : g) :
    centralDualLie r (atPoint p (P).adjoint z) =
      atPoint (p.comp (centralDualCompactCoordinate r).toAlgEquiv.toAlgHom) (P).adjoint
        (centralDualLie r z) := by
  apply symplecticComplexification.injective
  apply Subtype.ext
  let k := toConv p
  let f := (centralDualCompactCoordinate r).toBialgHom
  let k' := toConv (p.comp f.toAlgHom)
  have hinv : k'⁻¹ = toConv ((k⁻¹).ofConv.comp f.toAlgHom) := by
    apply WithConv.ofConv_injective
    exact coordinatePoint_pullback_inv f k
  change (symplecticComplexification (centralDualLie r
      (atPoint k.ofConv (compactOriginalAdjoint r) z))).val =
    (symplecticComplexification (atPoint k'.ofConv (compactOriginalAdjoint r) (centralDualLie r z))).val
  rw [centralDualLie_matrix, compactOriginalAdjoint_atPoint, compactOriginalAdjoint_atPoint,
    centralDualMatrix_mul, centralDualMatrix_mul, centralDualLie_matrix, hinv]
  exact congrArg₂ (· * ·)
    (congrArg₂ (· * ·) (centralDualCompactPoint_matrix r k).symm rfl)
    (centralDualCompactPoint_matrix r k⁻¹).symm

/-- The dual orientation on the original algebraic Harish-Chandra
modules. Its morphisms retain their underlying linear maps. -/
def centralDualFunctor : Representations.{0} P ⥤ Representations.{0} P :=
  pairCoordinateTransportFunctor P P (centralDualCompactCoordinate r).toBialgHom
    (centralDualLie r).toLieHom (centralDualPair_inclusion r) (centralDualPair_adjoint r)
    (compactCoordinateAlgebraicPointsSeparate r)

def centralDualEquivalence : Representations.{0} P ≌ Representations.{0} P :=
  pairCoordinateEquivalenceOfIso P P (compactCoordinateAlgebraicPointsSeparate r)
    (centralDualCompactCoordinate r) (centralDualLie r)
    (centralDualPair_inclusion r) (centralDualPair_adjoint r)

theorem centralDualLie_parameterElement (c : Fin r → ℝ) :
    centralDualLie r (originalNativeParameterElement r c) =
      -originalNativeParameterElement r c := by
  rw [originalNativeParameterElement, centralDualLie, complexificationLieEquiv_tmul,
    ← TensorProduct.tmul_neg]
  congr 1
  apply Subtype.ext
  rw [centralDualRealLie_matrix]
  change centralDualMatrix r (weightedRotation c) = -(weightedRotation c)
  rw [centralDualMatrix_blocks]
  simp [weightedRotation, Matrix.fromBlocks_neg]

theorem originalNativeParameterElement_neg (c : Fin r → ℝ) :
    originalNativeParameterElement r (-c) = -originalNativeParameterElement r c := by
  let e := (originalNativeSymplecticMatrixCoordinates r).lie
  apply e.injective
  have hdiag : Matrix.diagonal (fun i ↦ ((-c) i : ℂ)) =
      -Matrix.diagonal (fun i ↦ (c i : ℂ)) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.diagonal_apply, h]
  calc
    e (originalNativeParameterElement r (-c)) =
        symplecticLevi (Matrix.diagonal (fun i ↦ ((-c) i : ℂ))) :=
      originalNativeParameterElement_coordinates r (-c)
    _ = -symplecticLevi (Matrix.diagonal (fun i ↦ (c i : ℂ))) := by rw [hdiag, map_neg]
    _ = -e (originalNativeParameterElement r c) :=
      congrArg Neg.neg (originalNativeParameterElement_coordinates r c).symm
    _ = e (-originalNativeParameterElement r c) := (map_neg e _).symm

/-- The actual grading eigenspaces of the original and reflected
parabolics are carried to one another with their eigenvalue unchanged. -/
theorem centralDualLie_grading_iff (c : Fin r → ℝ) (x : ℂ) (z : g) :
    ⁅originalNativeParameterElement r (-c), centralDualLie r z⁆ = x • centralDualLie r z ↔
      ⁅originalNativeParameterElement r c, z⁆ = x • z := by
  rw [originalNativeParameterElement_neg, ← centralDualLie_parameterElement, ← LieEquiv.map_lie,
    ← map_smul]
  exact (centralDualLie r).injective.eq_iff

/-- On the full native Cartan the sign involution is minus the identity.
The compact longest Weyl element subsequently reverses the coordinates
when the highest weight is again written in decreasing order. -/
theorem centralDualLie_fullCartan (H : originalNativeFullCartan r) :
    centralDualLie r H.val = -H.val := by
  let E := originalNativeFullCartanCoordinates r
  let b := (Pi.basisFun ℂ (Fin r)).map E.symm
  have h : (centralDualLie r).toLinearMap.comp (originalNativeFullCartan r).toSubmodule.subtype =
      -(originalNativeFullCartan r).toSubmodule.subtype := by
    apply b.ext
    intro i
    let c : Fin r → ℝ := Pi.single i 1
    let T : originalNativeFullCartan r :=
      ⟨originalNativeParameterElement r c, originalNativeParameterElement_mem_fullCartan r c⟩
    have hT : b i = T := by
      apply E.injective
      rw [Module.Basis.map_apply, E.apply_symm_apply]
      change (Pi.basisFun ℂ (Fin r)) i = originalNativeFullCartanCoordinates r T
      rw [show originalNativeFullCartanCoordinates r T = fun j ↦ (c j : ℂ) from
        originalNativeFullCartanCoordinates_parameter r c]
      ext j
      by_cases hij : j = i <;> simp [Pi.basisFun_apply, c, Pi.single_apply, hij]
    rw [hT]
    exact centralDualLie_parameterElement r c
  exact LinearMap.congr_fun h H

set_option maxHeartbeats 600000 in
/-- The actual surjective morphism at parameter zero is carried by the
dual equivalence with exactly the same underlying linear map. -/
theorem centralDual_prescribedQuotient {Y S : Representations.{0} P}
    (q : S ⟶ Y) (hq : Function.Surjective (Representations.linearMap q)) (hY : Y.IsIrreducible) :
    Function.Surjective (Representations.linearMap ((centralDualFunctor r).map q)) ∧
      ((centralDualFunctor r).obj Y).IsIrreducible :=
  pairCoordinateTransport_prescribedQuotient P P (centralDualCompactCoordinate r).toBialgHom
    (centralDualLie r).toLieHom (centralDualPair_inclusion r) (centralDualPair_adjoint r)
    (compactCoordinateAlgebraicPointsSeparate r) (centralDualCompactCoordinate r).injective
    (centralDualLie r).surjective q hq hY

theorem centralDualFunctor_harishChandra (Y : Representations.{0} P) (hY : Y.IsHarishChandra) :
    ((centralDualFunctor r).obj Y).IsHarishChandra :=
  pairCoordinateTransport_harishChandra P P (centralDualCompactCoordinate r) (centralDualLie r)
    (centralDualPair_inclusion r) (centralDualPair_adjoint r)
    (compactCoordinateAlgebraicPointsSeparate r) Y hY

def centralDualObject
    (Y : HC.{0} (splitSymplecticPresentation r).pair) :
    HC.{0} (splitSymplecticPresentation r).pair := by
  let W := (centralDualFunctor r).obj (ABPTV.inCoordinates (splitSymplecticPresentation r) Y)
  have hW := centralDualFunctor_harishChandra r (ABPTV.inCoordinates (splitSymplecticPresentation r) Y) (ABPTV.inCoordinates_hc (splitSymplecticPresentation r) Y)
  exact ⟨W, W.isHC_iff.mpr hW⟩

theorem centralDualObject_coaction (X : HC.{0} (splitSymplecticPresentation r).pair) :
    (ABPTV.inCoordinates (splitSymplecticPresentation r) (centralDualObject r X)).coaction =
      corestrictRationalComodule (centralDualCompactCoordinate r).toBialgHom.toCoalgHom
        (ABPTV.inCoordinates (splitSymplecticPresentation r) X).coaction :=
  pairCoordinateTransport_coaction P P (centralDualCompactCoordinate r).toBialgHom
    (centralDualLie r).toLieHom (centralDualPair_inclusion r) (centralDualPair_adjoint r)
    (compactCoordinateAlgebraicPointsSeparate r) (ABPTV.inCoordinates (splitSymplecticPresentation r) X)

theorem centralDualObject_irreducible
    (Y : HC.{0} (splitSymplecticPresentation r).pair) (hY : (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).IsIrreducible) :
    (ABPTV.inCoordinates (splitSymplecticPresentation r) (centralDualObject r Y)).IsIrreducible :=
  pairCoordinateTransport_irreducible P P (centralDualCompactCoordinate r).toBialgHom
    (centralDualLie r).toLieHom (centralDualPair_inclusion r) (centralDualPair_adjoint r)
    (compactCoordinateAlgebraicPointsSeparate r) (ABPTV.inCoordinates (splitSymplecticPresentation r) Y) hY
    (centralDualCompactCoordinate r).injective (centralDualLie r).surjective

end ClassicalFPP.SectionFour
