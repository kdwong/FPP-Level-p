import ClassicalFPP.SectionFourCentralOrdinaryFactorAdjoint
import ClassicalFPP.SectionFourCentralSelectedDiscreteCoefficient
import ClassicalFPP.SectionFourEnvelopingFiniteTransport
import ClassicalFPP.ParabolicInflation

/-! The actual central ordinary-Levi pair and its selected coefficient
in the general linear split-axis fiber coordinates. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups
open TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

/-- A linear functional commutes with multiplication by a constant matrix on the left. -/
theorem matrix_linearMap_const_mul
    {I A : Type*} [Fintype I] [CommRing A] [Algebra ℂ A]
    (f : A →ₗ[ℂ] ℂ) (C : Matrix I I ℂ) (X : Matrix I I A) :
    (C.map (algebraMap ℂ A) * X).map f = C * X.map f := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  simpa only [Algebra.smul_def, Algebra.algebraMap_self_apply] using
    f.map_smul (C i k) (X k j)

/-- A linear functional commutes with multiplication by a constant matrix on the right. -/
theorem matrix_linearMap_mul_const
    {I A : Type*} [Fintype I] [CommRing A] [Algebra ℂ A]
    (f : A →ₗ[ℂ] ℂ) (X : Matrix I I A) (C : Matrix I I ℂ) :
    (X * C.map (algebraMap ℂ A)).map f = X.map f * C := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  calc
    f (X i k * algebraMap ℂ A (C k j)) =
        f (algebraMap ℂ A (C k j) * X i k) := by rw [mul_comm]
    _ = C k j * f (X i k) := by
      simpa only [Algebra.smul_def, Algebra.algebraMap_self_apply] using
        f.map_smul (C k j) (X i k)
    _ = f (X i k) * C k j := mul_comm _ _

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "O" => centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "B" => ℂ ⊗[ℝ] O
local notation "L" => centralOrdinaryFiberLieAlgebras s hs
local notation "P" => centralOriginalOrdinaryLeviPair s hs hpos μ hμ hlen hform
local notation "E" => centralRealOrdinaryLeviFiberLieEquiv s hs

/-- Universal compact coefficients on an actual split-axis fiber, in
the same real frame as the general linear Lie factor. -/
def centralOrdinaryComplexFiberCoefficient (q : Fin (n - s)) :
    Matrix {i : Fin n // centralSplitAxis s hs i = q}
      {i : Fin n // centralSplitAxis s hs i = q} B :=
  let C := (centralRealCartanChange s hs).val.map (algebraMap ℝ ℂ)
  let Cinv := ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ ℂ)
  let M := Cinv.map (algebraMap ℂ B) *
    centralOriginalOrdinaryComplexGenericMatrix s hs * C.map (algebraMap ℂ B)
  let e := (Equiv.sigmaFiberEquiv (centralSplitAxis s hs)).symm
  Matrix.blockDiag' (Matrix.reindex e e M.toBlocks₁₁) q

/-- The actual ordinary-Levi algebraic pair in its general linear fiber
coordinates. Its full rational compact coordinate algebra is retained. -/
def centralOriginalOrdinaryFiberPair : PairCoordinates B L where
  inclusion := (E).symm.toLieHom.comp (P).inclusion
  adjoint := transport (P).adjoint (E).toLinearEquiv

/-- The same representation space and full compact coaction with the
Lie action expressed in the established split-axis fiber coordinates. -/
def centralOriginalOrdinaryFiberModule (Z : GKModule (P)) :
    GKModule (centralOriginalOrdinaryFiberPair s hs hpos μ hμ hlen hform) := by
  letI := (P).adjoint
  letI := transport (P).adjoint (E).toLinearEquiv
  exact GKModule.inflate (E).toLieHom (by
    apply DFunLike.ext
    intro D
    exact (E).apply_symm_apply ((P).inclusion D))
    (transportHom (P).adjoint (E).toLinearEquiv).map_coact Z

theorem centralOriginalOrdinaryFiberModule_action
    (Z : GKModule (P)) (X : L) (v : Z.V) :
    (centralOriginalOrdinaryFiberModule s hs hpos μ hμ hlen hform Z).action X v =
      Z.action ((E) X) v := rfl

theorem centralOriginalOrdinaryFiberModule_coaction (Z : GKModule (P)) :
    (centralOriginalOrdinaryFiberModule s hs hpos μ hμ hlen hform Z).coaction =
      Z.coaction := rfl

theorem centralOriginalOrdinaryFiberModule_irreducible
    (Z : GKModule (P)) (hZ : Z.IsIrreducible) :
    (centralOriginalOrdinaryFiberModule s hs hpos μ hμ hlen hform Z).IsIrreducible := by
  refine ⟨hZ.1, ?_⟩
  intro S hS
  apply hZ.2 S
  intro X v hv
  obtain ⟨Y, rfl⟩ := (E).surjective X
  exact hS Y v hv

theorem centralOriginalOrdinaryFiberModule_harishChandra
    (Z : GKModule (P)) (hZ : Z.IsHarishChandra) :
    (centralOriginalOrdinaryFiberModule s hs hpos μ hμ hlen hform Z).IsHarishChandra := by
  rw [GKModule.isHarishChandra_iff] at hZ ⊢
  exact ⟨finite_enveloping_comp_lieEquiv (E) Z.action hZ.1, hZ.2⟩

/-- The infinitesimal inclusion of the full compact stabilizer is the
derivative of its actual original defining matrix. -/
theorem centralOriginalOrdinaryLevi_inclusion_definingMatrix
    (D : AlgebraicGroupLieAlgebra ℂ B) :
    (symplecticComplexification ((P).inclusion D).val).val =
      (centralOriginalOrdinaryComplexGenericMatrix s hs).map (tangentFunctional B D) := by
  let d := coordinateTangentMap (centralOriginalOrdinaryComplexRestriction s hs) D
  change (symplecticComplexification (compactOriginalTangentInclusion n d)).val = _
  rw [compactOriginalTangentInclusion]
  change (symplecticComplexification (symplecticComplexification.symm
    (compactDefiningSymplecticLieHom n d))).val = _
  rw [LieEquiv.apply_symm_apply]
  change compactDefiningMatrixLieHom n d = _
  rw [compactDefiningMatrixLieHom_apply,
    centralOriginalOrdinaryComplexGenericMatrix_restriction]
  ext i j
  change tangentFunctional _ d
      (rationalDefiningCoefficientMatrix (compactSymplecticDefiningRepresentation n) i j) = _
  rw [compactSymplecticDefiningRepresentation_coefficients]
  exact LinearMap.congr_fun (coordinateTangentMap_functional
    (centralOriginalOrdinaryComplexRestriction s hs) D) _

/-- In the actual fiber pair the compact tangent inclusion is obtained
by differentiating the compact matrix on that very fiber. -/
theorem centralOriginalOrdinaryFiberPair_inclusion
    (D : AlgebraicGroupLieAlgebra ℂ B) (q : Fin (n - s)) :
    (centralOriginalOrdinaryFiberPair s hs hpos μ hμ hlen hform).inclusion D q =
      (centralOrdinaryComplexFiberCoefficient s hs q).map (tangentFunctional B D) := by
  let F := (centralOriginalOrdinaryFiberPair s hs hpos μ hμ hlen hform).inclusion D
  let C := (centralRealCartanChange s hs).val.map (algebraMap ℝ ℂ)
  let Cinv := ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ ℂ)
  let M := centralOriginalOrdinaryComplexGenericMatrix s hs
  let t := tangentFunctional B D
  let e := (Equiv.sigmaFiberEquiv (centralSplitAxis s hs)).symm
  have hE : (E) F = (P).inclusion D := (E).apply_symm_apply _
  have hF := congrArg Subtype.val (centralRealOrdinaryLeviFiberLieEquiv_coordinates s hs F)
  rw [hE, centralRealSplitCoordinates_matrix,
    centralOriginalOrdinaryLevi_inclusion_definingMatrix] at hF
  have hmatrix : (Cinv.map (algebraMap ℂ B) * M * C.map (algebraMap ℂ B)).map t =
      Cinv * M.map t * C := by
    rw [matrix_linearMap_mul_const, matrix_linearMap_const_mul]
  have he := congrArg (fun Z : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ ↦
    Matrix.blockDiag' (Matrix.reindex e e Z.toBlocks₁₁) q)
      (hF.symm.trans hmatrix.symm)
  have hrestrict : Matrix.reindex e e (centralOrdinaryCompactFiberAssembly s hs F) =
      Matrix.blockDiagonal' F := (Matrix.reindex e e).apply_symm_apply _
  change Matrix.blockDiag' (Matrix.reindex e e
      (centralOrdinaryCompactFiberAssembly s hs F)) q =
    (centralOrdinaryComplexFiberCoefficient s hs q).map t at he
  rw [hrestrict, Matrix.blockDiag'_blockDiagonal'] at he
  exact he

/-- The adjoint action of the actual fiber pair is the product of the
orthogonal conjugation actions on the individual general linear factors. -/
theorem centralOriginalOrdinaryFiberPair_adjoint
    (K : centralOrdinaryCompactFiberGroups s hs ℂ) (F : L) :
    atPoint (centralOrdinaryCompactComplexFiberPoint s hs K)
        (centralOriginalOrdinaryFiberPair s hs hpos μ hμ hlen hform).adjoint F =
      fun q ↦ (K q).val * F q * (K q).val.transpose := by
  let p := centralOrdinaryCompactComplexFiberPoint s hs K
  let Q := centralOriginalOrdinaryFiberPair s hs hpos μ hμ hlen hform
  let G := centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
  letI := (P).adjoint
  letI := (Q).adjoint
  have ht := atPoint_natural p (E).toLinearMap
    (transportHom (P).adjoint (E).toLinearEquiv).map_coact F
  have hi := atPoint_natural p (G).levi.incl.toLinearMap
    (centralOriginalOrdinaryLeviPair_adjoint s hs hpos μ hμ hlen hform) ((E) F)
  apply (E).injective
  change (E) (atPoint p (Q).adjoint F) =
    (E) (fun q ↦ (K q).val * F q * (K q).val.transpose)
  apply Subtype.ext
  calc
    ((E) (atPoint p (Q).adjoint F)).val =
        (atPoint p (P).adjoint ((E) F)).val := congrArg Subtype.val ht.symm
    _ = atPoint p (centralOriginalOrdinaryAmbientPair s hs).adjoint ((E) F).val :=
      hi.symm
    _ = ((E) (fun q ↦ (K q).val * F q * (K q).val.transpose)).val :=
      centralRealOrdinaryLeviFiberLieEquiv_adjoint s hs K F

/-- The same actual SR--V discrete coefficient is an irreducible
Harish--Chandra module in the established general linear fiber pair. -/
theorem centralOriginalDiscreteCoefficient_fiber_properties
    (h42 : (centralOriginalHalfRootData s hs hpos μ hμ hlen hform).Proposition42ForwardStatement)
    (δ : CompactType (compactSymplecticCoordinateAlgebra n))
    (hδ : (originalNativeCompactWeightData n).IsHighestWeight δ
      (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))))
    (γ : GKModule
      (centralOriginalInductionGeometry s hs hpos μ hμ hlen hform).cartanPair)
    (hγ : OrdinaryInduction.IsFineAt γ
      ((centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).lambda -
        (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).rhoU)) :
    let Z := centralOriginalOrdinaryFiberModule s hs hpos μ hμ hlen hform
      (centralOriginalDiscreteCoefficient s hs hpos μ hμ hlen hform γ)
    Z.IsHarishChandra ∧ Z.IsIrreducible := by
  obtain ⟨hHC, hI, _⟩ := centralOriginalDiscreteCoefficient_properties
    s hs hpos μ hμ hlen hform h42 δ hδ γ hγ
  exact ⟨centralOriginalOrdinaryFiberModule_harishChandra
      s hs hpos μ hμ hlen hform _ hHC,
    centralOriginalOrdinaryFiberModule_irreducible
      s hs hpos μ hμ hlen hform _ hI⟩

end ClassicalFPP.SectionFour
