import ClassicalFPP.SpinRepresentations
import ClassicalFPP.SpinEndTransition
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexSpinConjugation
import Mathlib.RingTheory.Flat.Basic

noncomputable section

open CliffordAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.SpinClifford

variable {I : Type} [Fintype I] [LinearOrder I]

private local instance : Invertible (2 : ℂ) := invertibleOfNonzero (by norm_num)

def complexUnits : compactSpin I →* (CliffordAlgebra (form I))ˣ where
  toFun := complexCoordinateSpinUnit (fun _ : I ↦ (-1 : ℝ))
  map_one' := Units.ext (map_one _)
  map_mul' g h := Units.ext (map_mul _ g.val h.val)

private theorem iota_vector (g : compactSpin I) (v : I → ℂ) :
    CliffordAlgebra.ι (form I) (complexCoordinateSpinLinear (fun _ : I ↦ (-1 : ℝ)) g v) =
      (complexUnits g : CliffordAlgebra (form I)) * CliffordAlgebra.ι (form I) v *
        ↑((complexUnits g)⁻¹) :=
  iota_complexCoordinateSpinLinear (fun _ : I ↦ (-1 : ℝ)) g v

/-- The complexified defining representation of the actual real compact spin group. -/
def vectorRepresentation : Representation ℂ (compactSpin I) (I → ℂ) where
  toFun := complexCoordinateSpinLinear (fun _ : I ↦ (-1 : ℝ))
  map_one' := by
    apply LinearMap.ext
    intro v
    apply Langlands.ClassicalAndExceptionalGroups.clifford_ι_injective_over_field (form I)
    change CliffordAlgebra.ι (form I) (complexCoordinateSpinLinear _ 1 v) = CliffordAlgebra.ι (form I) v
    simp only [iota_vector, map_one, Units.val_one, inv_one, one_mul, mul_one]
  map_mul' g h := by
    apply LinearMap.ext
    intro v
    apply Langlands.ClassicalAndExceptionalGroups.clifford_ι_injective_over_field (form I)
    change CliffordAlgebra.ι (form I) (complexCoordinateSpinLinear _ (g * h) v) =
      CliffordAlgebra.ι (form I) (complexCoordinateSpinLinear _ g (complexCoordinateSpinLinear _ h v))
    rw [iota_vector, iota_vector, iota_vector]
    simp only [map_mul, mul_inv_rev, Units.val_mul, mul_assoc]

theorem vector_preserves_form (g : compactSpin I) (v : I → ℂ) :
    form I (vectorRepresentation g v) = form I v :=
  (complexCoordinateSpinIsometry (fun _ : I ↦ (-1 : ℝ)) g).map_app v

theorem vector_preserves_bilinear (g : compactSpin I) (v w : I → ℂ) :
    ∑ i, (vectorRepresentation g v) i * (vectorRepresentation g w) i = ∑ i, v i * w i := by
  have h : QuadraticMap.polar (form I) (vectorRepresentation g v) (vectorRepresentation g w) =
      QuadraticMap.polar (form I) v w := by
    simp only [QuadraticMap.polar]
    rw [← map_add, vector_preserves_form, vector_preserves_form, vector_preserves_form]
  rw [form_polar, form_polar] at h
  exact mul_left_cancel₀ (by norm_num : (-2 : ℂ) ≠ 0) h

private theorem inverse_coordinate (g : compactSpin I) (i j : I) :
    (vectorRepresentation g (Pi.basisFun ℂ I j)) i =
      (vectorRepresentation g⁻¹ (Pi.basisFun ℂ I i)) j := by
  have h := vector_preserves_bilinear g (Pi.basisFun ℂ I j)
    (vectorRepresentation g⁻¹ (Pi.basisFun ℂ I i))
  rw [Representation.self_inv_apply] at h
  simpa [Pi.basisFun_apply, Pi.single_apply, eq_comm] using h

variable {X : Type*} [AddCommGroup X] [Module ℂ X]

def fullRepresentation (F : CliffordAlgebra (form I) →ₐ[ℂ] Module.End ℂ X) :
    Representation ℂ (compactSpin I) X :=
  realSpinRepresentationOfClifford (fun _ : I ↦ (-1 : ℝ)) (F.comp (CliffordAlgebra.even (form I)).val)

/-- Clifford multiplication intertwines the defining and spin actions. -/
theorem multiplication_covariant (F : CliffordAlgebra (form I) →ₐ[ℂ] Module.End ℂ X)
    (g : compactSpin I) (v : I → ℂ) (x : X) :
    multiplication F (vectorRepresentation g v) (fullRepresentation F g x) =
      fullRepresentation F g (multiplication F v x) := by
  have ht : CliffordAlgebra.ι (form I) (vectorRepresentation g v) * ↑(complexUnits g) =
      ↑(complexUnits g) * CliffordAlgebra.ι (form I) v := by
    rw [show CliffordAlgebra.ι (form I) (vectorRepresentation g v) = _ from iota_vector g v,
      mul_assoc, mul_assoc, Units.inv_mul, mul_one]
  have h := congrArg F ht
  rw [map_mul, map_mul] at h
  exact congrArg (fun T : Module.End ℂ X ↦ T x) h

private def tensorCoordinate (i : I) : (I → ℂ) ⊗[ℂ] X →ₗ[ℂ] X :=
  (Finsupp.lapply i).comp (TensorProduct.equivFinsuppOfBasisLeft (Pi.basisFun ℂ I)).toLinearMap

private theorem tensorCoordinate_tmul (i : I) (v : I → ℂ) (x : X) :
    tensorCoordinate i (v ⊗ₜ[ℂ] x) = v i • x := by
  change ((TensorProduct.equivFinsuppOfBasisLeft (Pi.basisFun ℂ I)) (v ⊗ₜ[ℂ] x)) i = _
  simpa only [Pi.basisFun_repr] using
    TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply (Pi.basisFun ℂ I) v x i

omit [LinearOrder I] in
private theorem multiplication_expand (F : CliffordAlgebra (form I) →ₐ[ℂ] Module.End ℂ X)
    (v : I → ℂ) (x : X) : multiplication F v x = ∑ i, v i • coordinate F i x := by
  have hv : (∑ i, v i • Pi.basisFun ℂ I i) = v := by
    simpa only [Pi.basisFun_repr] using (Pi.basisFun ℂ I).sum_repr v
  conv_lhs => rw [← hv]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]

/-- The canonical tensor inclusion is equivariant, with its prescribed coefficients. -/
theorem inclusion_covariant (F : CliffordAlgebra (form I) →ₐ[ℂ] Module.End ℂ X)
    (g : compactSpin I) (x : X) :
    TensorProduct.map (vectorRepresentation g) (fullRepresentation F g) (inclusion F x) =
      inclusion F (fullRepresentation F g x) := by
  apply (TensorProduct.equivFinsuppOfBasisLeft (Pi.basisFun ℂ I)).injective
  apply Finsupp.ext
  intro i
  change tensorCoordinate i _ = tensorCoordinate i _
  simp only [inclusion, LinearMap.sum_apply, LinearMap.comp_apply, TensorProduct.mk_apply,
    map_sum, TensorProduct.map_tmul, tensorCoordinate_tmul]
  have hright : (∑ j, (Pi.basisFun ℂ I j) i • coordinate F j (fullRepresentation F g x)) =
      coordinate F i (fullRepresentation F g x) := by
    simp [Pi.basisFun_apply, Pi.single_apply, eq_comm]
  rw [hright]
  simp_rw [inverse_coordinate g, ← map_smul (fullRepresentation F g)]
  rw [← map_sum, ← multiplication_expand]
  have h := multiplication_covariant F g (vectorRepresentation g⁻¹ (Pi.basisFun ℂ I i)) x
  rw [Representation.self_inv_apply] at h
  exact h.symm

/-- Clifford multiplication restricted to its actual opposite-chirality target. -/
def halfVectorMultiplication (F : CliffordAlgebra (form I) →ₐ[ℂ] Module.End ℂ X)
    (he : Even (Fintype.card I)) (ε : ℂ) :
    (I → ℂ) →ₗ[ℂ] chirality F ε →ₗ[ℂ] chirality F (-ε) where
  toFun v := ((multiplication F v).comp (chirality F ε).subtype).codRestrict _
    (fun x ↦ multiplication_mem_chirality F he ε v x.property)
  map_add' v w := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change multiplication F (v + w) x.val = multiplication F v x.val + multiplication F w x.val
    rw [map_add, LinearMap.add_apply]
  map_smul' a v := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change multiplication F (a • v) x.val = a • multiplication F v x.val
    rw [map_smul, LinearMap.smul_apply]

def halfContraction (F : CliffordAlgebra (form I) →ₐ[ℂ] Module.End ℂ X)
    (he : Even (Fintype.card I)) (ε : ℂ) :
    (I → ℂ) ⊗[ℂ] chirality F ε →ₗ[ℂ] chirality F (-ε) :=
  TensorProduct.lift (halfVectorMultiplication F he ε)

theorem halfContraction_surjective [Nonempty I]
    (F : CliffordAlgebra (form I) →ₐ[ℂ] Module.End ℂ X) (he : Even (Fintype.card I)) (ε : ℂ) :
    Function.Surjective (halfContraction F he ε) := by
  let i : I := Classical.arbitrary I
  intro y
  obtain ⟨x, hx⟩ := (halfMultiplication_bijective F he ε i).surjective y
  exact ⟨Pi.basisFun ℂ I i ⊗ₜ[ℂ] x, hx⟩

theorem halfVector_covariant (F : CliffordAlgebra (form I) ≃ₐ[ℂ] Module.End ℂ X)
    (he : Even (Fintype.card I)) (ε : ℂ) (g : compactSpin I) (v : I → ℂ)
    (x : chirality F.toAlgHom ε) :
    halfVectorMultiplication F.toAlgHom he ε (vectorRepresentation g v) (halfRepresentation F ε g x) =
      halfRepresentation F (-ε) g (halfVectorMultiplication F.toAlgHom he ε v x) := by
  apply Subtype.ext
  exact multiplication_covariant F.toAlgHom g v x.val

/-- The equivariant Clifford projection to the opposite half-spin space. -/
def halfContractionIntertwiner (F : CliffordAlgebra (form I) ≃ₐ[ℂ] Module.End ℂ X)
    (he : Even (Fintype.card I)) (ε : ℂ) :
    (vectorRepresentation.tprod (halfRepresentation F ε)).IntertwiningMap (halfRepresentation F (-ε)) := by
  refine ⟨halfContraction F.toAlgHom he ε, fun g ↦ ?_⟩
  apply TensorProduct.ext'
  intro v x
  exact halfVector_covariant F he ε g v x

private theorem halfTensor_natural (F : CliffordAlgebra (form I) ≃ₐ[ℂ] Module.End ℂ X)
    (ε : ℂ) (g : compactSpin I) (t : (I → ℂ) ⊗[ℂ] chirality F.toAlgHom ε) :
    TensorProduct.map LinearMap.id (chirality F.toAlgHom ε).subtype
        (TensorProduct.map (vectorRepresentation g) (halfRepresentation F ε g) t) =
      TensorProduct.map (vectorRepresentation g) (fullRepresentation F.toAlgHom g)
        (TensorProduct.map LinearMap.id (chirality F.toAlgHom ε).subtype t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add t s ht hs => simp only [map_add, ht, hs]
  | tmul v x => rfl

/-- The prescribed tensor inclusion is an intertwiner of the actual compact spin actions. -/
def halfInclusionIntertwiner (F : CliffordAlgebra (form I) ≃ₐ[ℂ] Module.End ℂ X)
    (he : Even (Fintype.card I)) (ε : ℂ) :
    (halfRepresentation F ε).IntertwiningMap (vectorRepresentation.tprod (halfRepresentation F (-ε))) := by
  refine ⟨halfInclusion F.toAlgHom he ε, fun g ↦ ?_⟩
  apply LinearMap.ext
  intro x
  have hinj : Function.Injective ((chirality F.toAlgHom (-ε)).subtype.lTensor (I → ℂ)) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  apply hinj
  change TensorProduct.map LinearMap.id (chirality F.toAlgHom (-ε)).subtype
      (halfInclusion F.toAlgHom he ε (halfRepresentation F ε g x)) =
    TensorProduct.map LinearMap.id (chirality F.toAlgHom (-ε)).subtype
      (TensorProduct.map (vectorRepresentation g) (halfRepresentation F (-ε) g)
        (halfInclusion F.toAlgHom he ε x))
  rw [halfInclusion_val, halfTensor_natural, halfInclusion_val]
  exact (inclusion_covariant F.toAlgHom g x.val).symm

theorem halfInclusionIntertwiner_injective [Nonempty I]
    (F : CliffordAlgebra (form I) ≃ₐ[ℂ] Module.End ℂ X) (he : Even (Fintype.card I)) (ε : ℂ) :
    Function.Injective (halfInclusionIntertwiner F he ε) :=
  halfInclusion_injective F.toAlgHom he ε

theorem halfContractionIntertwiner_surjective [Nonempty I]
    (F : CliffordAlgebra (form I) ≃ₐ[ℂ] Module.End ℂ X) (he : Even (Fintype.card I)) (ε : ℂ) :
    Function.Surjective (halfContractionIntertwiner F he ε) :=
  halfContraction_surjective F.toAlgHom he ε

end ClassicalFPP.SpinClifford
