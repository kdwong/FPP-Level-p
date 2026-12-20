import ClassicalFPP.SectionFourZeroSignCoordinates
import ClassicalFPP.CompactHeckeComodule
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! Homogeneous vectors in comodules over a group coordinate algebra. -/

noncomputable section
open TauCeti.Comodule
open scoped TensorProduct
set_option maxHeartbeats 700000

namespace ClassicalFPP.SectionFour

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  (d : TauCeti.Comodule ℂ (MonoidAlgebra ℂ G) V)

/-- Projection onto the group-like coefficient indexed by `g`. -/
def groupAlgebraWeightComponent (g : G) : V →ₗ[ℂ] V :=
  LinearMap.tensorComponent ((MonoidAlgebra.basis G ℂ).coord g) ∘ₗ d.coact

private theorem groupAlgebra_comul_component (g : G) (a : MonoidAlgebra ℂ G) :
    LinearMap.tensorComponent ((MonoidAlgebra.basis G ℂ).coord g)
      (Coalgebra.comul (R := ℂ) a) =
        (MonoidAlgebra.basis G ℂ).coord g a • MonoidAlgebra.of ℂ G g := by
  induction a using MonoidAlgebra.induction_on with
  | of h =>
    rw [(MonoidAlgebra.isGroupLikeElem_of (R := ℂ) (A := ℂ) h).comul_eq_tmul_self,
      LinearMap.tensorComponent_tmul]
    change (MonoidAlgebra.basis G ℂ).coord g ((MonoidAlgebra.basis G ℂ) h) •
      MonoidAlgebra.of ℂ G h = _
    by_cases he : g = h
    · subst h; simp
    · change (MonoidAlgebra.basis G ℂ).coord g (MonoidAlgebra.basis G ℂ h) •
          MonoidAlgebra.of ℂ G h =
        (MonoidAlgebra.basis G ℂ).coord g (MonoidAlgebra.basis G ℂ h) • MonoidAlgebra.of ℂ G g
      have hc : (MonoidAlgebra.basis G ℂ).coord g (MonoidAlgebra.basis G ℂ h) = 0 := by
        change (MonoidAlgebra.basis G ℂ).repr (MonoidAlgebra.basis G ℂ h) g = 0
        rw [Module.Basis.repr_self]
        simp [he, Ne.symm he]
      rw [hc, zero_smul, zero_smul]
  | add a b ha hb => simp only [map_add, ha, hb, add_smul]
  | smul z a ha => simp only [map_smul, ha, smul_smul, smul_eq_mul]

/-- Each group-like coefficient of a vector is itself homogeneous. -/
theorem groupAlgebraWeightComponent_coact (g : G) (v : V) :
    d.coact (groupAlgebraWeightComponent d g v) =
      groupAlgebraWeightComponent d g v ⊗ₜ[ℂ] MonoidAlgebra.of ℂ G g := by
  letI := d
  have h := congrArg
    (fun z ↦ LinearMap.tensorComponent ((MonoidAlgebra.basis G ℂ).coord g)
      ((TensorProduct.assoc ℂ V (MonoidAlgebra ℂ G) (MonoidAlgebra ℂ G)).symm z))
    (coassoc_apply (R := ℂ) (C := MonoidAlgebra ℂ G) v)
  rw [LinearEquiv.symm_apply_apply, tensorComponent_rTensor_coact] at h
  change d.coact (groupAlgebraWeightComponent d g v) = _ at h
  rw [h]
  change _ = LinearMap.tensorComponent ((MonoidAlgebra.basis G ℂ).coord g)
    (d.coact v) ⊗ₜ[ℂ] MonoidAlgebra.of ℂ G g
  generalize d.coact v = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t s ht hs => simpa only [map_add, TensorProduct.add_tmul] using congrArg₂ (· + ·) ht hs
  | tmul v a =>
    simp only [LinearMap.lTensor_tmul, LinearMap.tensorComponent_assoc_symm,
      groupAlgebra_comul_component, LinearMap.tensorComponent_tmul,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul']

/-- Every nonzero comodule over a group coordinate algebra contains an
actual nonzero homogeneous vector. -/
theorem groupAlgebra_exists_homogeneous [Fintype G] [Nontrivial V] :
    ∃ g : G, ∃ v : V, v ≠ 0 ∧ d.coact v = v ⊗ₜ[ℂ] MonoidAlgebra.of ℂ G g := by
  classical
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hcoord (i j : G) : (MonoidAlgebra.basis G ℂ).coord i
      (MonoidAlgebra.basis G ℂ j) = if j = i then 1 else 0 := by
    change (MonoidAlgebra.basis G ℂ).repr (MonoidAlgebra.basis G ℂ j) i = _
    rw [Module.Basis.repr_self]
    simp only [Finsupp.single_apply]
  obtain ⟨g, hg⟩ : ∃ g, groupAlgebraWeightComponent d g v ≠ 0 := by
    by_contra! h
    have hd : d.coact v = 0 := by
      apply CompactHecke.tensor_eq_of_components
      intro f
      have hf : f = ∑ g, f (MonoidAlgebra.basis G ℂ g) •
          (MonoidAlgebra.basis G ℂ).coord g := by
        apply (MonoidAlgebra.basis G ℂ).ext
        intro g
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, hcoord, smul_eq_mul]
        simp
      rw [hf]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, map_zero]
      change ∑ g, f (MonoidAlgebra.basis G ℂ g) • groupAlgebraWeightComponent d g v = 0
      simp only [h, smul_zero, Finset.sum_const_zero]
    letI := d
    have hc := congrArg ((Coalgebra.counit (R := ℂ)).lTensor V) hd
    rw [lTensor_counit_coact, map_zero] at hc
    exact hv (by simpa using congrArg (TensorProduct.rid ℂ V) hc)
  exact ⟨g, groupAlgebraWeightComponent d g v, hg, groupAlgebraWeightComponent_coact d g v⟩

end ClassicalFPP.SectionFour
