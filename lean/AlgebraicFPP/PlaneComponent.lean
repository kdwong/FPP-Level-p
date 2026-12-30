import AlgebraicFPP.OrthogonalUnitaryWeights

/-! Restriction to a collection of coordinate planes, in the
compact Cartan subalgebra and its dual. -/

noncomputable section
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 2400

namespace ClassicalFPP

section

variable {I V : Type} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (e : Basis I ℂ (Dual ℂ V))

/-- The basis in the compact Cartan dual to the coordinate weights. -/
def planeAxes : Basis I ℂ V :=
  e.dualBasis.map (Module.evalEquiv ℂ V).symm

theorem planeAxes_repr (H : V) (i : I) :
    (planeAxes e).repr H i = e i H := by
  rw [planeAxes,Basis.map_repr,LinearEquiv.trans_apply,Basis.dualBasis_repr]
  rfl

theorem planeAxes_apply (ν : Dual ℂ V) (i : I) :
    ν (planeAxes e i) = e.repr ν i := by
  rw [planeAxes,Basis.map_apply,Module.apply_evalEquiv_symm_apply,Basis.dualBasis_apply]

theorem planeAxes_coordinate (i j : I) :
    e i (planeAxes e j) = if i = j then 1 else 0 := by
  rw [planeAxes,Basis.map_apply,Module.apply_evalEquiv_symm_apply,Basis.dualBasis_apply_self]

end

variable {a b p q : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W]
  (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ V))
  (l : Fin p ↪o Fin a) (r : Fin q ↪o Fin b)

/-- Projection to the planes of a unitary factor. -/
def planeComponent (H : V) : V :=
  (∑ i, e (.inl (l i)) H • planeAxes e (.inl (l i))) +
    ∑ j, e (.inr (r j)) H • planeAxes e (.inr (r j))

omit [Module ℂ W] in
private theorem sum_planes (f : Fin a → W) (h : ∀ i, i ∉ Set.range l → f i = 0) :
    (∑ i, f (l i)) = ∑ i, f i := by
  change (∑ i, f (l.toEmbedding i)) = _
  rw [← Finset.sum_map]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  apply h
  rintro ⟨j,rfl⟩
  exact hi (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)

theorem planeComponent_first (f : V →ₗ[ℂ] W)
    (hl : ∀ i, i ∉ Set.range l → f (planeAxes e (.inl i)) = 0)
    (hr : ∀ j, j ∉ Set.range r → f (planeAxes e (.inr j)) = 0)
    (H : V) : f (planeComponent e l r H) = f H := by
  conv => rhs; rw [← (planeAxes e).sum_repr H]
  rw [planeComponent,map_add,map_sum,map_sum,map_sum,Fintype.sum_sum_type]
  simp only [planeAxes_repr]
  congr 1
  · apply sum_planes l (fun i ↦ f (e (.inl i) H • planeAxes e (.inl i)))
    intro i hi
    rw [map_smul,hl i hi,smul_zero]
  apply sum_planes r (fun j ↦ f (e (.inr j) H • planeAxes e (.inr j)))
  intro j hj
  rw [map_smul,hr j hj,smul_zero]

theorem planeComponent_second (f : V →ₗ[ℂ] W)
    (hl : ∀ i, f (planeAxes e (.inl (l i))) = 0)
    (hr : ∀ j, f (planeAxes e (.inr (r j))) = 0)
    (H : V) : f (planeComponent e l r H) = 0 := by
  simp only [planeComponent,map_add,map_sum,map_smul,hl,hr,smul_zero,Finset.sum_const_zero,add_zero]

theorem planeComponent_apply (η : Dual ℂ V) (H : V) :
    η (planeComponent e l r H) =
      ((∑ i, e.repr η (.inl (l i)) • e (.inl (l i))) +
        ∑ j, e.repr η (.inr (r j)) • e (.inr (r j))) H := by
  simp only [planeComponent,map_add,map_sum,map_smul,planeAxes_apply,
    LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> exact mul_comm _ _

end ClassicalFPP
