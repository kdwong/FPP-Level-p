import ClassicalFPP.SectionSevenDetection

/-! Simultaneous rotation spaces of the odd spinor in Lemma 7.3. -/

noncomputable section
open scoped Classical
open Module ClassicalFPP.SpinClifford
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace ClassicalFPP.SectionSeven

variable {A : Type} [Fintype A] {X : Type*} [AddCommGroup X] [Module ℂ X] {r : ℕ}
    (F : CliffordAlgebra (form A) →ₐ[ℂ] End ℂ X) (e : PairedAxes r A)

/-- Simultaneous pure spinors along a given subset of paired planes.
The unpaired axes are unrestricted. -/
def polarization (θ : Fin r → ℂ) (P : Finset (Fin r)) : Submodule ℂ X where
  carrier := {s | ∀ i ∈ P, planeOp F e (θ i) i s = 0}
  zero_mem' _ _ := map_zero _
  add_mem' hx hy i hi := by rw [map_add, hx i hi, hy i hi, add_zero]
  smul_mem' a _ hx i hi := by rw [map_smul, hx i hi, smul_zero]

def firstAxis (i : Fin r) : End ℂ X := coordinate F (e (i,false))

theorem plane_axis {s : X} {θ : ℂ} {i j : Fin r} (hij : i ≠ j)
    (h : planeOp F e θ i s = 0) : planeOp F e θ i (firstAxis F e j s) = 0 := by
  have he := congrArg (firstAxis F e j) h
  have h₁ : e (i,false) ≠ e (j,false) := e.injective.ne (by simp [hij])
  have h₂ : e (i,true) ≠ e (j,false) := e.injective.ne (by simp)
  simp only [planeOp, firstAxis, isotropic, LinearMap.add_apply, LinearMap.smul_apply,
    coordinate_anti F h₁, coordinate_anti F h₂, smul_neg, ← neg_add, map_add, map_smul,
    map_zero] at he ⊢
  rw [he, neg_zero]

theorem plane_switch {s : X} {θ : ℂ} {i : Fin r} (h : planeOp F e θ i s = 0) :
    planeOp F e (-θ) i (firstAxis F e i s) = 0 := by
  have he := congrArg (firstAxis F e i) h
  have h₁ : e (i,true) ≠ e (i,false) := e.injective.ne (by simp)
  simp only [planeOp, firstAxis, isotropic, LinearMap.add_apply, LinearMap.smul_apply,
    coordinate_anti F h₁, LinearMap.neg_apply, neg_smul, smul_neg, neg_neg, map_add, map_smul, map_zero] at he ⊢
  exact he

namespace polarization
variable {F e} {θ : Fin r → ℂ} {P : Finset (Fin r)} {j : Fin r}

/-- An additional equation at plane j. -/
def part (F : CliffordAlgebra (form A) →ₐ[ℂ] End ℂ X)
    (e : PairedAxes r A) (θ : Fin r → ℂ) (P : Finset (Fin r)) (j : Fin r) (z : ℂ) :=
  polarization F e θ P ⊓ LinearMap.ker (planeOp F e z j)

theorem extra :
    polarization F e θ (insert j P) = part F e θ P j (θ j) := by
  ext x
  exact (show (∀ i ∈ insert j P, planeOp F e (θ i) i x = 0) ↔
    (∀ i ∈ P, planeOp F e (θ i) i x = 0) ∧ planeOp F e (θ j) j x = 0 by
    simp [and_comm])

theorem preserved (hj : j ∉ P) {s : X} (hs : s ∈ polarization F e θ P) :
    firstAxis F e j s ∈ polarization F e θ P :=
  fun i hi ↦ plane_axis F e (by rintro rfl; contradiction) (hs i hi)

theorem part_preserved (hj : j ∉ P) {s : X} {z : ℂ} (hs : s ∈ part F e θ P j z) :
    firstAxis F e j s ∈ part F e θ P j (-z) :=
  ⟨preserved hj hs.1, plane_switch F e hs.2⟩

/-- The two rotation spaces on the new plane are isomorphic. -/
def switch (hj : j ∉ P) (z : ℂ) :
    part F e θ P j z ≃ₗ[ℂ] part F e θ P j (-z) where
  toFun x := ⟨_, part_preserved hj x.property⟩
  invFun y := ⟨-firstAxis F e j y.val, Submodule.neg_mem _ (by
    simpa only [neg_neg] using part_preserved hj y.property)⟩
  left_inv x := Subtype.ext (by change -firstAxis F e j (firstAxis F e j x.val) = x.val
                                rw [firstAxis, coordinate_square_apply, neg_neg])
  right_inv y := Subtype.ext (by change firstAxis F e j (-firstAxis F e j y.val) = y.val
                                 rw [map_neg, firstAxis, coordinate_square_apply, neg_neg])
  map_add' x y := Subtype.ext (map_add (firstAxis F e j) _ _)
  map_smul' a x := Subtype.ext (map_smul (firstAxis F e j) _ _)

theorem disjoint (z : ℂ) : Disjoint (part F e θ P j z) (part F e θ P j (-z)) := by
  refine Submodule.disjoint_def.mpr fun x hx hy ↦ ?_
  have he : planeOp F e z j (planeOp F e (-z) j x) = (-4 : ℂ) • x :=
    plane_pair F e hx.2
  rw [show planeOp F e (-z) j x = 0 from hy.2, map_zero] at he
  exact (smul_eq_zero.mp he.symm).resolve_left (by norm_num)

theorem sum (hj : j ∉ P) {z : ℂ} (hz : z*z = -1) :
    part F e θ P j z ⊔ part F e θ P j (-z) = polarization F e θ P := by
  refine le_antisymm (sup_le inf_le_left inf_le_left) ?_
  intro x hx
  let v := (-1/2 : ℂ) • firstAxis F e j x
  have hv : v ∈ polarization F e θ P := Submodule.smul_mem _ _ (preserved hj hx)
  have mem (a : ℂ) (ha : a*a = -1) : planeOp F e a j v ∈ part F e θ P j a :=
    ⟨fun i hi ↦ plane_orthogonal F e (by rintro rfl; contradiction) (hv i hi) a,
      isotropic_sq F (by simp [e.injective.eq_iff]) ha v⟩
  refine Submodule.mem_sup.mpr ⟨_,mem z hz,_,mem (-z) (by rw [neg_mul_neg,hz]),?_⟩
  simp only [planeOp, isotropic, LinearMap.add_apply, LinearMap.smul_apply, v, firstAxis,
    map_smul, coordinate_square_apply]
  module

end polarization
end ClassicalFPP.SectionSeven
