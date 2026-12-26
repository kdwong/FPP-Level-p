import ClassicalFPP.KoszulExteriorOperators
import ClassicalFPP.ExteriorVolumeDuality

/-! Appending the prescribed isotropic plane axes to an exterior column. -/

noncomputable section
open Module ClassicalFPP.LieCochain
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 265000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

variable {U V W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {j r : ℕ}

/-- Equality on all single left insertions implies equality on the
entire positive exterior degree. -/
theorem ext_insert {f g : (⋀[ℂ]^(j + 1) U) →ₗ[ℂ] V}
    (h : ∀ x u, f (exteriorInsertion x j u) = g (exteriorInsertion x j u)) : f = g := by
  apply LinearMap.ext_on (exteriorPower.ιMulti_span ℂ (j + 1) U)
  rintro _ ⟨v, rfl⟩
  have he := h (v 0) (exteriorPower.ιMulti ℂ j (Fin.tail v))
  rw [exteriorInsertion_apply, show Matrix.vecCons (v 0) (Fin.tail v) = v from
    Fin.cons_self_tail v] at he
  exact he

theorem insertion_coe (x : U) (v : ⋀[ℂ]^j U) :
    (exteriorInsertion x j v : ExteriorAlgebra ℂ U) =
      ExteriorAlgebra.ι ℂ x * v := by
  have h : (⋀[ℂ]^(j + 1) U).subtype.comp (exteriorInsertion x j) =
      (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x)).comp (⋀[ℂ]^j U).subtype := by
    apply LinearMap.ext_on (exteriorPower.ιMulti_span ℂ j U)
    rintro _ ⟨a, rfl⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, exteriorInsertion_apply,
      exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply, Matrix.cons_val_zero,
      LinearMap.mulLeft_apply]
    rfl
  exact LinearMap.congr_fun h v

theorem insert_natural (i : U →ₗ[ℂ] V) (x : U) (v : ⋀[ℂ]^j U) :
    exteriorPower.map (j + 1) i (exteriorInsertion x j v) =
      exteriorInsertion (i x) j (exteriorPower.map j i v) := by
  have h : (exteriorPower.map (j + 1) i).comp (exteriorInsertion x j) =
      (exteriorInsertion (i x) j).comp (exteriorPower.map j i) := by
    apply LinearMap.ext_on (exteriorPower.ιMulti_span ℂ j U)
    rintro _ ⟨a, rfl⟩
    rw [LinearMap.comp_apply, exteriorInsertion_apply, exteriorPower.map_apply_ιMulti,
      LinearMap.comp_apply, exteriorPower.map_apply_ιMulti, exteriorInsertion_apply]
    congr 1
    funext m
    cases m using Fin.cases <;> simp
  exact LinearMap.congr_fun h v

variable (i : U →ₗ[ℂ] V) (p : ⋀[ℂ]^r V)

/-- The real axes precede the prescribed plane axes. With this
ordering both exterior operations commute with adjoining the planes. -/
def fillColumn (j : ℕ) : (⋀[ℂ]^j U) →ₗ[ℂ] ⋀[ℂ]^(r + j) V :=
  let f := ((wedgeProduct.flip p).comp (exteriorPower.map j i))
  ((⋀[ℂ]^(j + r) V).subtype.comp f).codRestrict (⋀[ℂ]^(r + j) V) (by
    intro x
    rw [Nat.add_comm r j]
    exact (f x).property)

theorem fillColumn_coe (u : ⋀[ℂ]^j U) :
    (fillColumn i p j u : ExteriorAlgebra ℂ V) =
      (exteriorPower.map j i u : ExteriorAlgebra ℂ V) * p := rfl

theorem fillColumn_zero (u : ⋀[ℂ]^0 U) :
    fillColumn i p 0 u = exteriorPower.zeroEquiv ℂ U u • p := by
  have h : fillColumn i p 0 = (exteriorPower.zeroEquiv ℂ U).toLinearMap.smulRight p := by
    apply LinearMap.ext_on (exteriorPower.ιMulti_span ℂ 0 U)
    rintro _ ⟨a, rfl⟩
    change _ = exteriorPower.zeroEquiv ℂ U (exteriorPower.ιMulti ℂ 0 a) • p
    rw [exteriorPower.zeroEquiv_ιMulti, one_smul]
    apply Subtype.ext
    rw [fillColumn_coe, exteriorPower.map_apply_ιMulti, exteriorPower.ιMulti_apply_coe,
      ExteriorAlgebra.ιMulti_zero_apply, one_mul]
  exact LinearMap.congr_fun h u

theorem fillColumn_insert (x : U) (u : ⋀[ℂ]^j U) :
    fillColumn i p (j + 1) (exteriorInsertion x j u) =
      exteriorInsertion (i x) (r + j) (fillColumn i p j u) := by
  apply Subtype.ext
  rw [fillColumn_coe, insert_natural, insertion_coe, insertion_coe, fillColumn_coe, mul_assoc]

/-- Contraction against a real direction ignores every appended
plane vector. The hypothesis expresses this fact on their exterior
product alone. -/
theorem fillColumn_contract (d : Dual ℂ V)
    (hp : ∀ x, exteriorContraction d r (exteriorInsertion x r p) = d x • p)
    (j : ℕ) (u : ⋀[ℂ]^(j + 1) U) :
    exteriorContraction d (r + j) (fillColumn i p (j + 1) u) =
      fillColumn i p j (exteriorContraction (d.comp i) j u) := by
  suffices ∀ n, (exteriorContraction d (r + n)).comp (fillColumn i p (n + 1)) =
      (fillColumn i p n).comp (exteriorContraction (d.comp i) n) from LinearMap.congr_fun (this j) u
  intro n
  induction n with
  | zero =>
    apply ext_insert
    intro x v
    refine (congrArg (exteriorContraction d r) (fillColumn_insert i p x v)).trans ?_
    change exteriorContraction d r (exteriorInsertion (i x) r (fillColumn i p 0 v)) =
      fillColumn i p 0 (exteriorContraction (d.comp i) 0 (exteriorInsertion x 0 v))
    rw [exteriorContraction_insertion_zero, map_smul, fillColumn_zero]
    rw [map_smul, map_smul, hp, LinearMap.comp_apply, smul_comm]
  | succ n ih =>
    apply ext_insert
    intro x v
    have hv : exteriorContraction d (r + n) (fillColumn i p (n + 1) v) =
        fillColumn i p n (exteriorContraction (d.comp i) n v) := LinearMap.congr_fun ih v
    refine (congrArg (exteriorContraction d (r + n + 1)) (fillColumn_insert i p x v)).trans ?_
    refine (exteriorContraction_insertion d (i x) (fillColumn i p (n + 1) v)).trans ?_
    change _ = fillColumn i p (n + 1)
      (exteriorContraction (d.comp i) (n + 1) (exteriorInsertion x (n + 1) v))
    rw [exteriorContraction_insertion, map_sub, map_smul, LinearMap.comp_apply]
    apply congrArg₂ (· - ·) rfl
    exact (congrArg (exteriorInsertion (i x) (r + n)) hv).trans
      (fillColumn_insert i p x _).symm

theorem fillColumn_injective {ι : Type} [Fintype ι] (b : Basis ι ℂ U) (hn : p ≠ 0)
    (d : ι → Dual ℂ V) (hd : ∀ a, (d a).comp i = b.coord a)
    (hp : ∀ a x, exteriorContraction (d a) r (exteriorInsertion x r p) = d a x • p)
    (j : ℕ) : Function.Injective (fillColumn i p j) := by
  induction j with
  | zero =>
    intro u v h
    rw [fillColumn_zero, fillColumn_zero] at h
    exact (exteriorPower.zeroEquiv ℂ U).injective (smul_left_injective ℂ hn h)
  | succ j ih =>
    apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    have h (a : ι) : exteriorContraction (b.coord a) j u = 0 := by
      apply ih
      rw [map_zero, ← hd, ← fillColumn_contract i p _ (hp a), hu, map_zero]
    have hz := sum_exteriorInsertion_contraction b u
    simp only [h, map_zero, Finset.sum_const_zero] at hz
    exact (smul_eq_zero.mp hz.symm).resolve_left (by exact_mod_cast Nat.succ_ne_zero j)

end ClassicalFPP.SectionSix
