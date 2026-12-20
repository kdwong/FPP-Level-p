import ClassicalFPP.ExteriorVolumeDuality
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP

variable {U V W : Type*} [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

@[simp] theorem wedgeProduct_ιMulti {n m : ℕ} (v : Fin n → W) (w : Fin m → W) :
    wedgeProduct (exteriorPower.ιMulti ℂ n v) (exteriorPower.ιMulti ℂ m w) =
      exteriorPower.ιMulti ℂ (n + m) (Fin.append v w) := by
  apply Subtype.ext
  exact ExteriorAlgebra.ιMulti_mul_ιMulti (R := ℂ) v w

/-- The canonical exterior product for a specified direct-sum identification. -/
def exteriorSumMap (E : (U × V) ≃ₗ[ℂ] W) (n m : ℕ) :
    (⋀[ℂ]^n U) ⊗[ℂ] (⋀[ℂ]^m V) →ₗ[ℂ] (⋀[ℂ]^(n + m) W) :=
  TensorProduct.lift ((wedgeProduct (F := ℂ) (W := W) (j := n) (k := m)).compl₁₂
    (exteriorPower.map n (E.toLinearMap.comp (LinearMap.inl ℂ U V)))
    (exteriorPower.map m (E.toLinearMap.comp (LinearMap.inr ℂ U V))))

@[simp] theorem exteriorSumMap_tmul (E : (U × V) ≃ₗ[ℂ] W) (n m : ℕ)
    (x : ⋀[ℂ]^n U) (y : ⋀[ℂ]^m V) :
    exteriorSumMap E n m (x ⊗ₜ[ℂ] y) =
      wedgeProduct (exteriorPower.map n (E.toLinearMap.comp (LinearMap.inl ℂ U V)) x)
        (exteriorPower.map m (E.toLinearMap.comp (LinearMap.inr ℂ U V)) y) := rfl

@[simp] theorem exteriorSumMap_ιMulti (E : (U × V) ≃ₗ[ℂ] W) (n m : ℕ)
    (v : Fin n → U) (w : Fin m → V) :
    exteriorSumMap E n m (exteriorPower.ιMulti ℂ n v ⊗ₜ[ℂ] exteriorPower.ιMulti ℂ m w) =
      exteriorPower.ιMulti ℂ (n + m) (Fin.append (fun i ↦ E (v i, 0)) (fun i ↦ E (0, w i))) := by
  rw [exteriorSumMap_tmul, exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti,
    wedgeProduct_ιMulti]
  rfl

variable [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

local instance directSumExteriorFinite {A : Type*} [AddCommGroup A] [Module ℂ A]
    [FiniteDimensional ℂ A] (n : ℕ) : FiniteDimensional ℂ (⋀[ℂ]^n A) :=
  Module.Finite.of_basis ((Module.finBasis ℂ A).exteriorPower n)

local instance directSumExteriorTensorAddCommGroup (n m : ℕ) :
    AddCommGroup ((⋀[ℂ]^n U) ⊗[ℂ] (⋀[ℂ]^m V)) := TensorProduct.addCommGroup

set_option backward.isDefEq.respectTransparency false in
/-- Exterior multiplication identifies the two determinant lines with the determinant
of their direct sum. The forward map is independent of the bases used to prove bijectivity. -/
def exteriorSumEquivOfBases {n m : ℕ} (E : (U × V) ≃ₗ[ℂ] W)
    (bU : Module.Basis (Fin n) ℂ U) (bV : Module.Basis (Fin m) ℂ V) :
    ((⋀[ℂ]^n U) ⊗[ℂ] (⋀[ℂ]^m V)) ≃ₗ[ℂ] (⋀[ℂ]^(n + m) W) := by
  letI : FiniteDimensional ℂ ((⋀[ℂ]^n U) ⊗[ℂ] (⋀[ℂ]^m V)) :=
    Module.Finite.of_basis (((Module.finBasis ℂ U).exteriorPower n).tensorProduct
      ((Module.finBasis ℂ V).exteriorPower m))
  let F := exteriorSumMap E n m
  let b : Module.Basis (Fin (n + m)) ℂ W := ((bU.prod bV).map E).reindex finSumFinEquiv
  have hb : (b : Fin (n + m) → W) =
      Fin.append (fun i ↦ E (bU i, 0)) (fun i ↦ E (0, bV i)) := by
    funext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simp [b, Module.Basis.reindex_apply, Module.Basis.map_apply, Module.Basis.prod_apply]
    · simp [b, Module.Basis.reindex_apply, Module.Basis.map_apply, Module.Basis.prod_apply]
  let z := exteriorPower.ιMulti ℂ n bU ⊗ₜ[ℂ] exteriorPower.ιMulti ℂ m bV
  let Ω := exteriorPower.alternatingMapLinearEquiv b.det
  have hΩ : Ω (F z) = 1 := by
    change exteriorPower.alternatingMapLinearEquiv b.det
      (exteriorSumMap E n m (exteriorPower.ιMulti ℂ n bU ⊗ₜ[ℂ] exteriorPower.ιMulti ℂ m bV)) = 1
    rw [exteriorSumMap_ιMulti, ← hb, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
      Module.Basis.det_self]
  have hU : Module.finrank ℂ U = n := by simpa using Module.finrank_eq_card_basis bU
  have hV : Module.finrank ℂ V = m := by simpa using Module.finrank_eq_card_basis bV
  have hW : Module.finrank ℂ W = n + m := E.finrank_eq.symm.trans (by rw [Module.finrank_prod, hU, hV])
  have hs : Module.finrank ℂ ((⋀[ℂ]^n U) ⊗[ℂ] (⋀[ℂ]^m V)) = 1 := by
    rw [Module.finrank_tensorProduct, exteriorPower.finrank_eq, exteriorPower.finrank_eq,
      hU, hV, Nat.choose_self, Nat.choose_self, one_mul]
  have ht : Module.finrank ℂ (⋀[ℂ]^(n + m) W) = 1 := by
    rw [exteriorPower.finrank_eq, hW, Nat.choose_self]
  let g : Module.Dual ℂ ((⋀[ℂ]^n U) ⊗[ℂ] (⋀[ℂ]^m V)) := Ω.comp F
  have hg : g ≠ 0 := by
    intro hzero
    have hz := LinearMap.congr_fun hzero z
    change Ω (F z) = 0 at hz
    exact one_ne_zero (hΩ.symm.trans hz)
  have hgs : Function.Surjective g :=
    LinearMap.range_eq_top.mp (Module.Dual.range_eq_top_of_ne_zero hg)
  have hgi : Function.Injective g :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := g)
      (by rw [hs, Module.finrank_self])).mpr hgs
  have hi : Function.Injective F := fun x y h ↦ hgi (congrArg Ω h)
  exact LinearEquiv.ofBijective F ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := F) (hs.trans ht.symm)).mp hi⟩

@[simp] theorem exteriorSumEquivOfBases_apply {n m : ℕ} (E : (U × V) ≃ₗ[ℂ] W)
    (bU : Module.Basis (Fin n) ℂ U) (bV : Module.Basis (Fin m) ℂ V)
    (z : (⋀[ℂ]^n U) ⊗[ℂ] (⋀[ℂ]^m V)) :
    exteriorSumEquivOfBases E bU bV z = exteriorSumMap E n m z := rfl

end ClassicalFPP
