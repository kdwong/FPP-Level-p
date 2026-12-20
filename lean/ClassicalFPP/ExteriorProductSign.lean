import ClassicalFPP.ExteriorVolumeDuality
import Mathlib.LinearAlgebra.CliffordAlgebra.Prod
import Mathlib.Data.Complex.Basic

noncomputable section

namespace ClassicalFPP

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- Interchanging homogeneous exterior factors contributes their Koszul sign. -/
theorem exteriorAlgebra_mul_swap {a c : ℕ} (x : ⋀[ℂ]^a W) (y : ⋀[ℂ]^c W) :
    (x : ExteriorAlgebra ℂ W) * (y : ExteriorAlgebra ℂ W) =
      (-1 : ℂ) ^ (a * c) • ((y : ExteriorAlgebra ℂ W) * (x : ExteriorAlgebra ℂ W)) := by
  have hx : (x : ExteriorAlgebra ℂ W) ∈
      CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) (a : ZMod 2) :=
    Submodule.mem_iSup_of_mem ⟨a, rfl⟩ x.property
  have hy : (y : ExteriorAlgebra ℂ W) ∈
      CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) (c : ZMod 2) :=
    Submodule.mem_iSup_of_mem ⟨c, rfl⟩ y.property
  have h := CliffordAlgebra.map_mul_map_of_isOrtho_of_mem_evenOdd
    (QuadraticMap.Isometry.id (0 : QuadraticForm ℂ W))
    (QuadraticMap.Isometry.id (0 : QuadraticForm ℂ W)) (fun _ _ ↦ .all _ _)
    (x : ExteriorAlgebra ℂ W) (y : ExteriorAlgebra ℂ W) hx hy
  simp only [CliffordAlgebra.map_id, AlgHom.id_apply, ← Nat.cast_mul,
    uzpow_natCast, Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg,
    Units.val_one] at h
  rw [← Int.cast_smul_eq_zsmul ℂ, Int.cast_pow, Int.cast_neg, Int.cast_one] at h
  simpa only [Nat.mul_comm c a] using h

/-- Interchanging two exterior factors of the same degree contributes the
usual Koszul sign. -/
theorem wedgeProduct_sameDegree_swap (n : ℕ) (x y : ⋀[ℂ]^n W) :
    wedgeProduct x y = (-1 : ℂ) ^ (n * n) • wedgeProduct y x :=
  Subtype.ext (exteriorAlgebra_mul_swap x y)


end ClassicalFPP
