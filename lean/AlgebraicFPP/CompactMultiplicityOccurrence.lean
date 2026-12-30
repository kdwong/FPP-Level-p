import AlgebraicFPP.SimpleCompactNormalization

/-! A compact type of multiplicity one occurs. -/
noncomputable section
open scoped Classical TensorProduct
set_option autoImplicit false
namespace ClassicalFPP

theorem CompactType.OccursOnce.occurs {A V : Type} [CommRing A] [HopfAlgebra ℝ A]
    [AddCommGroup V] [Module ℂ V] {μ : CompactType A} {ρ : RationalRepresentation A V}
    (hm : μ.OccursOnce ρ) : μ.Occurs ρ := by
  letI := μ.action
  letI := ρ
  let W := TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A) (Fin μ.dim → ℂ) V
  letI : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℂ
  have he : Module.finrank ℂ W = 1 := hm
  letI : FiniteDimensional ℂ W := .of_finrank_eq_succ he
  obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank ℂ W by rw [he]; exact Nat.one_pos)
  refine ⟨f,fun e ↦ hf ?_⟩
  exact TauCeti.Comodule.Hom.ext fun v ↦ LinearMap.congr_fun e v

end ClassicalFPP
