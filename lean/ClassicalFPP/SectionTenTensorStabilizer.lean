import ClassicalFPP.SectionTenTensorQuotient
import ClassicalFPP.RationalVectorStabilizerHopf

/-! The stabilizer of a vector supported in the first factor of a direct sum. -/
noncomputable section
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionTen

variable {A B C D E : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  [CommRing C] [Algebra ℂ C] [CommRing D] [Algebra ℂ D] [CommRing E] [Algebra ℂ E]
  (e : A ⊗[ℂ] B ≃ₐ[ℂ] C) (d : D ⊗[ℂ] B ≃ₐ[ℂ] E) (p : A →ₐ[ℂ] D) (hp : Function.Surjective p)
  (f : C →ₐ[ℂ] E) (hf : ∀ x y, f (e (x ⊗ₜ[ℂ] y)) = d (p x ⊗ₜ[ℂ] y))

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (X : V →ₗ[ℂ] V ⊗[ℂ] A) (Y : W →ₗ[ℂ] W ⊗[ℂ] C)
  (i : A →ₐ[ℂ] C) (j : V →ₗ[ℂ] W) (hj : Function.Injective j)
  (v : V) (hY : Y (j v) = TensorProduct.map j i.toLinearMap (X v))

include hj hY in
theorem stabilizer_first_iff {S : Type} [CommRing S] [Algebra ℂ S] (φ : C →ₐ[ℂ] S) :
    rationalStabilizerIdeal Y (j v) ≤ RingHom.ker φ.toRingHom ↔
      rationalStabilizerIdeal X v ≤ RingHom.ker (φ.comp i).toRingHom := by
  rw [rationalStabilizerIdeal_le_ker_iff,rationalStabilizerIdeal_le_ker_iff,hY]
  let _ := Module.Free.of_divisionRing ℂ S
  let _ := Module.Free.of_divisionRing ℂ W
  have hi : Function.Injective (TensorProduct.map j (LinearMap.id (R := ℂ) (M := S))) :=
    TensorProduct.map_injective_of_flat_flat _ _ hj Function.injective_id
  have h (x y : V ⊗[ℂ] S) : TensorProduct.map j (LinearMap.id (M := S) (R := ℂ)) x =
      TensorProduct.map j (LinearMap.id (M := S) (R := ℂ)) y ↔ x = y := hi.eq_iff
  rw [← h (TensorProduct.map LinearMap.id (φ.comp i).toLinearMap (X v))]
  simp only [TensorProduct.map_tmul,TensorProduct.map_map,
    LinearMap.id_comp,LinearMap.comp_id,AlgHom.comp_toLinearMap,LinearMap.id_apply]

include hp hf hj hY in
theorem tensor_stabilizer_ker (hi : ∀ x, e (x ⊗ₜ[ℂ] 1) = i x)
    (hk : RingHom.ker p.toRingHom = rationalStabilizerIdeal X v) :
    RingHom.ker f.toRingHom = rationalStabilizerIdeal Y (j v) := by
  have h {S : Type} [CommRing S] [Algebra ℂ S] (φ : C →ₐ[ℂ] S) :
      RingHom.ker f.toRingHom ≤ RingHom.ker φ.toRingHom ↔
        rationalStabilizerIdeal Y (j v) ≤ RingHom.ker φ.toRingHom := by
    rw [tensor_quotient_ker e d p hp f hf φ i hi,hk,stabilizer_first_iff X Y i j hj v hY]
  have g := h (Ideal.Quotient.mkₐ ℂ (rationalStabilizerIdeal Y (j v)))
  erw [Ideal.Quotient.mkₐ_ker ℂ (rationalStabilizerIdeal Y (j v))] at g
  exact le_antisymm (g.mpr le_rfl) ((h f).mp le_rfl)

end ClassicalFPP.SectionTen
