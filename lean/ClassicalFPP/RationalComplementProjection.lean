import SharedGK.Modules.Basic
import ClassicalFPP.RationalComoduleExact

/-! Equivariance of a projection along two rationally stable summands. -/

noncomputable section

open TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.RationalComodule

universe u

variable {B V W U : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U]

/-- A linear projection is rationally equivariant when its two summands
are rationally stable and its restrictions are the identity and zero. -/
theorem projection_equivariant_of_complement
    (dV : TauCeti.Comodule ℂ B V)
    (dW : TauCeti.Comodule ℂ B W)
    (dU : TauCeti.Comodule ℂ B U)
    (j : W →ₗ[ℂ] V) (k : U →ₗ[ℂ] V) (p : V →ₗ[ℂ] W)
    (hj : (j.rTensor B).comp dW.coact = dV.coact.comp j)
    (hk : (k.rTensor B).comp dU.coact = dV.coact.comp k)
    (hpj : p.comp j = LinearMap.id)
    (hpk : p.comp k = 0)
    (hsum : ∀ v : V, ∃ w : W, ∃ u : U, v = j w + k u) :
    (p.rTensor B).comp dV.coact = dW.coact.comp p := by
  have hcompj (t : W ⊗[ℂ] B) : (p.rTensor B) ((j.rTensor B) t) = t := by
    rw [← LinearMap.rTensor_comp_apply, hpj, LinearMap.rTensor_id_apply]
  have hcompk (t : U ⊗[ℂ] B) : (p.rTensor B) ((k.rTensor B) t) = 0 := by
    rw [← LinearMap.rTensor_comp_apply, hpk, LinearMap.rTensor_zero, LinearMap.zero_apply]
  apply LinearMap.ext
  intro v
  obtain ⟨w, u, hv⟩ := hsum v
  have hjw : p (j w) = w := LinearMap.congr_fun hpj w
  have hku : p (k u) = 0 := LinearMap.congr_fun hpk u
  have hpv : p v = w := by rw [hv, map_add, hjw, hku, add_zero]
  have h1 := LinearMap.congr_fun hj w
  have h2 := LinearMap.congr_fun hk u
  simp only [LinearMap.comp_apply] at h1 h2
  change (p.rTensor B) (dV.coact v) = dW.coact (p v)
  calc
    (p.rTensor B) (dV.coact v) =
        (p.rTensor B) (dV.coact (j w + k u)) := by rw [← hv]
    _ = dW.coact w := by
      rw [map_add, ← h1, ← h2, map_add, hcompj, hcompk, add_zero]
    _ = dW.coact (p v) := by rw [hpv]

end ClassicalFPP.RationalComodule
