import ClassicalFPP.RationalCochainAction
import ClassicalFPP.CochainCoefficientExactness

noncomputable section

open ClassicalFPP.RationalComodule TauCeti.Comodule WithConv
open scoped TensorProduct

namespace ClassicalFPP.LieCochain

variable {B N V W : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup N] [Module ℂ N] [FiniteDimensional ℂ N]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Postcomposition on alternating cochains is rational for any rational
map of coefficients. -/
theorem cochainPostcompose_colinear (hB : AlgebraicPointsSeparate B)
    (cN : TauCeti.Comodule ℂ B N) (cV : TauCeti.Comodule ℂ B V)
    (cW : TauCeti.Comodule ℂ B W)
    (f : V →ₗ[ℂ] W) (hf : (f.rTensor B).comp cV.coact = cW.coact.comp f) (n : ℕ) :
    ((f.compAlternatingMapₗ ℂ).rTensor B).comp (cochainComodule cN cV hB n).coact =
      (cochainComodule cN cW hB n).coact.comp (f.compAlternatingMapₗ ℂ) := by
  apply colinear_of_algebraicPoints hB
  intro p u
  apply AlternatingMap.ext
  intro v
  let q := toConv p
  change f (atPoint q.ofConv (cochainComodule cN cV hB n) u v) =
    atPoint q.ofConv (cochainComodule cN cW hB n) (f.compAlternatingMap u) v
  rw [cochainComodule_atPoint, cochainComodule_atPoint]
  exact (atPoint_natural q.ofConv f hf _).symm

omit [FiniteDimensional ℂ N] in
theorem cochainPostcompose_injective (f : V →ₗ[ℂ] W) (hf : Function.Injective f) (n : ℕ) :
    Function.Injective (f.compAlternatingMapₗ ℂ : Cochain N V n →ₗ[ℂ] Cochain N W n) := by
  intro u v huv
  apply AlternatingMap.ext
  intro x
  exact hf (DFunLike.congr_fun huv x)

/-- A rational map of coefficients induces postcomposition on alternating cochains. -/
def cochainPostcompose (hB : AlgebraicPointsSeparate B) (cN : TauCeti.Comodule ℂ B N)
    [cV : TauCeti.Comodule ℂ B V] [cW : TauCeti.Comodule ℂ B W] (f : Hom ℂ B V W) (n : ℕ) :
    let _ := cochainComodule cN cV hB n
    let _ := cochainComodule cN cW hB n
    Hom ℂ B (Cochain N V n) (Cochain N W n) := by
  let _ := cochainComodule cN cV hB n
  let _ := cochainComodule cN cW hB n
  exact ⟨f.toLinearMap.compAlternatingMapₗ ℂ,
    cochainPostcompose_colinear hB cN cV cW f.toLinearMap f.map_coact n⟩

@[simp] theorem cochainPostcompose_apply (hB : AlgebraicPointsSeparate B)
    (cN : TauCeti.Comodule ℂ B N) [cV : TauCeti.Comodule ℂ B V]
    [cW : TauCeti.Comodule ℂ B W] (f : Hom ℂ B V W) (n : ℕ)
    (p : Cochain N V n) (x : Fin n → N) :
    cochainPostcompose hB cN f n p x = f (p x) := rfl

variable (ρ : N →ₗ[ℂ] Module.End ℂ V) (σ : N →ₗ[ℂ] Module.End ℂ W)
  (b : N →ₗ[ℂ] N →ₗ[ℂ] N)

omit [FiniteDimensional ℂ N] in
/-- Postcomposition with an intertwiner commutes with the alternating-cochain differential. -/
theorem differential_postcompose (hb : ∀ x y, b y x = -b x y) (f : V →ₗ[ℂ] W) (hf : ∀ x v, f (ρ x v) = σ x (f v))
    (n : ℕ) (p : Cochain N V n) :
    f.compAlternatingMap (differential ρ b n p) =
      differential σ b n (f.compAlternatingMap p) := by
  have h := differential_natural σ b ρ b hb hb LinearMap.id f (fun _ _ ↦ rfl)
    (fun x v ↦ hf x v) p
  rw [AlternatingMap.compLinearMap_id] at h
  exact h

end ClassicalFPP.LieCochain
