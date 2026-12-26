import ClassicalFPP.RationalInvariantHom
import ClassicalFPP.RationalExteriorPower
import ClassicalFPP.LieCochainNaturality
import ClassicalFPP.CompactHomAveraging

noncomputable section

open ClassicalFPP.RationalComodule WithConv
open scoped TensorProduct

namespace ClassicalFPP.LieCochain

variable {B N V : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup N] [Module ℂ N] [FiniteDimensional ℂ N]
  [AddCommGroup V] [Module ℂ V]
  (d : TauCeti.Comodule ℂ B N) (c : TauCeti.Comodule ℂ B V)
  (hB : AlgebraicPointsSeparate B)

local notation "Points" => WithConv (B →ₐ[ℂ] ℂ)

local instance rationalCochainExteriorFinite (n : ℕ) : FiniteDimensional ℂ (⋀[ℂ]^n N) :=
  Module.Finite.of_basis ((Module.finBasis ℂ N).exteriorPower n)

/-- The rational conjugation coaction on alternating cochains of a finite-dimensional space. -/
abbrev cochainComodule (n : ℕ) : TauCeti.Comodule ℂ B (Cochain N V n) :=
  transport (homComodule (exteriorPowerComodule d n) c hB)
    (exteriorPower.alternatingMapLinearEquiv : Cochain N V n ≃ₗ[ℂ] ((⋀[ℂ]^n N) →ₗ[ℂ] V))

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
theorem cochainComodule_atPoint (p : Points) (n : ℕ) (f : Cochain N V n) :
    atPoint p.ofConv (cochainComodule d c hB n) f =
      (atPoint p.ofConv c).compAlternatingMap (f.compLinearMap (atPoint (p⁻¹).ofConv d)) := by
  let E : Cochain N V n ≃ₗ[ℂ] ((⋀[ℂ]^n N) →ₗ[ℂ] V) := exteriorPower.alternatingMapLinearEquiv
  let _ := homComodule (exteriorPowerComodule d n) c hB
  let _ := cochainComodule d c hB n
  have he := (atPoint_natural p.ofConv E.toLinearMap
    (transportHom (homComodule (exteriorPowerComodule d n) c hB) E).map_coact f).symm
  apply AlternatingMap.ext
  intro v
  have h : exteriorPower.alternatingMapLinearEquiv
      (atPoint p.ofConv (cochainComodule d c hB n) f) (exteriorPower.ιMulti ℂ n v) =
      atPoint p.ofConv (homComodule (exteriorPowerComodule d n) c hB)
        (exteriorPower.alternatingMapLinearEquiv f) (exteriorPower.ιMulti ℂ n v) :=
    congrArg (fun F : (⋀[ℂ]^n N) →ₗ[ℂ] V ↦ F (exteriorPower.ιMulti ℂ n v)) he
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti] at h
  rw [homComodule_atPoint, exteriorPower_atPoint, exteriorPower.map_apply_ιMulti,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti] at h
  exact h

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
/-- Invariant rational cochains are precisely the pointwise equivariant alternating maps. -/
theorem cochainComodule_invariant_iff (n : ℕ) (f : Cochain N V n) :
    (cochainComodule d c hB n).coact f = f ⊗ₜ[ℂ] (1 : B) ↔
      ∀ (p : Points) (v : Fin n → N),
        atPoint p.ofConv c (f v) = f (fun k ↦ atPoint p.ofConv d (v k)) := by
  constructor
  · intro hf p v
    have hp : atPoint p.ofConv (cochainComodule d c hB n) f = f := by
      change LinearMap.tensorComponent p.ofConv.toLinearMap
        ((cochainComodule d c hB n).coact f) = f
      rw [hf, LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply, map_one, one_smul]
    have h := congrArg (fun g : Cochain N V n ↦ g (fun k ↦ atPoint p.ofConv d (v k)))
      (cochainComodule_atPoint d c hB p n f)
    rw [hp] at h
    change f (fun k ↦ atPoint p.ofConv d (v k)) =
      atPoint p.ofConv c (f (fun k ↦ atPoint (p⁻¹).ofConv d (atPoint p.ofConv d (v k)))) at h
    simp only [← atPoint_convMul, inv_mul_cancel, atPoint_convOne] at h
    exact h.symm
  · intro hf
    apply tensor_eq_of_algebraicPoints hB
    intro p
    rw [LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply, map_one, one_smul]
    change atPoint p (cochainComodule d c hB n) f = f
    apply AlternatingMap.ext
    intro v
    let t : Points := toConv p
    have he := hf t (fun k ↦ atPoint (t⁻¹).ofConv d (v k))
    simp only [← atPoint_convMul, mul_inv_cancel, atPoint_convOne] at he
    exact (congrArg (fun g : Cochain N V n ↦ g v) (cochainComodule_atPoint d c hB t n f)).trans he

variable (ρ : N →ₗ[ℂ] Module.End ℂ V) (b : N →ₗ[ℂ] N →ₗ[ℂ] N)
  (hskew : ∀ x y, b y x = -b x y)
  (hb : ∀ (p : WithConv (B →ₐ[ℂ] ℂ)) (x y : N),
    atPoint p.ofConv d (b x y) = b (atPoint p.ofConv d x) (atPoint p.ofConv d y))
  (hρ : ∀ (p : WithConv (B →ₐ[ℂ] ℂ)) (x : N) (v : V),
    atPoint p.ofConv c (ρ x v) = ρ (atPoint p.ofConv d x) (atPoint p.ofConv c v))

include hskew hb hρ

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Chevalley–Eilenberg coboundary is colinear when bracket and action are covariant. -/
theorem cochainComodule_differential_colinear (n : ℕ) :
    ((differential ρ b n).rTensor B).comp (cochainComodule d c hB n).coact =
      (cochainComodule d c hB (n + 1)).coact.comp (differential ρ b n) := by
  apply colinear_of_algebraicPoints hB
  intro p f
  let t : Points := toConv p
  change differential ρ b n (atPoint t.ofConv (cochainComodule d c hB n) f) =
    atPoint t.ofConv (cochainComodule d c hB (n + 1)) (differential ρ b n f)
  rw [cochainComodule_atPoint, cochainComodule_atPoint]
  apply (differential_natural ρ b ρ b hskew hskew (atPoint (t⁻¹).ofConv d)
    (atPoint t.ofConv c) (hb (t⁻¹)) ?_ f).symm
  intro x v
  rw [hρ, ← atPoint_convMul, mul_inv_cancel, atPoint_convOne]

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Ordinary exactness gives invariant primitives under normalized compact averaging. -/
theorem exists_invariant_cochain_primitive
    (integral : WithConv (B →ₗ[ℂ] ℂ)) (hIntegral : CompactHecke.IsLeftIntegral integral)
    (h₁ : integral (1 : B) = 1) (n : ℕ)
    (hex : Function.Exact (differential ρ b n) (differential ρ b (n + 1)))
    (f : Cochain N V (n + 1))
    (hf : (cochainComodule d c hB (n + 1)).coact f = f ⊗ₜ[ℂ] (1 : B))
    (hz : differential ρ b (n + 1) f = 0) :
    ∃ g : Cochain N V n, (cochainComodule d c hB n).coact g = g ⊗ₜ[ℂ] (1 : B) ∧
      differential ρ b n g = f :=
  CompactHecke.exists_invariant_preimage_of_mem_range (cochainComodule d c hB n)
    (cochainComodule d c hB (n + 1)) hB integral hIntegral h₁ (differential ρ b n)
    (cochainComodule_differential_colinear d c hB ρ b hskew hb hρ n) f hf ((hex f).mp hz)

end ClassicalFPP.LieCochain
