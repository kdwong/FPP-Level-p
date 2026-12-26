import ClassicalFPP.RationalCochainFiltration
import ClassicalFPP.TransverseCochainKernel

noncomputable section

open ClassicalFPP.RationalComodule WithConv
open scoped TensorProduct

namespace ClassicalFPP.LieCochain

variable {B W N V : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [AddCommGroup N] [Module ℂ N] [FiniteDimensional ℂ N]
  [AddCommGroup V] [Module ℂ V]
  (L : Submodule ℂ W) (i : N →ₗ[ℂ] W) (s : (W ⧸ L) →ₗ[ℂ] W)
  (dW : TauCeti.Comodule ℂ B W) (dN : TauCeti.Comodule ℂ B N)
  (dT : TauCeti.Comodule ℂ B (W ⧸ L)) (c : TauCeti.Comodule ℂ B V)
  (hB : AlgebraicPointsSeparate B)
  (hq : (L.mkQ.rTensor B).comp dW.coact = dT.coact.comp L.mkQ)
  (hi : (i.rTensor B).comp dN.coact = dW.coact.comp i)
  (hL : ∀ x, i x ∈ L) (hs : ∀ y, L.mkQ (s y) = y)

local instance restrictionExteriorFinite (r : ℕ) : FiniteDimensional ℂ (⋀[ℂ]^r (W ⧸ L)) :=
  Module.Finite.of_basis ((Module.finBasis ℂ (W ⧸ L)).exteriorPower r)

include hq hi hL hs in
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On a transverse filtration term, mixed restriction is equivariant even for a
quotient section that is not equivariant. The discrepancy of sections is killed by the filtration. -/
theorem mixedCochainRestriction_atPoint (a r : ℕ) (p : WithConv (B →ₐ[ℂ] ℂ))
    (f : Cochain W V (a + r)) (hf : f ∈ transverseCochainFiltration L (a + r) r) :
    mixedCochainRestriction i s a r (atPoint p.ofConv (cochainComodule dW c hB (a + r)) f) =
      atPoint p.ofConv
        (cochainComodule dN (homComodule (exteriorPowerComodule dT r) c hB) hB a)
        (mixedCochainRestriction i s a r f) := by
  apply AlternatingMap.ext
  intro x
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro y
  change mixedCochainRestriction i s a r
      (atPoint p.ofConv (cochainComodule dW c hB (a + r)) f) x (exteriorPower.ιMulti ℂ r y) =
    atPoint p.ofConv
      (cochainComodule dN (homComodule (exteriorPowerComodule dT r) c hB) hB a)
      (mixedCochainRestriction i s a r f) x (exteriorPower.ιMulti ℂ r y)
  rw [mixedCochainRestriction_apply, cochainComodule_atPoint, cochainComodule_atPoint]
  change atPoint p.ofConv c (f ((atPoint (p⁻¹).ofConv dW) ∘ Fin.append (i ∘ x) (s ∘ y))) =
    atPoint p.ofConv (homComodule (exteriorPowerComodule dT r) c hB)
      (mixedCochainRestriction i s a r f ((atPoint (p⁻¹).ofConv dN) ∘ x))
        (exteriorPower.ιMulti ℂ r y)
  rw [homComodule_atPoint, exteriorPower_atPoint, exteriorPower.map_apply_ιMulti,
    mixedCochainRestriction_apply]
  apply congrArg (atPoint p.ofConv c)
  have hv : (atPoint (p⁻¹).ofConv dW) ∘ Fin.append (i ∘ x) (s ∘ y) =
      Fin.append (i ∘ (atPoint (p⁻¹).ofConv dN) ∘ x) ((atPoint (p⁻¹).ofConv dW) ∘ s ∘ y) := by
    funext k
    refine Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) k
    · simp only [Function.comp_apply, Fin.append_left]
      exact atPoint_natural (p⁻¹).ofConv i hi (x l)
    · simp only [Function.comp_apply, Fin.append_right]
  rw [hv]
  let xL : Fin a → L := fun k ↦ ⟨i (atPoint (p⁻¹).ofConv dN (x k)), hL _⟩
  have h := mixed_tuple_of_quotient_representatives L s hs f hf xL
    ((atPoint (p⁻¹).ofConv dW) ∘ s ∘ y)
  have hqy (k : Fin r) : L.mkQ (atPoint (p⁻¹).ofConv dW (s (y k))) =
      atPoint (p⁻¹).ofConv dT (y k) := by
    rw [← atPoint_natural (p⁻¹).ofConv L.mkQ hq, hs]
  simpa only [xL, Function.comp_def, hqy, Submodule.subtype_apply] using h

include hq hi hL hs in
set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Invariant filtered cochains have invariant mixed restrictions. -/
theorem mixedCochainRestriction_invariant (a r : ℕ) (f : Cochain W V (a + r))
    (hf : f ∈ transverseCochainFiltration L (a + r) r)
    (hinv : (cochainComodule dW c hB (a + r)).coact f = f ⊗ₜ[ℂ] (1 : B)) :
    let g := mixedCochainRestriction i s a r f
    (cochainComodule dN (homComodule (exteriorPowerComodule dT r) c hB) hB a).coact g =
      g ⊗ₜ[ℂ] (1 : B) := by
  intro g
  apply tensor_eq_of_algebraicPoints hB
  intro p
  rw [LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply, map_one, one_smul]
  change atPoint p (cochainComodule dN (homComodule (exteriorPowerComodule dT r) c hB) hB a) g = g
  have hpoint : atPoint p (cochainComodule dW c hB (a + r)) f = f := by
    change LinearMap.tensorComponent p.toLinearMap ((cochainComodule dW c hB (a + r)).coact f) = f
    rw [hinv, LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply, map_one, one_smul]
  have he := mixedCochainRestriction_atPoint L i s dW dN dT c hB hq hi hL hs a r (toConv p) f hf
  rw [hpoint] at he
  exact he.symm

include hq hi hL hs in
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Mixed restriction is colinear on every rational subspace of the indicated filtration term. -/
theorem mixedCochainRestriction_colinear_on_subcomodule (a r : ℕ)
    (S : letI := cochainComodule dW c hB (a + r)
      TauCeti.Subcomodule ℂ B (Cochain W V (a + r)))
    (hS : letI := cochainComodule dW c hB (a + r)
      S.carrier ≤ transverseCochainFiltration L (a + r) r) :
    letI := cochainComodule dW c hB (a + r)
    let R := (mixedCochainRestriction i s a r).comp S.carrier.subtype
    (R.rTensor B).comp S.instComodule.coact =
      (cochainComodule dN (homComodule (exteriorPowerComodule dT r) c hB) hB a).coact.comp R := by
  let _ := cochainComodule dW c hB (a + r)
  let _ := S.instComodule
  let R := (mixedCochainRestriction i s a r).comp S.carrier.subtype
  change (R.rTensor B).comp S.instComodule.coact =
    (cochainComodule dN (homComodule (exteriorPowerComodule dT r) c hB) hB a).coact.comp R
  apply colinear_of_algebraicPoints hB
  intro p f
  have he : atPoint p (cochainComodule dW c hB (a + r)) f.val =
      (atPoint p S.instComodule f).val :=
    atPoint_natural p S.carrier.subtype S.subtype.map_coact f
  change mixedCochainRestriction i s a r (atPoint p S.instComodule f).val =
    atPoint p (cochainComodule dN (homComodule (exteriorPowerComodule dT r) c hB) hB a)
      (mixedCochainRestriction i s a r f.val)
  rw [← he]
  exact mixedCochainRestriction_atPoint L i s dW dN dT c hB hq hi hL hs a r
    (toConv p) f.val (hS f.property)

end ClassicalFPP.LieCochain
