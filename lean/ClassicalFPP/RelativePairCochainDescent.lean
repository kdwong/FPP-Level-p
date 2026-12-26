import ClassicalFPP.HorizontalCochainDescent
import ClassicalFPP.RationalCochainAction
import ClassicalFPP.RelativePairCochainKernel
import ClassicalFPP.PointRepresentation
import Mathlib.RepresentationTheory.Invariants

noncomputable section

open TauCeti.Comodule ClassicalFPP.RationalComodule WithConv
open scoped TensorProduct

namespace ClassicalFPP.LieCochain

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g]
  (H : LieSubalgebra ℂ g) (P : PairCoordinates B g) (Q : PairCoordinates B H)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp H.incl.toLinearMap)
  (hB : AlgebraicPointsSeparate B)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)
  (Y : GKModule.{u} P)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every horizontal invariant rational cochain is an actual algebraic-pair relative cochain. -/
theorem mem_relativePairCochains_of_horizontal_invariant {n : ℕ} (f : Cochain g Y.V n)
    (hhor : ∀ (v : Fin n → g) (k : Fin n), v k ∈ H → f v = 0)
    (hf : (cochainComodule P.adjoint Y.coaction hB n).coact f =
      f ⊗ₜ[ℂ] (1 : B)) :
    f ∈ relativePairCochains H P Q hP hi hB hinc hder Y n := by
  obtain ⟨s, hs⟩ := H.toSubmodule.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr H.toSubmodule.mkQ_surjective)
  have hsection (y : g ⧸ H.toSubmodule) : H.toSubmodule.mkQ (s y) = y :=
    LinearMap.congr_fun hs y
  let a := f.compLinearMap s
  have hfac := cochain_eq_pullback_of_horizontal H.toSubmodule s hsection f hhor
  have heval (v : Fin n → g) : f v = a (fun k ↦ H.toSubmodule.mkQ (v k)) :=
    congrArg (fun c : Cochain g Y.V n ↦ c v) hfac
  have hcov := (cochainComodule_invariant_iff P.adjoint Y.coaction hB n f).mp hf
  let F : (⋀[ℂ]^n (g ⧸ H.toSubmodule)) →ₗ[ℂ] Y.V := exteriorPower.alternatingMapLinearEquiv a
  let _ := (relativeExteriorGKModule H P Q hP hi hB hinc hder n).coaction
  let _ := Y.coaction
  have hF : (F.rTensor B).comp
      (relativeExteriorGKModule H P Q hP hi hB hinc hder n).coaction.coact = Y.coaction.coact.comp F := by
    apply colinear_of_algebraicPoints hB
    intro p w
    have he : F.comp (atPoint p (relativeExteriorGKModule H P Q hP hi hB hinc hder n).coaction) =
        (atPoint p Y.coaction).comp F := by
      apply exteriorPower.linearMap_ext
      apply AlternatingMap.ext
      intro v
      change exteriorPower.alternatingMapLinearEquiv a
          (atPoint p (exteriorPowerComodule (quotientAdjointComodule H P Q hi hB) n)
            (exteriorPower.ιMulti ℂ n v)) =
        atPoint p Y.coaction (exteriorPower.alternatingMapLinearEquiv a (exteriorPower.ιMulti ℂ n v))
      simp only [exteriorPower_atPoint, exteriorPower.map_apply_ιMulti,
        exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
      have h := (hcov (toConv p) (s ∘ v)).trans
        (heval (fun k ↦ atPoint p P.adjoint (s (v k))))
      have hq : (fun k ↦ H.toSubmodule.mkQ (atPoint p P.adjoint (s (v k)))) =
          (fun k ↦ atPoint p (quotientAdjointComodule H P Q hi hB) (v k)) := by
        funext k
        rw [← atPoint_quotientAdjoint H P Q hi hB p (s (v k)), hsection]
      rw [hq] at h
      exact h.symm
    exact LinearMap.congr_fun he w
  let F' : Hom ℂ B (relativeExteriorGKModule H P Q hP hi hB hinc hder n).V Y.V := ⟨F, hF⟩
  let r := relativePairCochainHomEquiv H P Q hP hi hB hinc hder Y n F'
  have hr : r.val = f := by
    apply AlternatingMap.ext
    intro v
    change exteriorPower.alternatingMapLinearEquiv a
      (exteriorPower.ιMulti ℂ n (fun k ↦ H.toSubmodule.mkQ (v k))) = f v
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    exact (heval v).symm
  exact hr ▸ r.property

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every actual relative cochain is invariant for the ordinary rational cochain action. -/
theorem relativePairCochain_invariant {n : ℕ}
    (f : relativePairCochains H P Q hP hi hB hinc hder Y n) :
    (cochainComodule P.adjoint Y.coaction hB n).coact f.val = f.val ⊗ₜ[ℂ] (1 : B) := by
  obtain ⟨F, rfl⟩ := (relativePairCochainHomEquiv H P Q hP hi hB hinc hder Y n).surjective f
  let _ := (relativeExteriorGKModule H P Q hP hi hB hinc hder n).coaction
  let _ := Y.coaction
  apply (cochainComodule_invariant_iff P.adjoint Y.coaction hB n _).mpr
  intro p v
  change atPoint p.ofConv Y.coaction
      (F.toLinearMap (exteriorPower.ιMulti ℂ n (fun k ↦ H.toSubmodule.mkQ (v k)))) =
    F.toLinearMap (exteriorPower.ιMulti ℂ n
      (fun k ↦ H.toSubmodule.mkQ (atPoint p.ofConv P.adjoint (v k))))
  have he := atPoint_natural p.ofConv F.toLinearMap F.map_coact
    (exteriorPower.ιMulti ℂ n (fun k ↦ H.toSubmodule.mkQ (v k)))
  change atPoint p.ofConv Y.coaction
      (F.toLinearMap (exteriorPower.ιMulti ℂ n (fun k ↦ H.toSubmodule.mkQ (v k)))) =
    F.toLinearMap (atPoint p.ofConv
      (exteriorPowerComodule (quotientAdjointComodule H P Q hi hB) n)
      (exteriorPower.ιMulti ℂ n (fun k ↦ H.toSubmodule.mkQ (v k)))) at he
  simp only [exteriorPower_atPoint, exteriorPower.map_apply_ιMulti, Function.comp_def,
    atPoint_quotientAdjoint H P Q hi hB] at he
  exact he

local instance quotientExteriorFinite (n : ℕ) :
    FiniteDimensional ℂ (⋀[ℂ]^n (g ⧸ H.toSubmodule)) :=
  Module.Finite.of_basis ((Module.finBasis ℂ (g ⧸ H.toSubmodule)).exteriorPower n)

/-- Invariant alternating forms on the quotient Lie space are the
relative cochains by pullback along the quotient map. -/
def quotientInvariantCochainEquiv (n : ℕ) :
    (pointRepresentation (cochainComodule (quotientAdjointComodule H P Q hi hB)
      Y.coaction hB n)).invariants ≃ₗ[ℂ] relativePairCochains H P Q hP hi hB hinc hder Y n := by
  let cq := quotientAdjointComodule H P Q hi hB
  let c := cochainComodule cq Y.coaction hB n
  let d := exteriorPowerComodule cq n
  let E : Cochain (g ⧸ H.toSubmodule) Y.V n ≃ₗ[ℂ]
      ((⋀[ℂ]^n (g ⧸ H.toSubmodule)) →ₗ[ℂ] Y.V) := exteriorPower.alternatingMapLinearEquiv
  let _ := d
  let _ := Y.coaction
  have hfixed (f : Cochain (g ⧸ H.toSubmodule) Y.V n) :
      f ∈ (pointRepresentation c).invariants ↔ c.coact f = f ⊗ₜ[ℂ] (1 : B) := by
    constructor
    · intro hf
      apply tensor_eq_of_algebraicPoints hB
      intro p
      rw [LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply, map_one, one_smul]
      exact hf (toConv p)
    · intro hf p
      change LinearMap.tensorComponent p.ofConv.toLinearMap (c.coact f) = f
      rw [hf, LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply, map_one, one_smul]
  have hcol (f : Cochain (g ⧸ H.toSubmodule) Y.V n) :
      f ∈ (pointRepresentation c).invariants ↔
        ((E f).rTensor B).comp d.coact = Y.coaction.coact.comp (E f) := by
    rw [hfixed, ← homComodule_invariant_iff d Y.coaction hB]
    let hc := homComodule d Y.coaction hB
    let _ := hc
    let _ := c
    have ht := (transportHom hc E).map_coact_apply f
    change E.toLinearMap.rTensor B (c.coact f) = hc.coact (E f) at ht
    constructor
    · intro hf
      rw [← ht, hf, LinearMap.rTensor_tmul]
      rfl
    · intro hf
      apply (E.rTensor B).injective
      change E.toLinearMap.rTensor B (c.coact f) =
        E.toLinearMap.rTensor B (f ⊗ₜ[ℂ] (1 : B))
      rw [ht, hf, LinearMap.rTensor_tmul]
      rfl
  let F : (pointRepresentation c).invariants ≃ₗ[ℂ] Hom ℂ B (⋀[ℂ]^n (g ⧸ H.toSubmodule)) Y.V :=
    { toFun := fun f ↦ ⟨E f.val, (hcol f.val).mp f.property⟩
      invFun := fun φ ↦ ⟨E.symm φ.toLinearMap, (hcol _).mpr (by
        rw [LinearEquiv.apply_symm_apply]
        exact φ.map_coact)⟩
      left_inv := fun f ↦ Subtype.ext (E.symm_apply_apply f.val)
      right_inv := fun φ ↦ Hom.ext fun x ↦ LinearMap.congr_fun (E.apply_symm_apply φ.toLinearMap) x
      map_add' := fun f f' ↦ Hom.ext fun x ↦ LinearMap.congr_fun (map_add E f.val f'.val) x
      map_smul' := fun z f ↦ Hom.ext fun x ↦ LinearMap.congr_fun (map_smul E z f.val) x }
  exact F.trans (relativePairCochainHomEquiv H P Q hP hi hB hinc hder Y n)

theorem quotientInvariantCochainEquiv_apply (n : ℕ)
    (f : (pointRepresentation (cochainComodule (quotientAdjointComodule H P Q hi hB)
      Y.coaction hB n)).invariants) (v : Fin n → g) :
    (quotientInvariantCochainEquiv H P Q hP hi hB hinc hder Y n f).val v =
      f.val (fun i ↦ H.toSubmodule.mkQ (v i)) :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _

end ClassicalFPP.LieCochain
