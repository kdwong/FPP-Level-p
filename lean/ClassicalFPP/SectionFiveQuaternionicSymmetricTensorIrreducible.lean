import ClassicalFPP.SectionFiveQuaternionicSymmetricTensorPrimitive
import ClassicalFPP.FiniteTensorIrreducible
import Mathlib.GroupTheory.Finiteness

/-! Irreducibility of the literal coefficient under all independent long-root factors. -/

noncomputable section
open LieAlgebra LieModule TauCeti.Comodule ClassicalFPP.RationalComodule
open Langlands.RealCoveringGroups
open scoped TensorProduct DirectSum

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {s : ℕ} (lam : Fin s → ℕ)
local notation "B" => ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra 1
local notation "a" => LieAlgebra.SpecialLinear.sl (Fin 2) ℂ
local notation "W" => ⨂[ℂ] i : Fin s, Sym[ℂ]^(lam i) (ℂ × ℂ)
local notation "σ" => externalPiTensorProduct (fun i : Fin s ↦ quaternionicCompactLineCoefficient (lam i))

local instance tensorIrreducibleAddCommGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℂ

attribute [local irreducible] quaternionicCompactLineSymmetric quaternionicCompactLineDefining
  quaternionicCompactLineCoefficient quaternionicCompactComplexEval

/-- The rational action on one tensor factor is the corresponding
axis of the original external compact representation. -/
theorem quaternionicSymmetricTensorFactor_atOriginalCompact (i : Fin s)
    (g : endQuaternionUnitaryGroup 1) (w : W) :
    atPoint (quaternionicCompactComplexEval 1 (endQuaternionSymplecticHom 1 g))
      (quaternionicSymmetricTensorFactorComodule lam i) w = σ (Pi.mulSingle i g) w := by
  have hpure (v : ∀ j : Fin s, Sym[ℂ]^(lam j) (ℂ × ℂ)) :
      atPoint (quaternionicCompactComplexEval 1 (endQuaternionSymplecticHom 1 g))
        (quaternionicSymmetricTensorFactorComodule lam i) (PiTensorProduct.tprod ℂ v) =
          σ (Pi.mulSingle i g) (PiTensorProduct.tprod ℂ v) := by
    let p := quaternionicCompactComplexEval 1 (endQuaternionSymplecticHom 1 g)
    have hp := piTensorFactorComodule_atPoint_tprod
      (V := fun j : Fin s ↦ Sym[ℂ]^(lam j) (ℂ × ℂ)) i (quaternionicCompactLineSymmetric (lam i)) p v
    have hg := LinearMap.congr_fun (quaternionicCompactLineSymmetric_atOriginalCompact (lam i) g) (v i)
    have hx : PiTensorProduct.tprod ℂ
        (Function.update v i (quaternionicCompactLineCoefficient (lam i) g (v i))) =
          σ (Pi.mulSingle i g) (PiTensorProduct.tprod ℂ v) := by
      have hσ (g₀ : Fin s → endQuaternionUnitaryGroup 1) (v₀ : W) : σ g₀ v₀ =
          PiTensorProduct.map (fun j : Fin s ↦ quaternionicCompactLineCoefficient (lam j) (g₀ j)) v₀ := rfl
      rw [hσ, PiTensorProduct.map_tprod]
      congr 1
      funext j
      by_cases hji : j = i
      · subst j
        simp only [Function.update_self, Pi.mulSingle_eq_same]
      · simp only [Function.update_of_ne hji, Pi.mulSingle_eq_of_ne hji,
          map_one, Module.End.one_apply]
    exact hp.trans ((congrArg (fun w ↦ PiTensorProduct.tprod ℂ (Function.update v i w)) hg).trans hx)
  have hw : w ∈ Submodule.span ℂ (Set.range (PiTensorProduct.tprod ℂ
      (s := fun j : Fin s ↦ Sym[ℂ]^(lam j) (ℂ × ℂ)))) := by
    rw [PiTensorProduct.span_tprod_eq_top]
    trivial
  induction hw using Submodule.span_induction with
  | mem v hv => obtain ⟨u, rfl⟩ := hv; exact hpure u
  | zero => simp only [map_zero]
  | add x y hx hy ihx ihy => simp only [map_add, ihx, ihy]
  | smul c x hx ih => simp only [map_smul, ih]

/-- The literal external tensor is irreducible under the direct sum of
the prescribed sl2 factors. This includes the empty tensor product. -/
theorem quaternionicSymmetricTensor_lieIrreducible :
    let d := quaternionicSymmetricTensorLieAction lam
    letI : LieRingModule (⨁ _ : Fin s, a) W := LieRingModule.compLieHom _ d
    letI : LieModule ℂ (⨁ _ : Fin s, a) W := LieModule.compLieHom _ d
    LieModule.IsIrreducible ℂ (⨁ _ : Fin s, a) W := by
  let d := quaternionicSymmetricTensorLieAction lam
  letI : LieRingModule (⨁ _ : Fin s, a) W := LieRingModule.compLieHom _ d
  letI : LieModule ℂ (⨁ _ : Fin s, a) W := LieModule.compLieHom _ d
  letI : Nontrivial W := nontrivial_of_ne (quaternionicResidualCoefficientHighest lam) 0
    (quaternionicResidualCoefficientHighest_ne_zero lam)
  letI : ∀ i : Fin s, Representation.IsIrreducible (quaternionicCompactLineCoefficient (lam i)) :=
    fun i ↦ quaternionicCompactLineCoefficient_irreducible (lam i)
  letI := irreducible_externalPiTensorProduct
    (fun i : Fin s ↦ quaternionicCompactLineCoefficient (lam i))
  apply LieModule.IsIrreducible.mk
  intro N hN
  have hi (i : Fin s) (g : endQuaternionUnitaryGroup 1) (v : W) (hv : v ∈ N) :
      σ (Pi.mulSingle i g) v ∈ N := by
    letI := quaternionicSymmetricTensorFactorComodule lam i
    have hs (D : AlgebraicGroupLieAlgebra ℂ B) (w : W) (hw : w ∈ N.toSubmodule) :
        lieAction W D w ∈ N.toSubmodule := by
      obtain ⟨X, rfl⟩ := quaternionicCompactLineTangentHom_surjective D
      have h := N.lie_mem (x := DirectSum.of (fun _ : Fin s ↦ a) i X) hw
      change quaternionicSymmetricTensorLieAction lam
        (DirectSum.of (fun _ : Fin s ↦ a) i X) w ∈ N.toSubmodule at h
      rw [quaternionicSymmetricTensorLieAction_of] at h
      exact h
    let S := quaternionicCompactLieStableSubcomodule 1 N.toSubmodule hs
    have he : S.toSubmodule = N.toSubmodule :=
      quaternionicCompactLieStableSubcomodule_toSubmodule 1 N.toSubmodule hs
    have hvS : v ∈ S := by
      change v ∈ S.toSubmodule
      rwa [he]
    have hp := S.rid_lTensor_coact_mem
      (quaternionicCompactComplexEval 1 (endQuaternionSymplecticHom 1 g)).toLinearMap hvS
    change atPoint (quaternionicCompactComplexEval 1 (endQuaternionSymplecticHom 1 g))
      (quaternionicSymmetricTensorFactorComodule lam i) v ∈ S.toSubmodule at hp
    rwa [he, quaternionicSymmetricTensorFactor_atOriginalCompact] at hp
  let T : Submonoid (Fin s → endQuaternionUnitaryGroup 1) :=
    { carrier := {g | ∀ v : W, v ∈ N → σ g v ∈ N}
      one_mem' := by intro v hv; simpa using hv
      mul_mem' := by
        intro g h hg hh v hv
        simpa only [map_mul, Module.End.mul_apply] using hg _ (hh v hv) }
  have ht : Submonoid.pi Set.univ (fun _ : Fin s ↦ (⊤ : Submonoid (endQuaternionUnitaryGroup 1))) ≤ T := by
    rw [← Submonoid.iSup_map_mulSingle]
    apply iSup_le
    intro i
    rintro _ ⟨g, _, rfl⟩
    exact hi i g
  have hall (g : Fin s → endQuaternionUnitaryGroup 1) : g ∈ T := ht (by intro i _; trivial)
  let R : Subrepresentation σ := ⟨N.toSubmodule, fun g v hv ↦ hall g v hv⟩
  rcases eq_bot_or_eq_top R with hr | hr
  · have he : N.toSubmodule = ⊥ :=
      congrArg (fun T : Subrepresentation σ ↦ T.toSubmodule) hr
    exact (hN (LieSubmodule.toSubmodule_injective he)).elim
  · have he : N.toSubmodule = ⊤ :=
      congrArg (fun T : Subrepresentation σ ↦ T.toSubmodule) hr
    exact LieSubmodule.toSubmodule_injective he

end ClassicalFPP.SectionFive
