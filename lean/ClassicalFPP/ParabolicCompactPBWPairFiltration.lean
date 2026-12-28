import ClassicalFPP.ParabolicCompactPBWSaturation
import ClassicalFPP.LieRestrictionInduction

noncomputable section

set_option quotPrecheck false

open CategoryTheory Langlands.RealCoveringGroups TauCeti.Comodule
open TauCeti.UniversalEnvelopingAlgebra
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.RationalInduction

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  (p k : LieSubalgebra ℂ g) {Q : GKCoordinates B g} [Q.Presentation] (Pp : GKCoordinates B p) [Pp.Presentation] (M : GKCoordinates B k) [M.Presentation]
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (hPp : EnvelopingCoaction.PreservesBracket Pp.adjoint)
  (hpa : (p.incl.toLinearMap.rTensor B).comp Pp.adjoint.coact = Q.adjoint.coact.comp p.incl.toLinearMap)
  (hpi : p.incl.comp Pp.inclusion = Q.inclusion)
  (hka : (k.incl.toLinearMap.rTensor B).comp M.adjoint.coact = Q.adjoint.coact.comp k.incl.toLinearMap)
  (hki : k.incl.comp M.inclusion = Q.inclusion)
  (hQd : ∀ t x, LinearMap.tensorComponent (tangentFunctional B t) (Q.adjoint.coact x) =
    ⁅Q.inclusion t, x⁆)
  (hB : AlgebraicPointsSeparate B) (T : Representations.{u} M)

local notation "X" => (lieInductionFunctor k Q M hQ hka hki hQd).obj T
local notation "Y" => compactLieInducedModule k T.action
local notation "Xₚ" => (restrictLieFunctor p.incl hpi hpa).obj X
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "gen" => compactLieInducedGenerator k T.action
local notation:max "G" n:arg => compactLieInducedFiltration k T.action n
local notation:max "F" n:arg => parabolicInducedFiltration p k T.action n

theorem lift_induced_action (a : U g) (x : Y) :
    UniversalEnvelopingAlgebra.lift ℂ (X).action a x = (a • x : Y) := by
  have h : UniversalEnvelopingAlgebra.lift ℂ (X).action =
      (Algebra.lsmul ℂ ℂ Y : U g →ₐ[ℂ] Module.End ℂ Y) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro z
    change UniversalEnvelopingAlgebra.lift ℂ (X).action (UniversalEnvelopingAlgebra.ι ℂ z) = _
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  rw [h]
  rfl

private theorem atPoint_induced_smul (q : B →ₐ[ℂ] ℂ) (a : U g) (x : Y) :
    atPoint q (X).coaction (a • x) =
      atPoint q (EnvelopingCoaction.comodule Q.adjoint hQ) a •
        (show Y from atPoint q (X).coaction x) :=
  (congrArg (atPoint q (X).coaction) (lift_induced_action k M hQ hka hki hQd T a x).symm).trans
    (((X).atPoint_envelopingAction hQ q a x).trans
      (lift_induced_action k M hQ hka hki hQd T _ _))

include hB in
theorem atPoint_preserves_inducedFiltration
    (q : B →ₐ[ℂ] ℂ) (n : ℕ) (x : Y) (hx : x ∈ G n) :
    atPoint q (X).coaction x ∈ G n := by
  let t : Y →ₗ[ℂ] Y := atPoint q (X).coaction
  have ht : G n ≤ (G n).comap t := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, v, rfl⟩
    change t (a • gen v) ∈ G n
    let C := envelopingPBWSubcomodule Q hQ hB n
    letI := EnvelopingCoaction.comodule Q.adjoint hQ
    let z : C := ⟨a, ha⟩
    letI := C.instComodule
    have ha' : atPoint q (EnvelopingCoaction.comodule Q.adjoint hQ) a ∈ pbwFiltration ℂ g n := by
      change atPoint q (EnvelopingCoaction.comodule Q.adjoint hQ) (C.subtype.toLinearMap z) ∈ _
      rw [atPoint_natural q C.subtype.toLinearMap C.subtype.map_coact z]
      exact (atPoint q C.instComodule z).property
    have hv : atPoint q (X).coaction (gen v) = gen (atPoint q T.coaction v) := by
      have hc : (X).coaction = pairCoaction k Q M T hQ hka :=
        pairModule_coaction k Q M T hQ hka hki hQd
      rw [hc]
      exact atPoint_natural q gen
        (generator_rational k T.action Q.adjoint hQ M.adjoint T.coaction hka
          (inducing_covariance k M T)) v
    exact Submodule.subset_span ⟨_, ha', atPoint q T.coaction v,
      (atPoint_induced_smul k M hQ hka hki hQd T q a (gen v)).trans
        (congrArg (fun w : Y ↦ atPoint q (EnvelopingCoaction.comodule Q.adjoint hQ) a • w) hv)⟩
  exact ht hx

include hPp hpa hB in
private theorem atPoint_preserves_parabolicInducedFiltration
    (q : B →ₐ[ℂ] ℂ) (n : ℕ) (x : Y) (hx : x ∈ F n) :
    atPoint q (X).coaction x ∈ F n := by
  let t : Y →ₗ[ℂ] Y := atPoint q (X).coaction
  have ht : F n ≤ (F n).comap t := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, y, hy, rfl⟩
    change t (inc p.incl a • y) ∈ F n
    let cP := EnvelopingCoaction.comodule Pp.adjoint hPp
    let cQ := EnvelopingCoaction.comodule Q.adjoint hQ
    have hnat : atPoint q cQ (inc p.incl a) = inc p.incl (atPoint q cP a) :=
      atPoint_natural q (inc p.incl).toLinearMap
        (EnvelopingCoaction.natural Pp.adjoint hPp Q.adjoint hQ p.incl hpa) a
    exact Submodule.subset_span ⟨atPoint q cP a, t y,
      atPoint_preserves_inducedFiltration k M hQ hka hki hQd hB T q n y hy,
      (atPoint_induced_smul k M hQ hka hki hQd T q (inc p.incl a) y).trans
        (congrArg (fun u : U g ↦ u • t y) hnat)⟩
  exact ht hx

/-- The saturated filtration is preserved both by the relative parabolic
Lie action and by the original fine compact coaction. -/
def parabolicInducedStableSubmodule (n : ℕ) : Representations.StableSubmodule (Xₚ) := by
  let S := subcomoduleOfAlgebraicPoints hB (Xₚ).coaction (F n)
    (by
      have hc : (Xₚ).coaction = (X).coaction := inflate_coaction p.incl hpi hpa X
      rw [hc]
      exact fun q ↦ atPoint_preserves_parabolicInducedFiltration p k Pp M hQ hPp hpa hka hki hQd hB T q n)
  refine ⟨S, fun z x hx ↦ ?_⟩
  change UniversalEnvelopingAlgebra.ι ℂ (p.incl z) • (show Y from x) ∈ F n
  rw [← TauCeti.UniversalEnvelopingAlgebra.map_ι ℂ p.incl z]
  exact parabolicInducedFiltration_stable p k T.action n (UniversalEnvelopingAlgebra.ι ℂ z) hx

@[simp] theorem parabolicInducedStableSubmodule_toSubmodule (n : ℕ) :
    letI := (Xₚ).coaction
    (parabolicInducedStableSubmodule p k Pp M hQ hPp hpa hpi hka hki hQd hB T n).carrier.toSubmodule =
      F n := rfl

include hQ hB in
/-- Every ordinary induced filtration term is finite-dimensional for a
finite-dimensional inducing coefficient. -/
theorem finite_compactLieInducedFiltration [FiniteDimensional ℂ g] [FiniteDimensional ℂ T.V]
    (n : ℕ) : FiniteDimensional ℂ (G n) := by
  let E := pbwFiltration ℂ g n
  letI : FiniteDimensional ℂ E := envelopingPBWSubcomodule_finite Q hQ hB n
  let aY : U g →ₐ[ℂ] Module.End ℂ Y := Algebra.lsmul ℂ ℂ Y
  let e : E ⊗[ℂ] T.V →ₗ[ℂ] Y :=
    (TensorProduct.lift aY.toLinearMap).comp (TensorProduct.map E.subtype gen)
  have he (a : E) (v : T.V) : e (a ⊗ₜ[ℂ] v) = (a : U g) • gen v := by
    simp only [e, LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.lift.tmul]
    rfl
  have hR : LinearMap.range e = G n := by
    apply le_antisymm
    · rintro _ ⟨t, rfl⟩
      induction t using TensorProduct.induction_on with
      | zero => rw [map_zero]; exact (G n).zero_mem
      | add x y hx hy => rw [map_add]; exact (G n).add_mem hx hy
      | tmul a v =>
        rw [he]
        exact Submodule.subset_span ⟨a.val, a.property, v, rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨a, ha, v, rfl⟩
      exact ⟨(⟨a, ha⟩ : E) ⊗ₜ[ℂ] v, he ⟨a, ha⟩ v⟩
  rw [← hR]
  exact Module.Finite.range e

end ClassicalFPP.RationalInduction
