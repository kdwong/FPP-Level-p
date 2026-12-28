import ClassicalFPP.RationalTensorCohomologyVanishing
import ClassicalFPP.PairCohomology
import ClassicalFPP.TensorColinearFactor

noncomputable section

open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.Representations.Cochain

attribute [local instance] TauCeti.Comodule.tensor

universe u v

variable {B g : Type*} [CommRing B] [Bialgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation] (J : Cochain.{u} P)
  {U : Type v} {D : Type u} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [TauCeti.Comodule ℂ B U] [AddCommGroup D] [Module ℂ D] [TauCeti.Comodule ℂ B D]

local notation "Hom" => TauCeti.Comodule.Hom ℂ B
local notation "T" => fun a ↦ TauCeti.Comodule.Hom.tensorMap (TauCeti.Comodule.Hom.id ℂ B D) a

/-- If the tensor of cohomology admits no rational morphism from the
given finite-dimensional comodule, every rational cycle in the tensor
complex is a boundary. -/
theorem tensorCycle_boundary_of_noCohomologyMap (hred : IsLinearlyReductive.{u} B) (n : ℕ) :
    let _ := ((J.term n)).coaction
    let _ := ((J.term (n + 1))).coaction
    let _ := ((J.term (n + 2))).coaction
    let _ := ((J.cohomology (n + 1))).coaction
    (∀ m : Hom U (D ⊗[ℂ] (J.cohomology (n + 1)).V), m = 0) →
    ∀ (f : Hom U (D ⊗[ℂ] (J.term (n + 1)).V)),
      (T (toComoduleHom (J.intertwines (n + 1)))).comp f = 0 →
      ∃ b : Hom U (D ⊗[ℂ] (J.term n).V),
        (T (toComoduleHom (J.intertwines n))).comp b = f := by
  dsimp only
  let _ := ((J.term n)).coaction
  let _ := ((J.term (n + 1))).coaction
  let _ := ((J.term (n + 2))).coaction
  let _ := ((J.cohomology (n + 1))).coaction
  intro hvan f hf
  obtain ⟨Z, i, p, hi, hp, hI, hri, _, hkp⟩ := J.isCohomology_cohomology (n + 1)
  let _ := Z.coaction
  let u := LinearEquiv.ofInjective i hI
  let b := u.symm.toLinearMap.comp ((J.d n).codRestrict i.range (by
    intro v
    rw [hri]
    exact LinearMap.congr_fun (J.square_zero n) v))
  have hb : i.comp b = J.d n := LinearMap.ext fun v ↦
    congrArg Subtype.val (u.apply_symm_apply _)
  let i' := toComoduleHom hi
  let p' := toComoduleHom hp
  let b' : Hom (J.term n).V Z.V :=
    ⟨b, rTensor_colinear_of_injective_factor i hI b (J.d n)
      (J.term n).coact Z.coact (J.term (n + 1)).coact hb hi.2.symm (J.intertwines n).2.symm⟩
  have hig : Function.Exact i'.toLinearMap (J.d (n + 1)) := LinearMap.exact_iff.mpr hri.symm
  have hbp : Function.Exact b'.toLinearMap p'.toLinearMap := by
    intro z
    have hk : p z = 0 ↔ i z ∈ (J.d n).range := by
      change z ∈ LinearMap.ker p ↔ _
      rw [hkp]
      rfl
    constructor
    · intro hz
      obtain ⟨v, hv⟩ := hk.mp hz
      exact ⟨v, hI ((LinearMap.congr_fun hb v).trans hv)⟩
    · rintro ⟨v, rfl⟩
      exact hk.mpr ⟨v, (LinearMap.congr_fun hb v).symm⟩
  obtain ⟨v, hv⟩ := exists_tensor_boundary_of_noCohomologyMap hred i'
    (toComoduleHom (J.intertwines (n + 1))) b' p' hig hbp hvan f hf
  have hb' : i'.comp b' = toComoduleHom (J.intertwines n) :=
    Hom.ext fun x ↦ LinearMap.congr_fun hb x
  have he : (T i').comp (T b') = T (toComoduleHom (J.intertwines n)) := by
    rw [← hb']
    apply Hom.ext
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul d y => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  refine ⟨v, ?_⟩
  exact (congrArg (fun m : Hom (D ⊗[ℂ] (J.term n).V) (D ⊗[ℂ] (J.term (n + 1)).V) ↦
    m.comp v) he).symm.trans hv

/-- The same vanishing in degree zero implies injectivity of the first
rational multiplicity differential on the tensor complex. -/
theorem tensorCycle_zero_of_noCohomologyMap (hred : IsLinearlyReductive.{u} B) :
    let _ := ((J.term 0)).coaction
    let _ := ((J.term 1)).coaction
    let _ := ((J.cohomology 0)).coaction
    (∀ m : Hom U (D ⊗[ℂ] (J.cohomology 0).V), m = 0) →
    ∀ (f : Hom U (D ⊗[ℂ] (J.term 0).V)),
      (T (toComoduleHom (J.intertwines 0))).comp f = 0 → f = 0 := by
  dsimp only
  let _ := ((J.term 0)).coaction
  let _ := ((J.term 1)).coaction
  let _ := ((J.cohomology 0)).coaction
  intro hvan f hf
  obtain ⟨Z, i, p, hi, hp, hI, hri, _, hkp⟩ := J.isCohomology_cohomology 0
  let _ := Z.coaction
  have hP : Function.Injective p := by
    apply LinearMap.ker_eq_bot.mp
    rw [hkp]
    change (⊥ : Submodule ℂ (J.term 0).V).comap i = ⊥
    exact LinearMap.ker_eq_bot.mpr hI
  have hig : Function.Exact i (J.d 0) := LinearMap.exact_iff.mpr hri.symm
  exact tensor_cycle_eq_zero_of_noCohomologyMap hred (toComoduleHom hi)
    (toComoduleHom (J.intertwines 0)) (toComoduleHom hp) hig hP hvan f hf

end ClassicalFPP.Representations.Cochain
