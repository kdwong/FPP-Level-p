import ClassicalFPP.PairCohomology
import ClassicalFPP.PairCategory
import ClassicalFPP.RationalTensorMultiplicityCohomology
import ClassicalFPP.TensorColinearFactor

noncomputable section

open CategoryTheory TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.Representations.Cochain

attribute [local instance] TauCeti.Comodule.tensor

universe u v

variable {B g : Type u} [CommRing B] [Bialgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation] (J : Cochain.{u} P)

local notation "Hom" => TauCeti.Comodule.Hom ℂ B

/-- The incoming arrow in the cochain complex, zero in degree zero. -/
def incoming : (n : ℕ) → J.term (n - 1) ⟶ J.term n
  | 0 => 0
  | n + 1 => ofMap (J.d n) (J.intertwines n)

theorem range_incoming (n : ℕ) : (linearMap (J.incoming n)).range = J.boundaries n := by
  cases n with
  | zero => exact LinearMap.range_zero
  | succ n => rfl

private theorem exists_exact_cycles_boundaries (n : ℕ) :
    letI := (J.term (n - 1)).coaction
    letI := (J.term n).coaction
    letI := (J.term (n + 1)).coaction
    letI := (J.cohomology n).coaction
    ∃ Z : Representations.{u} P,
      letI := Z.coaction
      ∃ (i : Hom Z.V (J.term n).V) (b : Hom (J.term (n - 1)).V Z.V)
        (p : Hom Z.V (J.cohomology n).V),
        Function.Injective i ∧ Function.Surjective p ∧
        Function.Exact i.toLinearMap (J.d n) ∧ Function.Exact b.toLinearMap p.toLinearMap ∧
        i.comp b = toComoduleHom (morphism_intertwines (J.incoming n)) := by
  letI := (J.term (n - 1)).coaction
  letI := (J.term n).coaction
  letI := (J.term (n + 1)).coaction
  letI := (J.cohomology n).coaction
  obtain ⟨Z, i, p, hi, hp, hI, hri, hP, hkp⟩ := J.isCohomology_cohomology n
  letI := Z.coaction
  let d := linearMap (J.incoming n)
  have hbd : d.range ≤ i.range := by
    rw [hri]
    cases n with
    | zero =>
        change (0 : (J.term 0).V →ₗ[ℂ] (J.term 0).V).range ≤ (J.d 0).ker
        rw [LinearMap.range_zero]
        exact bot_le
    | succ n =>
        rintro _ ⟨v, rfl⟩
        exact LinearMap.congr_fun (J.square_zero n) v
  let e := LinearEquiv.ofInjective i hI
  let l := e.symm.toLinearMap.comp (d.codRestrict i.range
    (fun v ↦ hbd (LinearMap.mem_range_self d v)))
  have hl : i.comp l = d := LinearMap.ext fun v ↦ congrArg Subtype.val (e.apply_symm_apply _)
  let b : Hom (J.term (n - 1)).V Z.V := ⟨l, rTensor_colinear_of_injective_factor
    i hI l d (J.term (n - 1)).coact Z.coact (J.term n).coact hl hi.2.symm
    (morphism_intertwines (J.incoming n)).2.symm⟩
  refine ⟨Z, toComoduleHom hi, b, toComoduleHom hp, hI, hP,
    LinearMap.exact_iff.mpr hri.symm, ?_, Hom.ext fun v ↦ LinearMap.congr_fun hl v⟩
  intro z
  have hk : p z = 0 ↔ i z ∈ d.range := by
    change z ∈ p.ker ↔ _
    rw [hkp, ← J.range_incoming n]
    rfl
  constructor
  · intro hz
    obtain ⟨v, hv⟩ := hk.mp hz
    exact ⟨v, hI ((LinearMap.congr_fun hl v).trans hv)⟩
  · rintro ⟨v, rfl⟩
    exact hk.mpr ⟨v, (LinearMap.congr_fun hl v).symm⟩

variable {U : Type v} [AddCommGroup U] [Module ℂ U] [TauCeti.Comodule ℂ B U]
  [FiniteDimensional ℂ U]

local instance homAddCommGroup (V : Type u) [AddCommGroup V] [Module ℂ V]
    [TauCeti.Comodule ℂ B V] : AddCommGroup (Hom U V) :=
  Module.addCommMonoidToAddCommGroup ℂ

/-- The multiplicity space of the cocycle quotient is the cohomology of
the multiplicity cochains. -/
theorem nonempty_multiplicityCohomologyEquiv (hred : IsLinearlyReductive.{u} B) (n : ℕ) :
    letI := (J.term (n - 1)).coaction
    letI := (J.term n).coaction
    letI := (J.term (n + 1)).coaction
    letI := (J.cohomology n).coaction
    Nonempty (linearCohomology
      (postcompose (U := U) (toComoduleHom (morphism_intertwines (J.incoming n))))
      (postcompose (U := U) (toComoduleHom (J.intertwines n))) ≃ₗ[ℂ]
      Hom U (J.cohomology n).V) := by
  letI := (J.term (n - 1)).coaction
  letI := (J.term n).coaction
  letI := (J.term (n + 1)).coaction
  letI := (J.cohomology n).coaction
  obtain ⟨Z, i, b, p, hi, hp, hig, hbp, h⟩ := J.exists_exact_cycles_boundaries n
  letI := Z.coaction
  have hc : (postcompose (U := U) i).comp (postcompose (U := U) b) =
      postcompose (U := U) (toComoduleHom (morphism_intertwines (J.incoming n))) := by
    rw [← h]
    rfl
  rw [← hc]
  exact RationalComodule.nonempty_multiplicityCohomologyEquiv hred i
    (toComoduleHom (J.intertwines n)) b p hi hp hig hbp

variable {D : Type u} [AddCommGroup D] [Module ℂ D] [TauCeti.Comodule ℂ B D]

local notation "T" => fun f ↦ Hom.tensorMap (Hom.id ℂ B D) f

/-- The multiplicity comparison for the cochains tensored with a rational
coefficient. -/
theorem nonempty_tensorMultiplicityCohomologyEquiv (hred : IsLinearlyReductive.{u} B) (n : ℕ) :
    letI := (J.term (n - 1)).coaction
    letI := (J.term n).coaction
    letI := (J.term (n + 1)).coaction
    letI := (J.cohomology n).coaction
    Nonempty (linearCohomology
      (postcompose (U := U) (T (toComoduleHom (morphism_intertwines (J.incoming n)))))
      (postcompose (U := U) (T (toComoduleHom (J.intertwines n)))) ≃ₗ[ℂ]
      Hom U (D ⊗[ℂ] (J.cohomology n).V)) := by
  letI := (J.term (n - 1)).coaction
  letI := (J.term n).coaction
  letI := (J.term (n + 1)).coaction
  letI := (J.cohomology n).coaction
  obtain ⟨Z, i, b, p, hi, hp, hig, hbp, h⟩ := J.exists_exact_cycles_boundaries n
  letI := Z.coaction
  have hc : (postcompose (U := U) (T i)).comp (postcompose (U := U) (T b)) =
      postcompose (U := U) (T (toComoduleHom (morphism_intertwines (J.incoming n)))) := by
    have ht := Hom.tensorMap_comp (Hom.id ℂ B D) (Hom.id ℂ B D) b i
    rw [Hom.id_comp] at ht
    change postcompose (U := U) ((T i).comp (T b)) = _
    exact congrArg (postcompose (U := U)) (ht.symm.trans (congrArg (T) h))
  rw [← hc]
  exact RationalComodule.nonempty_tensorMultiplicityCohomologyEquiv hred i
    (toComoduleHom (J.intertwines n)) b p hi hp hig hbp

end ClassicalFPP.Representations.Cochain
