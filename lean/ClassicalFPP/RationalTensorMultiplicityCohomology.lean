import ClassicalFPP.RationalTensorCohomologyVanishing
import ClassicalFPP.FilteredFiniteCohomology
import Mathlib.LinearAlgebra.Isomorphisms

noncomputable section

open TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.RationalComodule

attribute [local instance] TauCeti.Comodule.tensor

universe u v

variable {B : Type u} [CommRing B] [Bialgebra ℂ B]
  {U : Type v} {X Y W Z H D : Type u}
  [AddCommGroup U] [Module ℂ U] [TauCeti.Comodule ℂ B U] [FiniteDimensional ℂ U]
  [AddCommGroup X] [Module ℂ X] [TauCeti.Comodule ℂ B X]
  [AddCommGroup Y] [Module ℂ Y] [TauCeti.Comodule ℂ B Y]
  [AddCommGroup W] [Module ℂ W] [TauCeti.Comodule ℂ B W]
  [AddCommGroup Z] [Module ℂ Z] [TauCeti.Comodule ℂ B Z]
  [AddCommGroup H] [Module ℂ H] [TauCeti.Comodule ℂ B H]
  [AddCommGroup D] [Module ℂ D] [TauCeti.Comodule ℂ B D]

local notation "Hom" => TauCeti.Comodule.Hom ℂ B
local notation "T" => fun f ↦ Hom.tensorMap (Hom.id ℂ B D) f
local notation "P" => fun f ↦ postcompose (U := U) f

local instance homAddCommGroup (V : Type u) [AddCommGroup V] [Module ℂ V]
    [TauCeti.Comodule ℂ B V] : AddCommGroup (Hom U V) :=
  Module.addCommMonoidToAddCommGroup ℂ

/-- Taking rational multiplicity spaces preserves the quotient of
cocycles by coboundaries. -/
theorem nonempty_multiplicityCohomologyEquiv
    (hred : IsLinearlyReductive.{u} B)
    (i : Hom Z Y) (g : Hom Y W) (b : Hom X Z) (p : Hom Z H)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hig : Function.Exact i.toLinearMap g.toLinearMap)
    (hbp : Function.Exact b.toLinearMap p.toLinearMap) :
    Nonempty (linearCohomology ((P i).comp (P b)) (P g) ≃ₗ[ℂ] Hom U H) := by
  let B₀ := ((P i).comp (P b)).range.comap (P g).ker.subtype
  let m : Hom U Z →ₗ[ℂ] (P g).ker :=
    (P i).codRestrict _ fun a ↦ Hom.ext fun u ↦
      (hig (i (a u))).mpr ⟨a u, rfl⟩
  have hmi : Function.Injective m :=
    fun a a' he ↦ postcompose_injective i hi (congrArg Subtype.val he)
  have hms : Function.Surjective m := by
    intro a
    obtain ⟨c, hc⟩ := exists_factor_through_exact hred i g hig a.val a.property
    exact ⟨c, Subtype.ext hc⟩
  let E := LinearEquiv.ofBijective m ⟨hmi, hms⟩
  let f := (P p).comp E.symm.toLinearMap
  have hfs : Function.Surjective f :=
    (postcompose_surjective hred p hp).comp E.symm.surjective
  have hk : f.ker = B₀ := by
    ext a
    obtain ⟨c, rfl⟩ := hms a
    have he : f (m c) = P p c := congrArg (P p) (E.symm_apply_apply c)
    change f (m c) = 0 ↔ ∃ d, P i (P b d) = P i c
    rw [he]
    constructor
    · intro hc
      obtain ⟨d, hd⟩ := exists_factor_through_exact hred b p hbp c hc
      exact ⟨d, congrArg (P i) hd⟩
    · rintro ⟨d, hd⟩
      have hh := postcompose_injective i hi hd
      apply Hom.ext
      intro u
      have hz : b (d u) = c u := DFunLike.congr_fun hh u
      change p (c u) = 0
      rw [← hz]
      exact (hbp (b (d u))).mpr ⟨d u, rfl⟩
  exact ⟨(Submodule.quotEquivOfEq B₀ _ hk.symm).trans (f.quotKerEquivOfSurjective hfs)⟩

/-- Tensoring the exact sequences expressing cocycles and cohomology
gives the corresponding comparison for tensor multiplicity spaces. -/
theorem nonempty_tensorMultiplicityCohomologyEquiv
    (hred : IsLinearlyReductive.{u} B)
    (i : Hom Z Y) (g : Hom Y W) (b : Hom X Z) (p : Hom Z H)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hig : Function.Exact i.toLinearMap g.toLinearMap)
    (hbp : Function.Exact b.toLinearMap p.toLinearMap) :
    Nonempty (linearCohomology ((P (T i)).comp (P (T b))) (P (T g)) ≃ₗ[ℂ]
      Hom U (D ⊗[ℂ] H)) :=
  nonempty_multiplicityCohomologyEquiv hred (T i) (T g) (T b) (T p)
    (Module.Flat.lTensor_preserves_injective_linearMap i.toLinearMap hi)
    (LinearMap.lTensor_surjective D hp) (Module.Flat.lTensor_exact D hig)
    (Module.Flat.lTensor_exact D hbp)

end ClassicalFPP.RationalComodule
