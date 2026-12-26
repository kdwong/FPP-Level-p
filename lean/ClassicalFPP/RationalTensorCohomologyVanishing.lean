import ClassicalFPP.HarishChandraSubquotients
import Mathlib.RingTheory.Flat.Basic

noncomputable section

open TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.RationalComodule

attribute [local instance] TauCeti.Comodule.tensor

universe u v

variable {B : Type*} [CommRing B] [Bialgebra ℂ B]
  {U : Type v} {X Y W Z H D : Type u}
  [AddCommGroup U] [Module ℂ U] [TauCeti.Comodule ℂ B U] [FiniteDimensional ℂ U]
  [AddCommGroup X] [Module ℂ X] [TauCeti.Comodule ℂ B X]
  [AddCommGroup Y] [Module ℂ Y] [TauCeti.Comodule ℂ B Y]
  [AddCommGroup W] [Module ℂ W] [TauCeti.Comodule ℂ B W]
  [AddCommGroup Z] [Module ℂ Z] [TauCeti.Comodule ℂ B Z]
  [AddCommGroup H] [Module ℂ H] [TauCeti.Comodule ℂ B H]
  [AddCommGroup D] [Module ℂ D] [TauCeti.Comodule ℂ B D]

local notation "Hom" => TauCeti.Comodule.Hom ℂ B

/-- Rational morphisms from a finite-dimensional comodule preserve
exactness at the middle term over a linearly reductive group. -/
theorem exists_factor_through_exact (hred : IsLinearlyReductive.{u} B)
    (i : Hom Z Y) (g : Hom Y W) (hex : Function.Exact i.toLinearMap g.toLinearMap)
    (f : Hom U Y) (hf : g.comp f = 0) :
    ∃ z : Hom U Z, i.comp z = f := by
  let q := i.codRestrict i.range i.mem_range_self
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨x, hx⟩ := Hom.mem_range.mp y.property
    exact ⟨x, Subtype.ext hx⟩
  let f' := f.codRestrict i.range fun u ↦ Hom.mem_range.mpr
    ((hex (f u)).mp (DFunLike.congr_fun hf u))
  obtain ⟨z, hz⟩ := postcompose_surjective hred q hq f'
  exact ⟨z, Hom.ext fun u ↦ congrArg Subtype.val (DFunLike.congr_fun hz u)⟩

local notation "T" => fun f ↦ TauCeti.Comodule.Hom.tensorMap (TauCeti.Comodule.Hom.id ℂ B D) f

/-- A rational cycle in a tensor complex is a boundary when every rational
map to the tensor of its cohomology vanishes. Here the cycles are represented
by the exact sequence through `i`, and their cohomology by the exact sequence
through `p`. -/
theorem exists_tensor_boundary_of_noCohomologyMap (hred : IsLinearlyReductive.{u} B)
    (i : Hom Z Y) (g : Hom Y W) (b : Hom X Z) (p : Hom Z H)
    (hig : Function.Exact i.toLinearMap g.toLinearMap)
    (hbp : Function.Exact b.toLinearMap p.toLinearMap)
    (hvan : ∀ m : Hom U (D ⊗[ℂ] H), m = 0)
    (f : Hom U (D ⊗[ℂ] Y)) (hf : (T g).comp f = 0) :
    ∃ x : Hom U (D ⊗[ℂ] X), ((T i).comp (T b)).comp x = f := by
  have hIG : Function.Exact (T i).toLinearMap (T g).toLinearMap :=
    Module.Flat.lTensor_exact D hig
  have hBP : Function.Exact (T b).toLinearMap (T p).toLinearMap :=
    Module.Flat.lTensor_exact D hbp
  obtain ⟨z, hz⟩ := exists_factor_through_exact hred (T i) (T g) hIG f hf
  obtain ⟨x, hx⟩ := exists_factor_through_exact hred (T b) (T p) hBP z (hvan ((T p).comp z))
  refine ⟨x, Hom.ext fun u ↦ ?_⟩
  change T i (T b (x u)) = f u
  exact (congrArg (T i) (DFunLike.congr_fun hx u)).trans (DFunLike.congr_fun hz u)

/-- In degree zero, a rational cycle vanishes if the tensor of the
cohomology admits no rational map from the given finite-dimensional comodule. -/
theorem tensor_cycle_eq_zero_of_noCohomologyMap (hred : IsLinearlyReductive.{u} B)
    (i : Hom Z Y) (g : Hom Y W) (p : Hom Z H)
    (hig : Function.Exact i.toLinearMap g.toLinearMap) (hp : Function.Injective p)
    (hvan : ∀ m : Hom U (D ⊗[ℂ] H), m = 0)
    (f : Hom U (D ⊗[ℂ] Y)) (hf : (T g).comp f = 0) : f = 0 := by
  have hIG : Function.Exact (T i).toLinearMap (T g).toLinearMap :=
    Module.Flat.lTensor_exact D hig
  obtain ⟨z, hz⟩ := exists_factor_through_exact hred (T i) (T g) hIG f hf
  have hp' : Function.Injective (T p) := Module.Flat.lTensor_preserves_injective_linearMap (M := D)
    p.toLinearMap hp
  have hz₀ : z = 0 := postcompose_injective (T p) hp' (by
    rw [map_zero]
    exact hvan ((T p).comp z))
  rw [← hz, hz₀]
  exact Hom.comp_zero _

/-- Rational vanishing in a tensor with the ambient coefficient implies
the same vanishing for a quotient of any subcomodule of that coefficient. -/
theorem tensor_noHom_quotient_of_noHom
    (hred : IsLinearlyReductive.{u} B) (i : Hom X Y) (p : Hom X Z)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hvan : ∀ m : Hom U (Y ⊗[ℂ] H), m = 0) (f : Hom U (Z ⊗[ℂ] H)) : f = 0 := by
  let i' := Hom.tensorMap i (Hom.id ℂ B H)
  let p' := Hom.tensorMap p (Hom.id ℂ B H)
  have hi' : Function.Injective i' :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := H) i.toLinearMap hi
  have hp' : Function.Surjective p' :=
    show Function.Surjective (p.toLinearMap.rTensor H) from LinearMap.rTensor_surjective H hp
  obtain ⟨a, ha⟩ := postcompose_surjective hred p' hp' f
  have ha₀ : a = 0 := postcompose_injective i' hi' (by
    rw [map_zero]
    exact hvan (i'.comp a))
  simpa only [ha₀, map_zero] using ha.symm

end ClassicalFPP.RationalComodule
