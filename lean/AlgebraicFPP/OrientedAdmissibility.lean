import SharedGK.Modules.Basic
import ClassicalFPP.SectionSixOrientedFibre
import SharedGK.Modules.Admissibility
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

noncomputable section

open Representation Module Langlands.RealCoveringGroups WithConv
open ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
namespace ClassicalFPP.SectionSix.IntegralDatum.OrientedFibre

variable {R : IntegralDatum} {K U V : Type} [Group K]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup V] [Module ℂ V]
    {σ : Representation ℂ K V} (F : R.OrientedFibre σ) (ρ : Representation ℂ K U)

private def possible (n : Fin R.r → ℕ) : Prop :=
  ∀ i, Module.End.HasEigenvalue (ρ (F.torus i)).dualMap
    ((2 : ℂ) ^ ((R.l i : ℤ) + 2 * (n i : ℤ)))

private theorem finite_possible : Finite {n // F.possible ρ n} := by
  let v (n : {n // F.possible ρ n}) (i : Fin R.r) :
      Module.End.Eigenvalues (ρ (F.torus i)).dualMap :=
    ⟨_,n.property i⟩
  apply Finite.of_injective v
  intro x y h
  apply Subtype.ext
  funext i
  have e : (2 : ℂ) ^ ((R.l i : ℤ) + 2 * (x.val i : ℤ)) =
      (2 : ℂ) ^ ((R.l i : ℤ) + 2 * (y.val i : ℤ)) :=
    congrArg Subtype.val (congrFun h i)
  have he : (R.l i : ℤ) + 2 * (x.val i : ℤ) = (R.l i : ℤ) + 2 * (y.val i : ℤ) := by
    apply (zpow_right_strictMono₀ (show (1 : ℝ) < 2 by norm_num)).injective
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_zpow, Complex.ofReal_ofNat] using e
  omega

include F in
/-- The oriented coefficient functionals give finite multiplicities.
Indeed a nonzero coefficient of an intertwiner specifies an eigenvalue
on the dual of the test representation for every plane. -/
theorem finite_multiplicity {M : Type} [AddCommGroup M] [Module ℂ M]
    (E : M →ₗ[ℂ] U →ₗ[ℂ] V) (hi : Function.Injective E)
    (he : ∀ m k u, E m (ρ k u) = σ k (E m u)) : Module.Finite ℂ M := by
  letI := F.finite_possible ρ
  let L : M →ₗ[ℂ] ({n // F.possible ρ n} → Module.Dual ℂ U) :=
    { toFun := fun m n ↦ (F.component n.val).comp (E m)
      map_add' := by
        intro m m'
        funext n
        simp only [map_add, Pi.add_apply, LinearMap.comp_add]
      map_smul' := by
        intro a m
        funext n
        simp only [map_smul, Pi.smul_apply, RingHom.id_apply, LinearMap.comp_smul] }
  apply Module.Finite.of_injective L
  apply (injective_iff_map_eq_zero L).mpr
  intro m hm
  apply hi
  rw [map_zero]
  ext u
  apply F.separates
  intro k n
  rw [← he]
  have h : (F.component n).comp (E m) = 0 := by
    by_contra hn
    have hpos : F.possible ρ n := by
      intro i
      apply Module.End.hasEigenvalue_of_hasEigenvector (x := (F.component n).comp (E m))
      refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hn⟩
      ext y
      change F.component n (E m (ρ (F.torus i) y)) =
        (2 : ℂ) ^ ((R.l i : ℤ) + 2 * (n i : ℤ)) * F.component n (E m y)
      rw [he,F.weights]
    exact hn (congrFun hm ⟨n,hpos⟩)
  exact LinearMap.congr_fun h (ρ k u)

theorem finite_types {B : Type} [CommRing B] [HopfAlgebra ℂ B]
    (d : TauCeti.Comodule ℂ B V)
    (F : R.OrientedFibre (pointRepresentation d)) : FiniteTypeMultiplicities d := by
  letI := d
  intro n a
  letI := a
  intro _
  letI : AddCommGroup (TauCeti.Comodule.Hom ℂ B (Fin n → ℂ) V) :=
    Module.addCommMonoidToAddCommGroup ℂ
  let E : TauCeti.Comodule.Hom ℂ B (Fin n → ℂ) V →ₗ[ℂ] (Fin n → ℂ) →ₗ[ℂ] V :=
    { toFun := fun f ↦ f.toLinearMap
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine F.finite_multiplicity (pointRepresentation a) (M := TauCeti.Comodule.Hom ℂ B (Fin n → ℂ) V) E ?_ ?_
  · exact TauCeti.Comodule.Hom.toLinearMap_injective
  intro f k u
  exact (atPoint_natural k.ofConv f.toLinearMap f.map_coact u).symm

end ClassicalFPP.SectionSix.IntegralDatum.OrientedFibre
