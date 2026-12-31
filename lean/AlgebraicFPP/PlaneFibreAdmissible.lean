import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRotationSpectrum
import AlgebraicFPP.PlaneCompactRows

/-! Admissibility of the plane coefficient follows from its string projections. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

namespace ClassicalFPP.SectionSeven
open SectionSix


namespace PlaneRotation

attribute [local instance 100] LieRing.ofAssociativeRing



theorem spectrum_injective {r : ℕ} (l : Fin r → ℕ) (hl : ∀ i, 2 ≤ l i) :
    Function.Injective (spectrum l) := by
  intro u v he
  have h (i) : u.1 i = v.1 i ∧ u.2 i = v.2 i := by
    have hi := congrFun he i
    unfold spectrum at hi
    have e : 2 * stringWeight l u.1 u.2 i = 2 * stringWeight l v.1 v.2 i := by exact_mod_cast hi
    have hw := hl i
    rcases Int.units_eq_one_or (u.1 i) with ha|ha <;>
      rcases Int.units_eq_one_or (v.1 i) with hb|hb <;>
        simp [stringWeight,ha,hb] at e ⊢ <;> omega
  exact Prod.ext (funext fun i ↦ (h i).1) (funext fun i ↦ (h i).2)

variable {ι S U W : Type} [Fintype ι] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

theorem finite_by_coordinates (p : S → U →ₗ[ℂ] W) (w : S → ι → ℂ)
    (D : ι → End ℂ W) (hw : Function.Injective w)
    (he : ∀ s i v, D i (p s v) = w s i • p s v)
    (hs : ∀ v, (∀ s, p s v = 0) → v = 0) : Module.Finite ℂ U := by
  let J := {s : S // ∀ i, (D i).HasEigenvalue (w s i)}
  let k : J → ∀ i, (D i).Eigenvalues := fun s i ↦ ⟨w s.val i,s.property i⟩
  have hk : Function.Injective k :=
    fun s t h ↦ Subtype.ext (hw (funext fun i ↦ congrArg Subtype.val (congrFun h i)))
  let _ : Fintype J := Fintype.ofInjective k hk
  refine Module.Finite.of_injective (LinearMap.pi (fun s : J ↦ p s.val)) ?_
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro v hv
  apply hs
  intro s
  by_contra hn
  have hh (i) : (D i).HasEigenvalue (w s i) :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr (he s i v),hn⟩
  exact hn (congrFun hv (⟨s,hh⟩ : J))

#print axioms finite_by_coordinates
end PlaneRotation
open Module Representation ClassicalFPP.SpinClifford
open ClassicalFPP.RationalComodule Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct Classical
variable {r : ℕ} {l : Fin r → ℕ}
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {L M V X R : Type} [AddCommGroup L] [Module ℂ L]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup R] [Module ℂ R]
  {A G : Type} [Fintype A] [Group G]
  {F : CliffordAlgebra (form A) →ₐ[ℂ] End ℂ X}
  {e : PairedAxes r A} {θ : ℂ} {δ : Representation ℂ G R}
  {u : V} {b : V →ₗ[ℂ] X →ₗ[ℂ] M} {H : Fin r → End ℂ V}
  {c : TauCeti.Comodule ℂ B M} {d : TauCeti.Comodule ℂ B L}


namespace PlaneFibre

variable (J : PlaneFibre l u F e θ δ b H c d)


include J in
theorem finite [FiniteDimensional ℂ R] (hl : ∀ i, 2 ≤ l i) :
    FiniteTypeMultiplicities d := by
  intro n z _
  let _ := d
  let _ := z
  let _ : AddCommGroup (Hom ℂ B (Fin n → ℂ) L) := Module.addCommMonoidToAddCommGroup ℂ
  let p (s : (Fin r → ℤˣ) × (Fin r → ℕ)) :
      Hom ℂ B (Fin n → ℂ) L →ₗ[ℂ] ((Fin n → ℂ) →ₗ[ℂ] R) :=
    { toFun f := (J.pr s.1 s.2) ∘ₗ f.toLinearMap
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  let D (i) : End ℂ ((Fin n → ℂ) →ₗ[ℂ] R) :=
    { toFun f := f ∘ₗ rowAction z (J.rotation i)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  refine PlaneRotation.finite_by_coordinates p (PlaneRotation.spectrum l) D
    (PlaneRotation.spectrum_injective l hl) ?_ ?_
  · intro s i f
    apply LinearMap.ext
    intro v
    change J.pr s.1 s.2 (f (rowAction z (J.rotation i) v)) = _
    rw [←rowAction_natural,J.weight]
    rfl
  intro f hf
  apply Hom.ext
  intro v
  exact J.separate _ fun a m ↦ LinearMap.congr_fun (hf (a,m)) v

#print axioms finite
end PlaneFibre
end ClassicalFPP.SectionSeven
