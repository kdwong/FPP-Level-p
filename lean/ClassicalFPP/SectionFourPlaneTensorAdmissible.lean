import ClassicalFPP.UnitaryPairDecomposition
import ClassicalFPP.SectionFourSignPlaneTensorDegrees
import ClassicalFPP.SectionFourPlaneDiscreteSeriesOrthogonalSum
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! Compact admissibility of the tensor of the discrete planes. -/

noncomputable section
open Module Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped Classical
set_option autoImplicit false

namespace ClassicalFPP.OrdinaryInduction.DiscretePlaneTensorRealization
open SectionFour.RealPlane

variable {B g I : Type} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [Fintype I] [DecidableEq I]
  {P : GKCoordinates B g} [P.Presentation] {X : Representations.{0} P}
  {plane : I → g →ₗ⁅ℂ⁆ planeLie}
  {compact : I → planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B} {χ : GroupLike ℂ B}

/-- The weights of the individual compact circles separate the basis.
A compact map from a finite-dimensional representation can use only
weights occurring on the duals of its circle differentials. -/
theorem compactAdmissible_of_circle_generators
    {k : I → ℕ} (R : DiscretePlaneTensorRealization X k plane compact χ)
    (hk : ∀ i, 0 < k i)
    (D : I → AlgebraicGroupLieAlgebra ℂ B)
    (hD : ∀ i j, plane j (P.inclusion (D i)) = if i = j then planeH else 0) :
    X.CompactAdmissible := by
  intro V _ _ _ c
  let _ := c
  let _ := X.coaction
  let A (i : I) : Module.End ℂ V := TauCeti.Comodule.coactComponent (tangentFunctional B (D i))
  let Adual (i : I) : Module.End ℂ (Module.Dual ℂ V) := (A i).dualMap
  let w (i : I) (u : I → Bool × ℕ) := planeDiscreteWeight (k i) (u i).1 (u i).2
  let S := {u : I → Bool × ℕ | ∀ i, (Adual i).HasEigenvalue (w i u)}
  let e : S → ∀ i, (Adual i).Eigenvalues := fun u i ↦ ⟨w i u.val, u.property i⟩
  have he : Function.Injective e := by
    intro u z h
    apply Subtype.ext
    funext i
    exact planeDiscreteWeight_injective (k i) (hk i) (congrArg Subtype.val (congrFun h i))
  let _ : Finite S := Finite.of_injective e he
  let _ := Fintype.ofFinite S
  let L := TauCeti.Comodule.Hom ℂ B V X.V
  let coord (f : L) (u : I → Bool × ℕ) := (R.basis.coord u).comp f.toLinearMap
  have hs (f : L) (u) (h : coord f u ≠ 0) : u ∈ S := by
    intro i
    let a : I → ℂ := fun j ↦ if i = j then 1 else 0
    have ha (j : I) : plane j (P.inclusion (D i)) = a j • planeH := by
      rw [hD]
      by_cases hij : i = j <;> simp [a, hij]
    have hw : (∑ j, a j * w j u) = w i u := by simp [a]
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := coord f u)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, h⟩
    apply LinearMap.ext
    intro v
    have hv : f (A i v) = X.action (P.inclusion (D i)) (f v) :=
      (differential_natural (D i) f v).symm.trans (LinearMap.congr_fun (X.differential (D i)) (f v)).symm
    change R.basis.coord u (f (A i v)) = w i u * R.basis.coord u (f v)
    rw [hv, R.cartan_coord _ a ha]
    exact congrArg (· * R.basis.coord u (f v)) hw
  let J : L →ₗ[ℂ] (S → Module.Dual ℂ V) :=
    { toFun := fun f u ↦ coord f u.val
      map_add' := fun f h ↦ funext fun u ↦ LinearMap.ext fun v ↦ map_add (R.basis.coord u.val) (f v) (h v)
      map_smul' := fun a f ↦ funext fun u ↦ LinearMap.ext fun v ↦ map_smul (R.basis.coord u.val) a (f v) }
  apply Module.Finite.of_injective J
  intro f h eq
  apply TauCeti.Comodule.Hom.ext
  intro v
  apply R.basis.repr.injective
  ext u
  change coord f u v = coord h u v
  by_cases hu : u ∈ S
  · exact LinearMap.congr_fun (congrFun eq ⟨u, hu⟩) v
  · have hf : coord f u = 0 := Classical.byContradiction fun hn ↦ hu (hs f u hn)
    have hh : coord h u = 0 := Classical.byContradiction fun hn ↦ hu (hs h u hn)
    rw [hf, hh]

end ClassicalFPP.OrdinaryInduction.DiscretePlaneTensorRealization
