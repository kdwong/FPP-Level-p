import AlgebraicFPP.CompactEigenLift
import SharedGK.Subquotients.Subobjects

/-! Passage of mutually generating compact lines to arbitrary subquotients. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.HarishChandra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace Representations
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation] {X Y : Representations.{0} P}

variable {Z : Representations.{0} P}

/-- The image of a Lie submodule contains the cyclic space of every
one of its vectors. -/
theorem InCyclic.image (i : X ⟶ Y) {v : X.V} {w : Y.V}
    (h : Y.InCyclic (linearMap i v) w)
    (U : Submodule ℂ X.V) (hu : ∀ x u, u ∈ U → X.action x u ∈ U) (hv : v ∈ U) :
    ∃ t, t ∈ U ∧ linearMap i t = w := by
  apply h (U.map (linearMap i)) _ ⟨v,hv,rfl⟩
  rintro x _ ⟨z,hz,rfl⟩
  exact ⟨_,hu x z hz,(morphism_intertwines i).1 x z⟩

/-- Mutually generating compact lines survive together in any
subquotient. No simplicity assumption is needed. -/
theorem IsSubquotient.transfer_line (h : IsSubquotient X Z)
    (hred : IsLinearlyReductive.{0} A) {χ ψ : g → ℂ}
    (ht : ∀ v, v ≠ 0 → Z.CompactEigen χ v →
      ∃ w, Z.CompactEigen ψ w ∧ Z.InCyclic v w ∧ Z.InCyclic w v)
    (hx : ∃ v, v ≠ 0 ∧ X.CompactEigen χ v) :
    ∃ w, w ≠ 0 ∧ X.CompactEigen ψ w := by
  obtain ⟨S,i,q,hi,hq⟩ := h
  obtain ⟨v,hv,hv'⟩ := hx
  obtain ⟨a,ha,ha'⟩ := hv'.lift hred q hq
  have hn : linearMap i a ≠ 0 := by
    intro he
    exact hv (ha.symm.trans ((congrArg (linearMap q)
      (hi (he.trans (map_zero _).symm))).trans (map_zero _)))
  obtain ⟨w,hw,hw',hv''⟩ := ht _ hn (ha'.map i)
  obtain ⟨b,_,rfl⟩ := hw'.image i ⊤ (fun _ _ _ ↦ Submodule.mem_top) Submodule.mem_top
  refine ⟨linearMap q b,?_,(CompactEigen.of_injective i hi hw).map q⟩
  intro he
  have hk (x u) (hu : u ∈ LinearMap.ker (linearMap q)) :
      S.action x u ∈ LinearMap.ker (linearMap q) := by
    apply LinearMap.mem_ker.mpr
    exact ((morphism_intertwines q).1 x u).trans
      ((congrArg (X.action x) (LinearMap.mem_ker.mp hu)).trans (map_zero _))
  obtain ⟨t,ht',he'⟩ := hv''.image i _ hk (LinearMap.mem_ker.mpr he)
  have e := hi he'
  subst t
  exact hv (ha.symm.trans (LinearMap.mem_ker.mp ht'))

end Representations

end ClassicalFPP
