import AlgebraicFPP.GenericCompactOrder

/-! Change of presentation at a fixed parameter of an affine family. -/
noncomputable section
open CategoryTheory Langlands.HarishChandra
open scoped TensorProduct
namespace ClassicalFPP.Representations
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {B g : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation] {S T : Representations.{0} P}
  {M : ℂ → Representations.{0} P}

/-- Only the special member of the family is replaced. The moving
modules and their generic isomorphisms remain the same. -/
theorem HasAffineMotion.precompose (h : S.HasAffineMotion M) (e : T ≅ S) :
    T.HasAffineMotion M := by
  obtain ⟨E,a,hE,ha⟩ := h
  let j : T.V ≃ₗ[ℂ] S.V := LinearEquiv.ofBijective (linearMap e.hom)
    ⟨injective_of_mono e.hom, surjective_of_epi e.hom⟩
  refine ⟨fun t ↦ j.trans (E t), fun X ↦ j.symm.toLinearMap.comp ((a X).comp j.toLinearMap),
    ?_, ?_⟩
  · intro t
    apply (colinear_iff T (M t) _).mpr
    intro k v
    change E t (j (T.compactAction k v)) = (M t).compactAction k (E t (j v))
    have hj : j (T.compactAction k v) = S.compactAction k (j v) := GK.group e.hom k v
    rw [hj]
    exact (colinear_iff S (M t) _).mp (hE t) k (j v)
  · intro t X v
    change E t (j (T.action X v + t • j.symm (a X (j v)))) =
      (M t).action X (E t (j v))
    have hj : j (T.action X v) = S.action X (j v) := GK.lie e.hom X v
    rw [map_add, hj, map_smul, LinearEquiv.apply_symm_apply]
    exact ha t X (j v)

end ClassicalFPP.Representations

namespace ClassicalFPP.SectionThree
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) (ℂ ⊗[ℝ] g)} [P.Presentation]
  {S T S' T' : ClassicalFPP.Representations.{0} P}

theorem GenericOrder.symm (h : GenericOrder S T) : GenericOrder T S := by
  obtain ⟨M,N,hM,hN,h⟩ := h
  refine ⟨N,M,hN,hM,h.mono ?_⟩
  rintro t ⟨e⟩
  exact ⟨e.symm⟩

theorem GenericOrder.congr (h : GenericOrder S T) (e : S' ≅ S) (f : T ≅ T') :
    GenericOrder S' T' := by
  obtain ⟨M,N,hM,hN,hi⟩ := h
  exact ⟨M,N,hM.precompose e,hN.precompose f.symm,hi⟩

end ClassicalFPP.SectionThree
