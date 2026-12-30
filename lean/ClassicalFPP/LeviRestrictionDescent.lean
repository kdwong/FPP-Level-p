import ClassicalFPP.SectionFourTrivialIntermediateComparison

/-! Descent of an endomorphism through a restriction to a Levi. -/

noncomputable section

open CategoryTheory
open ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 180000

namespace ClassicalFPP.SectionFour

variable {A B g l : Type} [CommRing A] [CommRing B] [HopfAlgebra ℂ A] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B l} [Q.Presentation]
    {X : Representations.{0} P} {Y : Representations.{0} Q}

/-- Intertwining at the compact points of an algebraic pair. -/
theorem morphism_at_point {X' : Representations.{0} P} (p : X ⟶ X') (k : A →ₐ[ℂ] ℂ) (v : X.V) :
    atPoint k X'.coaction (Representations.linearMap p v) =
      Representations.linearMap p (atPoint k X.coaction v) :=
  atPoint_natural k (Representations.linearMap p) (Representations.morphism_intertwines p).2.symm v

/-- A surjective restriction intertwines the compact action and
intertwines the Lie action up to a scalar character. Any endomorphism
preserving its kernel therefore descends to a Levi endomorphism. -/
theorem descends_to_levi (r : A →ₐ[ℂ] B) (hB : AlgebraicPointsSeparate B)
    (R : X.V →ₗ[ℂ] Y.V) (hs : Function.Surjective R)
    (hK : ∀ (k : B →ₐ[ℂ] ℂ) v, atPoint k Y.coaction (R v) =
      R (atPoint (k.comp r) X.coaction v))
    (hL : ∀ y : l, ∃ (z : g) (a : ℂ), ∀ v,
      R (X.action z v) = Y.action y (R v) + a • R v)
    (p : X ⟶ X) (hker : ∀ v, R v = 0 → R (Representations.linearMap p v) = 0) :
    ∃ t : Y ⟶ Y, ∀ v, R (Representations.linearMap p v) = Representations.linearMap t (R v) := by
  obtain ⟨s, hs'⟩ := R.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  let a := R.comp ((Representations.linearMap p).comp s)
  have ha (v : X.V) : R (Representations.linearMap p v) = a (R v) := by
    have he := LinearMap.congr_fun hs' (R v)
    change R (s (R v)) = R v at he
    have hv := hker (v - s (R v)) (by rw [map_sub, he, sub_self])
    rw [map_sub, map_sub, sub_eq_zero] at hv
    exact hv
  refine ⟨Representations.ofMap a ⟨?_, ?_⟩, ha⟩
  · intro y u
    obtain ⟨v, rfl⟩ := hs u
    obtain ⟨z, c, hc⟩ := hL y
    have hm : Representations.linearMap p (X.action z v) =
        X.action z (Representations.linearMap p v) := (Representations.morphism_intertwines p).1 z v
    have he := ha (X.action z v)
    rw [hm, hc, hc, map_add, map_smul, ha, add_left_inj] at he
    exact he.symm
  · let _ := Y.coaction
    let i : (pointRepresentation Y.coaction).IntertwiningMap (pointRepresentation Y.coaction) :=
      ⟨a, fun k ↦ LinearMap.ext fun u ↦ by
        obtain ⟨v, rfl⟩ := hs u
        change a (atPoint k.ofConv Y.coaction (R v)) = atPoint k.ofConv Y.coaction (a (R v))
        rw [hK, ← ha, ← ha, hK, morphism_at_point]⟩
    exact ((pointHomEquiv hB Y.coaction Y.coaction).symm i).map_coact.symm

end ClassicalFPP.SectionFour
