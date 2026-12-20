import ClassicalFPP.SectionFourCentralOrdinaryCompactFiberEquiv
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda

/-! Rational projections onto any collection of the actual orthogonal
factors of the full compact ordinary Levi. -/

noncomputable section

open CategoryTheory Matrix WithConv
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)

local notation "O" => centralOriginalOrdinaryCompactCoordinateAlgebra s hs

/-- Retain precisely the orthogonal factors indexed by U. -/
def centralOrdinaryCompactFiberMask
    (U : Finset (Fin (n - s))) (S : Type) [CommRing S] [Algebra ℝ S] :
    centralOrdinaryCompactFiberGroups s hs S →*
      centralOrdinaryCompactFiberGroups s hs S where
  toFun K q := if q ∈ U then K q else 1
  map_one' := by ext q; simp
  map_mul' K L := by ext q; by_cases hq : q ∈ U <;> simp [hq]

/-- Projection onto a collection of full orthogonal factors, including
their disconnected components, on points over every real algebra. -/
def centralOrdinaryCompactPointProjection
    (U : Finset (Fin (n - s))) (S : Type) [CommRing S] [Algebra ℝ S] :
    WithConv (O →ₐ[ℝ] S) →* WithConv (O →ₐ[ℝ] S) :=
  (centralOrdinaryCompactFiberPointsMulEquiv s hs S).symm.toMonoidHom.comp
    ((centralOrdinaryCompactFiberMask s hs U S).comp
      (centralOrdinaryCompactFiberPointsMulEquiv s hs S).toMonoidHom)

theorem centralOrdinaryCompactPointProjection_fiber
    (U : Finset (Fin (n - s))) (S : Type) [CommRing S] [Algebra ℝ S]
    (p : WithConv (O →ₐ[ℝ] S)) (q : Fin (n - s)) :
    centralOriginalOrdinaryCompactPointFiberMatrix s hs S
      (centralOrdinaryCompactPointProjection s hs U S p).ofConv q =
        if q ∈ U then centralOriginalOrdinaryCompactPointFiberMatrix s hs S p.ofConv q
        else 1 := by
  have h := congrArg (fun K : centralOrdinaryCompactFiberGroups s hs S ↦ (K q).val)
    ((centralOrdinaryCompactFiberPointsMulEquiv s hs S).apply_symm_apply
      (centralOrdinaryCompactFiberMask s hs U S
        (centralOrdinaryCompactFiberPointsMulEquiv s hs S p)))
  rw [centralOrdinaryCompactFiberPointsMulEquiv_matrix] at h
  change centralOriginalOrdinaryCompactPointFiberMatrix s hs S
      (centralOrdinaryCompactPointProjection s hs U S p).ofConv q = (if q ∈ U then
    (centralOrdinaryCompactFiberPointsMulEquiv s hs S p) q else 1).val at h
  by_cases hq : q ∈ U
  · simp only [hq, if_true] at h ⊢
    exact h.trans (centralOrdinaryCompactFiberPointsMulEquiv_matrix s hs S p q)
  · simpa only [hq, if_false, OneMemClass.coe_one] using h

/-- These projections commute with arbitrary changes of the real
coefficient algebra. -/
theorem centralOrdinaryCompactPointProjection_natural
    (U : Finset (Fin (n - s))) {S T : Type}
    [CommRing S] [Algebra ℝ S] [CommRing T] [Algebra ℝ T]
    (f : S →ₐ[ℝ] T) (p : WithConv (O →ₐ[ℝ] S)) :
    (centralOrdinaryCompactPointProjection s hs U T (toConv (f.comp p.ofConv))).ofConv =
      f.comp (centralOrdinaryCompactPointProjection s hs U S p).ofConv := by
  apply centralOriginalOrdinaryCompactPointFibers_injective s hs T
  intro q
  calc
    _ = if q ∈ U then centralOriginalOrdinaryCompactPointFiberMatrix s hs T
        (f.comp p.ofConv) q else 1 :=
      centralOrdinaryCompactPointProjection_fiber s hs U T _ q
    _ = (if q ∈ U then centralOriginalOrdinaryCompactPointFiberMatrix s hs S
        p.ofConv q else 1).map f := by
      rw [centralOrdinaryCompactFiberPoints_natural]
      by_cases hq : q ∈ U <;>
        simp only [hq, if_true, if_false, Matrix.map_one _ (map_zero f) (map_one f)]
    _ = _ := by
      rw [centralOrdinaryCompactFiberPoints_natural,
        centralOrdinaryCompactPointProjection_fiber]

/-- The natural group projection on the functor of points. -/
def centralOrdinaryCompactProjectionPointsMap (U : Finset (Fin (n - s))) :
    TauCeti.HopfAlgebra.pointsFunctor (R := ℝ) (H := O) ⟶
      TauCeti.HopfAlgebra.pointsFunctor (R := ℝ) (H := O) where
  app S := GrpCat.ofHom (centralOrdinaryCompactPointProjection s hs U S)
  naturality {S T} f := by
    ext p
    apply WithConv.ofConv_injective
    exact centralOrdinaryCompactPointProjection_natural s hs U f.hom p

/-- The rational Hopf algebra morphism representing projection onto the
specified factors. Thus the factor restrictions of compact modules are
rational restrictions of the actual compact group. -/
def centralOrdinaryCompactProjection (U : Finset (Fin (n - s))) : O ⟶ O :=
  TauCeti.CommHopfAlgCat.homOfPointsMap
    (centralOrdinaryCompactProjectionPointsMap s hs U)

theorem centralOrdinaryCompactProjection_atPoint
    (U : Finset (Fin (n - s))) (S : Type) [CommRing S] [Algebra ℝ S]
    (p : O →ₐ[ℝ] S) :
    p.comp (centralOrdinaryCompactProjection s hs U).hom.toAlgHom =
      (centralOrdinaryCompactPointProjection s hs U S (toConv p)).ofConv := by
  have h := congrArg
    (fun F : TauCeti.HopfAlgebra.pointsFunctor (R := ℝ) (H := O) ⟶
        TauCeti.HopfAlgebra.pointsFunctor (R := ℝ) (H := O) ↦
      ((F.app (CommAlgCat.of ℝ S)) (toConv p)).ofConv)
    (TauCeti.CommHopfAlgCat.mapPointsFunctor_homOfPointsMap
      (centralOrdinaryCompactProjectionPointsMap s hs U))
  exact h

theorem centralOrdinaryCompactPointProjection_factors
    (U : Finset (Fin (n - s))) (S : Type) [CommRing S] [Algebra ℝ S]
    (p : WithConv (O →ₐ[ℝ] S)) :
    centralOrdinaryCompactFiberPointsMulEquiv s hs S
        (centralOrdinaryCompactPointProjection s hs U S p) =
      centralOrdinaryCompactFiberMask s hs U S
        (centralOrdinaryCompactFiberPointsMulEquiv s hs S p) :=
  (centralOrdinaryCompactFiberPointsMulEquiv s hs S).apply_symm_apply _

theorem centralOrdinaryCompactPointProjection_comp
    (U V : Finset (Fin (n - s))) (S : Type) [CommRing S] [Algebra ℝ S]
    (p : WithConv (O →ₐ[ℝ] S)) :
    centralOrdinaryCompactPointProjection s hs U S
        (centralOrdinaryCompactPointProjection s hs V S p) =
      centralOrdinaryCompactPointProjection s hs (U ∩ V) S p := by
  apply (centralOrdinaryCompactFiberPointsMulEquiv s hs S).injective
  rw [centralOrdinaryCompactPointProjection_factors,
    centralOrdinaryCompactPointProjection_factors,
    centralOrdinaryCompactPointProjection_factors]
  funext q
  change (if q ∈ U then (if q ∈ V then _ else 1) else 1) =
    (if q ∈ U ∩ V then _ else 1)
  by_cases hU : q ∈ U <;> by_cases hV : q ∈ V <;> simp [hU, hV]

theorem centralOrdinaryCompactPointProjection_univ
    (S : Type) [CommRing S] [Algebra ℝ S] (p : WithConv (O →ₐ[ℝ] S)) :
    centralOrdinaryCompactPointProjection s hs Finset.univ S p = p := by
  apply (centralOrdinaryCompactFiberPointsMulEquiv s hs S).injective
  rw [centralOrdinaryCompactPointProjection_factors]
  funext q
  simp [centralOrdinaryCompactFiberMask]

/-- Every compact point is the product of its two complementary factor
projections. -/
theorem centralOrdinaryCompactPointProjection_mul_compl
    (U : Finset (Fin (n - s))) (S : Type) [CommRing S] [Algebra ℝ S]
    (p : WithConv (O →ₐ[ℝ] S)) :
    centralOrdinaryCompactPointProjection s hs U S p *
        centralOrdinaryCompactPointProjection s hs Uᶜ S p = p := by
  apply (centralOrdinaryCompactFiberPointsMulEquiv s hs S).injective
  rw [map_mul, centralOrdinaryCompactPointProjection_factors,
    centralOrdinaryCompactPointProjection_factors]
  funext q
  by_cases hq : q ∈ U <;> simp [centralOrdinaryCompactFiberMask, hq]

/-- The rational projections compose by intersection of their sets of
factors. In particular each projection is idempotent. -/
theorem centralOrdinaryCompactProjection_comp
    (U V : Finset (Fin (n - s))) :
    centralOrdinaryCompactProjection s hs U ≫ centralOrdinaryCompactProjection s hs V =
      centralOrdinaryCompactProjection s hs (U ∩ V) := by
  have h : centralOrdinaryCompactProjectionPointsMap s hs V ≫
        centralOrdinaryCompactProjectionPointsMap s hs U =
      centralOrdinaryCompactProjectionPointsMap s hs (U ∩ V) := by
    ext S p
    exact centralOrdinaryCompactPointProjection_comp s hs U V S p
  change TauCeti.CommHopfAlgCat.homOfPointsMap _ ≫
      TauCeti.CommHopfAlgCat.homOfPointsMap _ = _
  rw [← TauCeti.CommHopfAlgCat.homOfPointsMap_comp, h]
  rfl

theorem centralOrdinaryCompactProjection_idempotent
    (U : Finset (Fin (n - s))) :
    centralOrdinaryCompactProjection s hs U ≫ centralOrdinaryCompactProjection s hs U =
      centralOrdinaryCompactProjection s hs U := by
  rw [centralOrdinaryCompactProjection_comp, Finset.inter_self]

theorem centralOrdinaryCompactProjection_univ :
    centralOrdinaryCompactProjection s hs Finset.univ = 𝟙 O := by
  have h : centralOrdinaryCompactProjectionPointsMap s hs Finset.univ = 𝟙 _ := by
    ext S p
    exact centralOrdinaryCompactPointProjection_univ s hs S p
  rw [centralOrdinaryCompactProjection, h,
    TauCeti.CommHopfAlgCat.homOfPointsMap_id]

end ClassicalFPP.SectionFour
