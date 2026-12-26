import ClassicalFPP.CompactHomAveraging
import ClassicalFPP.RelativeExteriorPair
import Mathlib.LinearAlgebra.Trace

noncomputable section

open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule

namespace ClassicalFPP.PairCoordinates

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {B h : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing h] [LieAlgebra ℂ h]
  [FiniteDimensional ℂ h] (Q : PairCoordinates B h) (hB : AlgebraicPointsSeparate B)
  (hfull : Function.Surjective Q.inclusion)
  (hbr : ∀ (p : B →ₐ[ℂ] ℂ) x y, atPoint p Q.adjoint ⁅x, y⁆ =
    ⁅atPoint p Q.adjoint x, atPoint p Q.adjoint y⁆)
  (hd : letI := Q.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : h),
      coactComponent (tangentFunctional B D) x = ⁅Q.inclusion D, x⁆)
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)

include hB hfull hbr hd hl h₁ in
/-- A normalized integral makes a full algebraic pair's tangent Lie algebra unimodular.
The equivariant complement of the commutator space is central. -/
theorem trace_ad_eq_zero_of_normalizedIntegral (x : h) :
    LinearMap.trace ℂ h (LieAlgebra.ad ℂ h x) = 0 := by
  let br : h × h → h := fun p ↦ ⁅p.1, p.2⁆
  let E : Submodule ℂ h := Submodule.span ℂ (Set.range br)
  have memE (u v : h) : ⁅u, v⁆ ∈ E := Submodule.subset_span ⟨(u, v), rfl⟩
  have hE (p : B →ₐ[ℂ] ℂ) : E ≤ E.comap (atPoint p Q.adjoint) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨u, v⟩, rfl⟩
    change atPoint p Q.adjoint ⁅u, v⁆ ∈ E
    rw [hbr]
    exact memE _ _
  let _ := Q.adjoint
  let I := subcomoduleOfAlgebraicPoints hB Q.adjoint E hE
  let A := RationalComodule.quotient I
  let _ := A
  let q : h →ₗ[ℂ] (h ⧸ I.carrier) := E.mkQ
  let F := RationalComodule.quotientMap I
  obtain ⟨s, hsEquiv, hs⟩ := CompactHecke.exists_colinear_section Q.adjoint A hB l hl h₁
    q F.map_coact E.mkQ_surjective
  let S : Hom ℂ B (h ⧸ I.carrier) h := ⟨s, hsEquiv⟩
  have hsec (v : h ⧸ I.carrier) : q (s v) = v := LinearMap.congr_fun hs v
  have qZero {v : h} (hv : v ∈ E) : q v = 0 :=
    LinearMap.mem_ker.mp (E.ker_mkQ.ge hv)
  have hcentral (u : h) (v : h ⧸ I.carrier) : ⁅u, s v⁆ = 0 := by
    obtain ⟨D, rfl⟩ := hfull u
    have he := RationalComodule.differential_natural D S v
    change coactComponent (tangentFunctional B D) (s v) =
      s (coactComponent (tangentFunctional B D) v) at he
    rw [hd] at he
    have ht : coactComponent (tangentFunctional B D) v = 0 :=
      (hsec _).symm.trans ((congrArg q he).symm.trans (qZero (memE _ _)))
    rw [he, ht, map_zero]
  let t := (LinearMap.trace ℂ h).comp (LieAlgebra.ad ℂ h).toLinearMap
  have ht : E ≤ LinearMap.ker t := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨u, v⟩, rfl⟩
    apply LinearMap.mem_ker.mpr
    change LinearMap.trace ℂ h (LieAlgebra.ad ℂ h ⁅u, v⁆) = 0
    rw [LieHom.map_lie, LinearMap.trace_lie]
  have hx : x - s (q x) ∈ E := by
    apply E.ker_mkQ.le
    apply LinearMap.mem_ker.mpr
    change q (x - s (q x)) = 0
    rw [map_sub, hsec, sub_self]
  have hs0 : LieAlgebra.ad ℂ h (s (q x)) = 0 := by
    apply LinearMap.ext
    intro y
    change ⁅s (q x), y⁆ = 0
    rw [← lie_skew (s (q x)) y, hcentral, neg_zero]
  have ht0 : t (s (q x)) = 0 := by
    change LinearMap.trace ℂ h (LieAlgebra.ad ℂ h (s (q x))) = 0
    rw [hs0, map_zero]
  change t x = 0
  rw [← sub_add_cancel x (s (q x)), map_add, LinearMap.mem_ker.mp (ht hx), ht0, add_zero]

end ClassicalFPP.PairCoordinates
