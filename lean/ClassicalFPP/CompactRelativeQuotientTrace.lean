import ClassicalFPP.CompactRelativeTangentTrace
import ClassicalFPP.FullPairCoordinatesUnimodular

noncomputable section

open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule

namespace ClassicalFPP.LieCochain

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g]
  (H : LieSubalgebra ℂ g) (P : PairCoordinates B g) (Q : PairCoordinates B H)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp H.incl.toLinearMap)
  (hB : AlgebraicPointsSeparate B)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)
  (hQ : Function.Surjective Q.inclusion)
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)

include hP hi hB hinc hder hQ hl h₁ in
/-- The quotient tangent action has trace zero when the ambient adjoint action has
trace zero and the compact tangent pair admits a normalized integral. -/
theorem trace_quotientAdjoint_eq_zero_of_normalizedIntegral
    (htrace : ∀ x : g, LinearMap.trace ℂ g (LieAlgebra.ad ℂ g x) = 0) (x : H) :
    LinearMap.trace ℂ (g ⧸ H.toSubmodule) (quotientAdjointLieHom H x) = 0 := by
  have hbr (p : B →ₐ[ℂ] ℂ) (u v : H) :
      atPoint p Q.adjoint ⁅u, v⁆ = ⁅atPoint p Q.adjoint u, atPoint p Q.adjoint v⁆ := by
    have e := atPoint_subpair_adjoint H P Q hi p
    apply Subtype.ext
    change (atPoint p Q.adjoint ⁅u, v⁆ : g) =
      ⁅(atPoint p Q.adjoint u : g), (atPoint p Q.adjoint v : g)⁆
    rw [e, e, e]
    change atPoint p P.adjoint ⁅(u : g), (v : g)⁆ = _
    simpa only [atPointLieEquiv_apply] using (atPointLieEquiv p P.adjoint hP).map_lie (u : g) (v : g)
  let _ := P.adjoint
  let _ := Q.adjoint
  have hd (D : AlgebraicGroupLieAlgebra ℂ B) (y : H) :
      coactComponent (tangentFunctional B D) y = ⁅Q.inclusion D, y⁆ := by
    let f : Hom ℂ B H g := ⟨H.incl.toLinearMap, hi⟩
    have e := RationalComodule.differential_natural D f y
    change coactComponent (tangentFunctional B D) (y : g) =
      (coactComponent (tangentFunctional B D) y : H) at e
    apply Subtype.ext
    have hc : (Q.inclusion D : g) = P.inclusion D := DFunLike.congr_fun hinc D
    exact e.symm.trans ((hder D (y : g)).trans (congrArg (fun z : g ↦ ⁅z, (y : g)⁆) hc.symm))
  have hn := Q.trace_ad_eq_zero_of_normalizedIntegral hB hQ hbr hd l hl h₁ x
  have h := trace_quotientAdjoint_add H x
  rw [hn, zero_add, htrace] at h
  exact h

end ClassicalFPP.LieCochain
