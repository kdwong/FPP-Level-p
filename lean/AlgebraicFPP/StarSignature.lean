import SharedGK.Modules.Basic
import AlgebraicFPP.StarSeries

/-! First-level detection from the inducing series of Section 8. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups CategoryTheory Langlands.HarishChandra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2600
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
open RationalComodule SectionSix SectionEight SectionEight.StarCoordinates SectionThree

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {n : ℕ}
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))
  (C : StarCoordinates D n)

variable [Nontrivial (Fin n)] (J : PositiveCartan (ℂ ⊗[ℝ] g₀))

local notation "R" => ambientPresentation P ha

/-- At a lowest compact type take a longest residual interval.
The argument includes the empty interval and the interval of full length.
It applies to both parities of the compact weight. -/
theorem star_firstLevel (K : CompactRealization A₀)
    (hconn : ∀ e : ℂ ⊗[ℝ] A₀, e * e = e → e = 0 ∨ e = 1)
    (T : CompactTorusMap D C.axes 2) (hD : D.HasKillingNorm)
    (hi : GoodRangeSimple (P := P) ha)
    (hseries : HasStarSeries ha C J) : FirstLevelAssertion ha D J := by
  intro X H Λ hs hH hχ hno hout
  letI := (R)
  let Y := inCoordinates (P := P.pairCoordinates) (R) X
  letI : Nontrivial X.obj.V := ((simple_iff_irreducible (R) X).mp hs).1
  letI : Nontrivial Y.V := (inferInstance : Nontrivial X.obj.V)
  obtain ⟨μ,hμ⟩ := D.exists_lowest Y.coaction
  have hl := (D.lowest_joint_iff («R» := (R)) Y μ).mpr hμ
  obtain ⟨w,hw,_⟩ := hμ.2
  obtain ⟨m,hm,hp,rfl⟩ := C.highest_weight T hD hw
  obtain ⟨full,smaller⟩ := hseries X hs Λ hχ ⟨H,hH⟩ μ hl m hm hp hw
  obtain ⟨d,t,L⟩ := (Sites.ofWeight m hm hp).exists_longest
  have hd : d ≤ n := by simpa only [Fintype.card_fin] using L.length_le
  rcases hd.eq_or_lt with eq|lt
  · subst d
    obtain ⟨G,b,ψ,hb,hψ,r,δ,x,e,hδ,hx,hn,hspec,pos⟩ := full t L
    obtain ⟨ν,hν,_⟩ := PositiveCartan.existsUnique_dominantParameter G Λ
    have hc : G.centralCharacter ψ = G.centralCharacter ν.val.val := by
      change G.centralCharacter ψ = ν.centralCharacter
      rw [hν]
      obtain ⟨v,hv⟩ := exists_ne (0 : X.obj.V)
      exact AlgHom.ext fun z ↦ smul_left_injective ℂ hv ((hψ z v).symm.trans (hχ z v))
    exact star_whole ha X C K hconn H hH hl hw L e hδ hx hn G b hb ν ψ hc hspec pos
      ((PositiveCartan.outside_iff_of_same_character hν).mpr hout)
  · obtain ⟨B,hB,hHopf,Q,U,T',hz,hg,res,ch⟩ := smaller d lt t L
    letI := U
    obtain ⟨r,δ,x,e,hδ,hx,hn,hspec,pos⟩ := res
    obtain ⟨ν,hν,_⟩ := PositiveCartan.existsUnique_dominantParameter Q.C Λ
    exact star_proper ha X C T' hs hl hw L hz hg rfl H hH e hδ hx hn hspec pos ch hi ν
      (by rw [hν]; exact hχ) hno ((PositiveCartan.outside_iff_of_same_character hν).mpr hout)

end ClassicalFPP.ABPTV
