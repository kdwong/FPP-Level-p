import ClassicalFPP.SectionEightTransfer
import ClassicalFPP.SectionEightDeterminantCriterion

/-! The residual fundamental parallelepiped conclusion of Section 8.3
for an interval of at least two entries. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open CategoryTheory Langlands.HarishChandra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2400
set_option maxHeartbeats 880000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open ABPTV SectionFive SectionSix RationalComodule

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation] {D : CompactWeightData P} {n : ℕ}
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  {X : HC.{0} ρP.pair} {μ : CompactType A₀}
  {m : Fin n → ℤ} {hm : Antitone m} {hp : ∀ i j, m i % 2 = m j % 2}
  {d δ r : ℕ} {t : ℤ} {x : Fin (r+1) → ℝ}

namespace StarCoordinates
variable (C : StarCoordinates D n)
local notation "S" => Sites.ofWeight m hm hp

/-- If the ambient form has no pair of opposite signs on the first
level, its residual parameter lies in the fundamental parallelepiped
of the residual root system. No condition on whether the retained
interval is proper is needed. -/
theorem residual_inFPP
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hconn : ∀ a : ℂ ⊗[ℝ] A₀, a*a = a → a = 0 ∨ a = 1)
    (H : ABPTV.InvariantHermitianForm (P := P) ρP X) (hH : H.Nondegenerate)
    (hlow : D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ)
    (hμ : D.IsHighestWeight μ (C.weight m)) (L : Longest (S) d t)
    (e : Fin (r+1) ⊕ (Fin (r+1) ⊕ Fin δ) ≃ Fin d) (hδ : δ ≤ 1)
    (hx : Antitone x) (hn : ∀ i, 0 ≤ x i)
    (pos : 2 ≤ d → ∀ ε, Permitted (S) d t ε → PlanePosition D X μ (C.weight m)
      (C.weight (newRow (S) m d t ε)) x δ ((t:ℝ)/2) (ε:ℝ))
    (hsig : ¬ IndefiniteOn H.toForm (ABPTV.firstLevel ρP D X))
    {g : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
    [IsKilling ℂ (ℂ ⊗[ℝ] g)] (G : PositiveCartan (ℂ ⊗[ℝ] g))
    (b : Module.Basis (Fin d) ℂ (Module.Dual ℂ G.h))
    (hb : Set.range G.rootSystem.root = compactRowCoordinateRoots (Fin 0) b)
    (Λ : G.DominantRealParameter) (ψ : Module.Dual ℂ G.h)
    (hc : G.centralCharacter ψ = G.centralCharacter Λ.val.val)
    (ha : ∀ j, |(b.repr ψ (e j)).re| = entry x δ ((t:ℝ)/2) j) :
    Λ.InFPP ∧ Exponents.Bounds x δ ((t:ℝ)/2) := by
  have hno : ¬OutsideDeterminantSpectrum x δ t := by
    intro hout
    obtain ⟨I,hI⟩ := hout.moving hδ L.bound hn
    exact hsig (C.residual_indefinite hA hconn H hH hlow hμ L e hx hn pos hI)
  refine ⟨?_,(Exponents.no_violation_iff hδ L.bound hx hn).mp hno⟩
  letI : Nonempty (Fin d) := ⟨e (.inl 0)⟩
  by_contra h
  have hout := (OrthogonalSpectrum.outside_iff_typeD G b Λ ψ hc hb).mp
    (Λ.outsideFPP_iff.mpr h)
  exact hno ((signed_spectrum_reindex e (fun i ↦ |(b.repr ψ i).re|)
    (entry x δ ((t:ℝ)/2)) ha).mp hout)

end StarCoordinates
end ClassicalFPP.SectionEight
