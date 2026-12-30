import ClassicalFPP.SectionEightTransfer
import ClassicalFPP.SectionEightFullMoving

/-! The two cases of the first-level argument for the quaternionic orthogonal groups. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open CategoryTheory Langlands.HarishChandra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2400
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open ABPTV SectionFive RationalComodule

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation] {D : CompactWeightData P} {n : ℕ}

  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  {X : Langlands.HarishChandra.HC.{0} ρP.pair} {μ : CompactType A₀}
  {m : Fin n → ℤ} {hm : Antitone m} {hp : ∀ i j, m i % 2 = m j % 2}
  {d δ r : ℕ} {t ε : ℤ}
open SectionThree SectionSix SectionSix.IntegralDatum
namespace StarCoordinates
variable (C : StarCoordinates D n) {x : Fin r → ℝ}
local notation "S" => Sites.ofWeight m hm hp
local notation "twist₀" => (t:ℝ)/2

/-- When the retained interval fills the compact row, no choice of a proper
parabolic is used. The coordinates of the infinitesimal character are
arbitrary up to simultaneous transport of the roots and the chamber. -/
theorem whole_interval
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hconn : ∀ e : ℂ ⊗[ℝ] A₀, e * e = e → e = 0 ∨ e = 1)
    (H : ABPTV.InvariantHermitianForm (P := P) ρP X) (hH : H.Nondegenerate)
    (hlow : D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρP X).coaction μ) (hμ : D.IsHighestWeight μ (C.weight m))
    (L : Longest (S) n t) (e : Fin r ⊕ (Fin r ⊕ Fin δ) ≃ Fin n)
    (hδ : δ ≤ 1) (hx : Antitone x) (hn : ∀ i, 0 ≤ x i)
    (G : PositiveCartan (ℂ ⊗[ℝ] g₀))
    (b : Module.Basis (Fin n) ℂ (Module.Dual ℂ G.h))
    (hb : Set.range G.rootSystem.root = compactRowCoordinateRoots (Fin 0) b)
    (Λ : G.DominantRealParameter) (ψ : Module.Dual ℂ G.h)
    (hc : G.centralCharacter ψ = G.centralCharacter Λ.val.val)
    (ha : ∀ j, |(b.repr ψ (L.index (e j))).re| = entry x δ (twist₀) j)
    (pos : 2 ≤ n → ∀ ε, Permitted (S) n t ε → PlanePosition D X μ (C.weight m)
      (C.weight (newRow (S) m n t ε)) x δ (twist₀) (ε:ℝ))
    (hout : Λ.OutsideFPP) :
    IndefiniteOn H.toForm (ABPTV.firstLevel ρP D X) := by
  obtain ⟨I,move⟩ := L.full_moving e hδ hn G b hb Λ ψ hc ha hout
  exact C.residual_indefinite hA hconn H hH hlow hμ L e hx hn pos move

end StarCoordinates
end ClassicalFPP.SectionEight
