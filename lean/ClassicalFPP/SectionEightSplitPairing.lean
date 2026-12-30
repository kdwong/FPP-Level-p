import ClassicalFPP.SectionEightOppositeTrace
import ClassicalFPP.SectionEightLineOppositePairing
import AlgebraicFPP.CompactRealization
import AlgebraicFPP.CharacterUnitaryDifferential
import AlgebraicFPP.SphericalOpposite

/-! The invariant integral pairing for normalized induction at opposite real parameters. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open RationalComodule Langlands.HarishChandra CategoryTheory DualTraceFamilies
open SectionNine
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*(r+1) + δ)
  {z : Fin n → ℝ} (T : DiagonalChamber C z) (hδ : δ ≤ 1)
  (t : ℂ) (x : Fin (r+1) → ℝ)

local notation "I" => Fin (r+1)
local notation "q" => C.splitParabolic hd
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "H" => C.splitElement hd
local notation "L" => C.defining

open ABPTV WithConv CompactMultiplicity
open scoped ComplexConjugate
variable [R : P.pairCoordinates.Presentation] (K : CompactRealization A)
  (Γ : PairConjugation P.pairCoordinates)
  (hΓ : ∀ X, Γ.lie X = complexificationConjugation g X)
  (hp : ∀ k, Γ.coordinate.point (K.complexPoints k) = K.complexPoints k)
  (hr : ∀ i, complexificationConjugation g (C.splitAxis hd i) = C.splitAxis hd i)
  {M N : HC.{0} R.pair} (F : CharacterCoefficient R M) (G : CharacterCoefficient R N)
local notation "A₁" => ℂ ⊗[ℝ] A
local notation "α" => C.inducingDifferential hd T hδ t x
local notation "β" => C.inducingDifferential hd T hδ t (-x)
local notation "τ₀" => C.parabolicConjugate hd Γ hΓ hr

include hΓ hp hr in
theorem split_pairing
    (η : GroupLike ℂ (ℂ ⊗[ℝ] A))
    (hη : ∀ D, C.determinantTrace t (P.inclusion D) = tangentFunctional (A₁) D (η : A₁))
    (hχ : ∀ k, R.point k (η : A₁) = F.character k)
    (hGF : G.character = F.character)
    (hF : ∀ (Y : q) w, F.value (M.obj.lieAction Y.val w) = (α) Y * F.value w)
    (hG : ∀ (Y : q) v, G.value (N.obj.lieAction Y.val v) = (β) Y * G.value v) :
    ∃ (Λ : Module.Dual ℂ (A₁)) (B : OppositePairing R Γ N M),
      B.form G.vector F.vector = 1 ∧ CompactHecke.IsLeftIntegral (toConv Λ) ∧
      (∀ a, a ≠ 0 → 0 < (Λ (Γ.coordinate.equiv a * a)).re) ∧
      ∀ v w, B.form v w =
        Λ (Γ.coordinate.equiv (G.normalizedCoefficient v) * F.normalizedCoefficient w) := by
  obtain ⟨Λ,h₁,hl,_,hright,hpos⟩ := exists_biinvariant_positive Γ.coordinate
    K.complexPoints K.regular K.separating hp
  have hs (D) : conj (C.determinantTrace t (P.inclusion (Γ.coordinate.tangent D))) +
      C.determinantTrace t (P.inclusion D) = 0 := by
    rw [hη,hη]
    exact F.unitary_differential Γ.coordinate Λ hright hpos η hχ D
  obtain ⟨u⟩ := P.ordinary_trace_coordinates (H) (C.real_splitElement hd hr)
    Γ hΓ (T.split_spans hd hδ)
  obtain ⟨B,hB⟩ := OppositePairing.normalized_integral (γ := Γ) F G Λ K.complexPoints
    K.separating hp hl hright (q) u (α) (fun Y ↦ (β) ((τ₀) Y)) hF
    (fun Y ↦ hG ((τ₀) Y)) (C.opposite_trace hd T hδ t x Γ hΓ hr hs) hGF hpos
  refine ⟨Λ,B,?_,hl,hpos,hB⟩
  rw [hB,G.vector_coefficient,F.vector_coefficient,Γ.coordinate.map_one,mul_one,h₁]

end ClassicalFPP.SectionEight.StarCoordinates
