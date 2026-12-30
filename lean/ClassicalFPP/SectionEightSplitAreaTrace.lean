import ClassicalFPP.SectionEightSplitPairing
import ClassicalFPP.SectionEightAxisTrace

/-! The pairing of the two normalized character vectors and the traces on the exterior-square multiplicity space. -/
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
open Areas
variable {d : ℕ} {τ : Representation ℂ R.K (Fin d → ℂ)}
  (ε : ℝ) (hs : ε = 1 ∨ ε = -1)
  (e : (Fin d → ℂ) ≃ₗ[ℂ] alternating (Index (r+1) δ))
  (he : ∀ k v, C.exteriorDirection hd ε (e (τ k v)) =
    F.character k • R.pair.adjoint k (C.exteriorDirection hd ε (e v)))
  (U : (Fin (r+1) → ℂ) ≃ₗ[ℂ] τ.IntertwiningMap M.obj.compactAction)
  (hu : ∀ y v, F.value (U y v) = areaDual δ y (e v))
  (V : (Fin (r+1) → ℂ) ≃ₗ[ℂ] τ.IntertwiningMap N.obj.compactAction)
  (hv : ∀ y v, G.value (V y v) = areaDual δ y (e v))

include hΓ hp hr hs he hu hv in
theorem split_area_trace
    (η : GroupLike ℂ (ℂ ⊗[ℝ] A))
    (hη : ∀ D, C.determinantTrace t (P.inclusion D) = tangentFunctional (A₁) D (η : A₁))
    (hχ : ∀ k, R.point k (η : A₁) = F.character k)
    (hGF : G.character = F.character)
    (hF : ∀ (Y : q) w, F.value (M.obj.lieAction Y.val w) = (α) Y * F.value w)
    (hG : ∀ (Y : q) v, G.value (N.obj.lieAction Y.val v) = (β) Y * G.value v) :
    ∃ (B : OppositePairing R Γ N M) (s : ℝ), B.form G.vector F.vector = 1 ∧
      0 < s ∧ ∀ i j : I, (∑ k : Fin d, (B.form (planeMaps V i (Pi.single k 1))
        (planeMaps U j (Pi.single k 1))).re) = if i = j then s else 0 := by
  obtain ⟨Λ,B,h₁,hl,hpos,hB⟩ :=
    C.split_pairing hd T hδ t x K Γ hΓ hp hr F G η hη hχ hGF hF hG
  have hx (i : I) : Γ.lie (C.splitAxis hd i) = C.splitAxis hd i :=
    (hΓ _).trans (hr i)
  obtain ⟨s,hp',h⟩ := C.area_trace_orthogonal hd Γ Λ hpos e F U hu hx hl ε hs he
    G hGF V hv B hB
  exact ⟨B,s,h₁,hp',h⟩

end ClassicalFPP.SectionEight.StarCoordinates
