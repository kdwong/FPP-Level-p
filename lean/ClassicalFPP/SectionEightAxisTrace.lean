import ClassicalFPP.SectionEightAxisIntegral
import ClassicalFPP.SectionEightAxisNorm
import ClassicalFPP.SectionEightOppositePairing

/-! Orthogonality and a common strictly positive trace on the area maps. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open Areas
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*(r+1) + δ)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
open RationalComodule

open CategoryTheory ABPTV Langlands.HarishChandra WithConv
local notation "B₀" => ℂ ⊗[ℝ] A
local notation "I" => Fin (r+1)
local notation "A₀" i:arg => C.splitAxis hd i
variable [R : P.pairCoordinates.Presentation]
variable (γ : PairConjugation P.pairCoordinates) (Λ : Module.Dual ℂ (ℂ ⊗[ℝ] A))
  (hpos : ∀ a, a ≠ 0 → 0 < (Λ (γ.coordinate.equiv a * a)).re)
  {d : ℕ} {τ : Representation ℂ R.K (Fin d → ℂ)}
  (e : (Fin d → ℂ) ≃ₗ[ℂ] alternating (Index (r+1) δ))
  {M : HC.{0} R.pair} (F : CharacterCoefficient R M)
  (U : (Fin (r+1) → ℂ) ≃ₗ[ℂ] τ.IntertwiningMap M.obj.compactAction)
  (hu : ∀ z v, F.value (U z v) = areaDual δ z (e v))
variable (hr : ∀ i, γ.lie (C.splitAxis hd i) = C.splitAxis hd i)
  (hl : CompactHecke.IsLeftIntegral (toConv Λ))
  (ε : ℝ) (hs : ε = 1 ∨ ε = -1)
  (he : ∀ k v, C.exteriorDirection hd ε (e (τ k v)) =
    F.character k • R.pair.adjoint k (C.exteriorDirection hd ε (e v)))
  {N : HC.{0} R.pair} (G : CharacterCoefficient R N)
  (hχ : G.character = F.character)
  (V : (Fin (r+1) → ℂ) ≃ₗ[ℂ] τ.IntertwiningMap N.obj.compactAction)
  (hv : ∀ z v, G.value (V z v) = areaDual δ z (e v))
  (B : OppositePairing R γ N M)
  (hB : ∀ v w, B.form v w =
    Λ (γ.coordinate.equiv (G.normalizedCoefficient v) * F.normalizedCoefficient w))

include hpos hu hr hl hs he hχ hv hB in
theorem area_trace_orthogonal :
    ∃ s : ℝ, 0 < s ∧ ∀ i j : I,
      (∑ k : Fin d, (B.form (planeMaps V i (Pi.single k 1))
        (planeMaps U j (Pi.single k 1))).re) = if i = j then s else 0 := by
  let f := fun k : Fin d ↦ F.normalizedCoefficient (planeMaps U 0 (Pi.single k 1))
  let a := fun k : Fin d ↦ (Λ (γ.coordinate.equiv (f k) * f k)).re
  refine ⟨∑ k, a k,area_norm_positive γ Λ hpos e F U hu 0,?_⟩
  have he' (k : R.K) (v : Fin d → ℂ) : C.exteriorDirection hd ε (e (τ k v)) =
      G.character k • R.pair.adjoint k (C.exteriorDirection hd ε (e v)) := by rw [hχ,he]
  intro i j
  have h (k : Fin d) : (B.form (planeMaps V i (Pi.single k 1))
      (planeMaps U j (Pi.single k 1))).re = if i = j then a k else 0 := by
    let v : Fin d → ℂ := Pi.single k 1
    have h₀ := C.axisIntegral_diagonal hd γ hr Λ hl (C.exteriorDirection hd ε (e v)) 0 i j
    dsimp only at h₀
    rw [hB,C.normalized_plane_coefficient hd ε hs e G he' V hv,
      C.normalized_plane_coefficient hd ε hs e F he U hu]
    unfold a f
    rw [C.normalized_plane_coefficient hd ε hs e F he U hu]
    simpa only [apply_ite Complex.re,Complex.zero_re] using congrArg Complex.re h₀
  simp_rw [h]
  by_cases hij : i = j <;> simp [hij]

end ClassicalFPP.SectionEight.StarCoordinates
