import SharedGK.Modules.Basic
import AlgebraicFPP.SignatureDefiningAction
import AlgebraicFPP.OrientedColumnSupport
import AlgebraicFPP.NormalizedPlaneFactor

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open CompactFactor
attribute [local instance 100] LieRing.ofAssociativeRing

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]

open IsotropicRescaling SectionFour Matrix

local notation "Idx" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "opp" => orthogonalCompactOpposite (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "φ" => signaturePairedComplexificationEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "𝔤" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "c₀" => orthogonalRowColor (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "w₀" => signatureLength (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "𝔩" => AlgebraicGroupLieAlgebra ℂ B

include hθ in
/-- The restriction to a definite component of an eigenspace admits a
rational action of any connected compact group preserving the grading. -/
theorem definite_rational_columns [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
    (hp : HasSignatureAction P) (hB : AlgebraicPointsSeparate B)
    (hc : ∀ x : B, x*x = x → x = 0 ∨ x = 1)
    (r : (ℂ ⊗[ℝ] A₀) →ₐc[ℂ] B)
    (X : 𝔩 → 𝔤) (hi : ∀ t, X t = P.inclusion (coordinateTangentMap r t))
    {m n : ℕ} {S : Set (Idx)} {D : (Idx) → ℂ} {j : Fin m → (Idx)}
    (E : PairedLevel (opp) S D (1 : ℂ) j)
    (hD : ∀ t, ⁅((φ) (X t)).val,diagonal D⁆ = 0)
    (u : Fin n → Fin m) (hu : Function.Injective u)
    (b' : Bool) (hb : ∀ i, i ∈ Set.range u ↔ ((c₀) ∘ j) i = b') :
    RationalMatrixDifferential (B := B)
      (fun t ↦ rescale ((w₀) ∘ j ∘ u) (((φ) (X t)).val.submatrix (j ∘ u) (j ∘ u))) := by
  obtain ⟨V,aV,mV,d,e,hd⟩ := hp
  refine RationalMatrixDifferential.rescaling
    (rational_basis_columns hB hc r d e (j ∘ u) (E.injective.comp hu)
      (fun t ↦ ((φ) (X t)).val) ?_ ?_) _
  · intro t
    exact (hd _).trans (congrArg (fun x ↦ ((φ) x).val) (hi t).symm)
  intro t i k hne
  have ht : X t ∈ P.k := by
    rw [hi, ← (show P.inclusion.range = P.k from P.range_eq_fixed)]
    exact ⟨_,rfl⟩
  have hh := congrArg (fun w ↦ ((φ) w).val)
    ((cartan_compact_iff_complexTheta_fixed P _).mp ht)
  rw [hθ,signaturePairedComplexificationEquiv_theta] at hh
  exact E.definite_part u (c₀) b' hb _ (hD t) hh i k hne

end ClassicalFPP.SectionSix
