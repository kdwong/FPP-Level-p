import AlgebraicFPP.CharacterLinearCorrection
import AlgebraicFPP.CharacterBlockFunctional
import AlgebraicFPP.SphericalParabolicCorrection

/-! Polar integration for an induction with a possibly genuine
compact character. -/
noncomputable section
open scoped Classical TensorProduct
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
open RationalComodule WithConv TauCeti.Comodule Langlands.LinearAlgebraicGroups
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} {R : P.Presentation} {X : HC.{0} R.pair}

namespace CharacterCoefficient
variable (F : CharacterCoefficient R X)
open RationalComodule
variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (hB : AlgebraicPointsSeparate B) (u : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B)
  (κ : (B →ₐ[ℂ] ℂ) → R.K) (hκ : ∀ (p : B →ₐ[ℂ] ℂ) f, p (u f) = R.point (κ p) f)

open CompactHecke SphericalMoments SectionNine.CompactInduction

variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T] {ι : Type} [Fintype ι]
local notation "Mat" => Matrix T T ℂ
local notation "Big" => Matrix (T ⊕ T) (T ⊕ T) ℂ


include hB hκ in
/-- The compact character contributes its differential in each
rotation direction. An invariant linear summand with these derivatives
is carried unchanged from the source to the target exponent. -/
theorem polar_integral [Nonempty ι] {M : Subgroup R.K}
    (hm : ∀ m ∈ M, ∀ v, F.value (X.obj.compactAction m v) = F.character m * F.value v)
    (W : g →ₗ[ℂ] Big) (H : g) (E G : ι → Mat)
    (D : ι → AlgebraicGroupLieAlgebra ℂ B)
    (hd : ∀ j Y, W ⁅P.inclusion (coordinateTangentMap u (D j)), Y⁆ =
      generator (E j) (G j) * W Y - W Y * generator (E j) (G j))
    (hinv : ∀ j, E j*G j=1) (hinv' : ∀ j, G j*E j=1)
    (hb : ∀ p, let Z := W (R.pair.adjoint (κ p) H)
      ∑ j, transverse (E j) Z • E j = Z.toBlocks₁₂)
    (htg : ∀ p j, let Z := W (R.pair.adjoint (κ p) H)
      Matrix.trace (Z.toBlocks₁₂ * G j) = Matrix.trace (E j * Z.toBlocks₂₁))
    (hu : ∀ p, let Z := W (R.pair.adjoint (κ p) H)
      Z.toBlocks₁₁ = height Z • (1 : Mat))
    (hl : ∀ p, let Z := W (R.pair.adjoint (κ p) H)
      Z.toBlocks₂₂ = -height Z • (1 : Mat))
    (hx : ∀ p, let Z := W (R.pair.adjoint (κ p) H)
      Z * Z = 1)
    (Λ : Module.Dual ℂ B) (h1 : Λ 1 = 1) (hΛ : IsLeftIntegral (toConv Λ))
    (hR : ∀ t : WithConv (B →ₐ[ℂ] ℂ), ∀ b,
      Λ (atPoint t.ofConv (inferInstance : TauCeti.Comodule ℂ B B) b) = Λ b)
    (hM : ∀ m ∈ M, ∃ t : WithConv (B →ₐ[ℂ] ℂ),
      (∀ p : WithConv (B →ₐ[ℂ] ℂ), (p*t).ofConv (polarFunction u P W H) =
        p.ofConv (polarFunction u P W H)) ∧
      ∀ p : WithConv (B →ₐ[ℂ] ℂ), ∃ r ∈ M, κ p.ofConv * m = r * κ (p*t).ofConv)
    (q : LieSubalgebra ℂ g) (src dst : q → ℂ)
    (ψ : Module.Dual ℂ g)
    (hi : ∀ (p : B →ₐ[ℂ] ℂ) (Z : q), ψ (R.pair.adjoint (κ p) Z.val) = ψ Z.val)
    (hw : ∀ j, F.weight (coordinateTangentMap u (D j)) =
      ψ (P.inclusion (coordinateTangentMap u (D j))))
    (he : ∀ (U : q) v, F.value (X.obj.lieAction U.val v) = (src U + ψ U.val) * F.value v)
    {x : ℝ} (hreg : 0 < x + Fintype.card ι)
    (hcorr : (∀ j, compactLeftDifferential (D j) (polarFunction u P W H) =
        -transverseFunction u P W H (E j)) →
      ∀ Z : q, ∃ β : ι → B, ∃ t : B,
        (∑ j, β j * compactLeftDifferential (D j) (polarFunction u P W H) =
          polarFunction u P W H * t) ∧
        ∀ p : B →ₐ[ℂ] ℂ, ∃ U : q, R.pair.adjoint (κ p) Z.val =
          U.val + ∑ j, p (β j) • P.inclusion (coordinateTangentMap u (D j)) ∧
          src U = p (dst Z • (1 : B) + (∑ j, compactLeftDifferential (D j) (β j)) +
            (x:ℂ) • t)) :
    F.HasBlockFunctional M q (fun Z ↦ dst Z + ψ Z.val) κ := by
  have ht' (p : B →ₐ[ℂ] ℂ) :
      Matrix.trace (W (R.pair.adjoint (κ p) H)).toBlocks₂₂ =
        -Matrix.trace (W (R.pair.adjoint (κ p) H)).toBlocks₁₁ := by
    rw [hl p,hu p,Matrix.trace_smul,Matrix.trace_smul,neg_smul]
  have hD (j : ι) := polarFunction_rotation hB u κ hκ W H (E j) (G j) (D j)
    (hd j) (fun p ↦ htg p j)
  have hc (j : ι) := transverseFunction_rotation hB u κ hκ W H (E j) (G j) (D j)
    (hd j) (hinv j) (hinv' j) ht'
  refine F.block_functional hB u κ hκ hm q (fun Z ↦ src Z + ψ Z.val) _
    he Λ h1 hΛ (polarFunction u P W H) D (fun j ↦ transverseFunction u P W H (E j))
    hD (transverseFunction_squares hB u κ hκ W H E hb hu hx) hc hR hM hreg D ?_
  intro Z
  obtain ⟨β,t,ht,hp⟩ := hcorr hD Z
  refine ⟨β,t,ht,fun p ↦ ?_⟩
  obtain ⟨U,hU,h⟩ := hp p
  exact ⟨U,hU,F.linear_correction u κ q D ψ hi hw p Z U β hU _ _ _ _ h⟩

end CharacterCoefficient
end ClassicalFPP.ABPTV
