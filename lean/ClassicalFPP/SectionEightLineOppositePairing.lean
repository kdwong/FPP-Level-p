import ClassicalFPP.SectionEightOppositePairing
import AlgebraicFPP.MixedLieInvariant
import AlgebraicFPP.MixedCompactInvariant
import AlgebraicFPP.CharacterMixed

/-! The opposite pairing on submodules of two series induced from a line. -/
noncomputable section
open scoped Classical TensorProduct ComplexConjugate
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
namespace ClassicalFPP.SectionEight.OppositePairing
open ABPTV RationalComodule Signed PlaneOperators SectionNine
set_option autoImplicit false
set_option maxHeartbeats 1080000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation]
  {M N J : HC.{0} R.pair} {γ : PairConjugation P}
  (B : OppositePairing R γ N M)
variable [FiniteDimensional ℂ g] (F : CharacterCoefficient R M) (G : CharacterCoefficient R N)
  (Λ : Module.Dual ℂ (ℂ ⊗[ℝ] A))
local notation "L₀" => ℂ ⊗[ℝ] A
local notation "Y" => inCoordinates R N
local notation "X" => inCoordinates R M
local notation "b₀" => SectionNine.SphericalInduction.CompactPicture.lineForm

/-- The trace condition for the two line characters is sufficient for
the integral pairing to be invariant under the Harish-Chandra pair. -/
theorem of_line_exponents
    {K : Type} (p : K → WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
    (hsep : SeparatingPointFamily fun k ↦ (p k).ofConv)
    (hp : ∀ k, γ.coordinate.point (p k) = p k)
    (hl : CompactHecke.IsLeftIntegral (toConv Λ))
    (hr : ∀ k : WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ), ∀ a,
      Λ (atPoint k.ofConv (inferInstance : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) (ℂ ⊗[ℝ] A)) a) = Λ a)
    (q : LieSubalgebra ℂ g) (t : CompactMultiplicity.TraceCoordinates P q)
    (α β : q → ℂ)
    (hF : ∀ (U : q) w, F.value (M.obj.lieAction U.val w) = α U * F.value w)
    (hG : ∀ (U : q) v, G.value (N.obj.lieAction (γ.lie U.val) v) = β U * G.value v)
    (htr : ∀ U, conj (β U) + α U = LinearMap.trace ℂ q (LieAlgebra.ad ℂ q U)) :
    ∃ D : OppositePairing R γ N M, ∀ v w,
      D.form v w = GKCoordinates.algebraicMixedEvaluationForm (Y) (X) γ.coordinate
        R.separates G.value F.value (b₀) Λ v w := by
  let H := GKCoordinates.algebraicMixedEvaluationForm (Y) (X) γ.coordinate R.separates
    G.value F.value (b₀) Λ
  have he (U : q) (v : N.obj.V) (w : M.obj.V) :
      (b₀) (G.value (N.obj.lieAction (γ.lie U.val) v)) (F.value w) +
        (b₀) (G.value v) (F.value (M.obj.lieAction U.val w)) =
        LinearMap.trace ℂ q (LieAlgebra.ad ℂ q U) * (b₀) (G.value v) (F.value w) := by
    rw [hG,hF,← htr]
    change conj (β U * G.value v) * F.value w + conj (G.value v) * (α U * F.value w) =
      (conj (β U) + α U) * (conj (G.value v) * F.value w)
    rw [map_mul]
    ring
  exact ⟨⟨H,mixed_lie_invariant (Y) (X) γ G.value F.value (b₀) Λ p hsep hp hl q t he,
    mixed_compact_invariant (Y) (X) γ G.value F.value (b₀) Λ hr⟩,fun _ _ ↦ rfl⟩

/-- Removing the common compact character leaves the ordinary
integral of the normalized functions. -/
theorem normalized_integral
    {K : Type} (p : K → WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
    (hsep : SeparatingPointFamily fun k ↦ (p k).ofConv)
    (hp : ∀ k, γ.coordinate.point (p k) = p k)
    (hl : CompactHecke.IsLeftIntegral (toConv Λ))
    (hr : ∀ k : WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ), ∀ a,
      Λ (atPoint k.ofConv (inferInstance : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) (ℂ ⊗[ℝ] A)) a) = Λ a)
    (q : LieSubalgebra ℂ g) (t : CompactMultiplicity.TraceCoordinates P q)
    (α β : q → ℂ)
    (hF : ∀ (U : q) w, F.value (M.obj.lieAction U.val w) = α U * F.value w)
    (hG : ∀ (U : q) v, G.value (N.obj.lieAction (γ.lie U.val) v) = β U * G.value v)
    (htr : ∀ U, conj (β U) + α U = LinearMap.trace ℂ q (LieAlgebra.ad ℂ q U))
    (hχ : G.character = F.character)
    (hpos : ∀ a, a ≠ 0 → 0 < (Λ (γ.coordinate.equiv a * a)).re) :
    ∃ D : OppositePairing R γ N M, ∀ v w,
      D.form v w = Λ (γ.coordinate.equiv (G.normalizedCoefficient v) * F.normalizedCoefficient w) := by
  obtain ⟨D,hD⟩ := of_line_exponents F G Λ p hsep hp hl hr q t α β hF hG htr
  exact ⟨D,fun v w ↦ (hD v w).trans (F.normalized_pairing γ.coordinate Λ hr hpos G hχ v w)⟩

end ClassicalFPP.SectionEight.OppositePairing
