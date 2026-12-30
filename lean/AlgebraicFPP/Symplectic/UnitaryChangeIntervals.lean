import AlgebraicFPP.Symplectic.UnitaryChangedContext
import AlgebraicFPP.Symplectic.IntervalInduction

/-! The two bottom-layer maps of an interval have unchanged Hermitian
forms and unchanged isotypic subspaces in unitary coordinates. -/

noncomputable section
open WithConv LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open ClassicalFPP.RationalComodule
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 860000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g h : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [RP : P.Presentation]
    {Q : GKCoordinates (ℂ ⊗[ℝ] B) h} [RQ : Q.Presentation]
    {p q : ℕ} {F : UnitarySignatureContext P p q} {G : UnitarySignatureContext Q p q}
    (C : UnitaryMatrixCoordinates F) (D : UnitaryMatrixCoordinates G)

local notation "A₀" => ℂ ⊗[ℝ] A
local notation "B₀" => ℂ ⊗[ℝ] B
local notation "φ" => C.compact.coordinateChange D.compact
local notation "j₀" => D.lie.trans C.lie.symm

open SectionFour

local notation "L₀" => C.matrixCover D
local notation "χ₀" => PairCharacter.trivialOn Q
local notation "T₀" => F.onCover (L₀) (χ₀)
local notation "M₀" => D.matrixCover C
open CategoryTheory

theorem change_form (X : Representations.{0} P)
    (H : ((L₀).pull X).InvariantHermitianForm G.conjugation) :
    ∃ b : X.InvariantHermitianForm F.conjugation, b.toForm = H.toForm := by
  refine ⟨{ toForm := H.toForm
            hermitian := H.hermitian
            lieInvariant := ?_
            compactInvariant := ?_ },rfl⟩
  · intro z v w
    obtain ⟨y,hy⟩ := (L₀).lie.surjective z
    change (L₀).lie y = z at hy
    subst z
    have hx := H.lieInvariant y v w
    change H.toForm (X.action ((L₀).lie y) v) w =
      H.toForm v (-X.action ((L₀).lie (G.conjugation.lie y)) w) at hx
    rw [(L₀).lie_conjugation] at hx
    exact hx
  · have hs : Function.Surjective (fun k : WithConv ((B₀) →ₐ[ℂ] ℂ) ↦
        toConv (k.ofConv.comp (φ).toBialgHom.toAlgHom)) := by
      intro z
      refine ⟨toConv (z.ofConv.comp (φ).symm.toBialgHom.toAlgHom),?_⟩
      exact congrArg toConv (show (z.ofConv.comp (φ).symm.toBialgHom.toAlgHom).comp
        (φ).toBialgHom.toAlgHom = z.ofConv from AlgHom.ext fun x ↦
          congrArg z.ofConv ((φ).symm_apply_apply x))
    intro z v w
    obtain ⟨k,rfl⟩ := hs z
    rw [C.change_point_real D]
    have hx := H.compactInvariant k v w
    rw [(L₀).pull_coaction X,pairCoordinate_corestrict_atPoint,
      pairCoordinate_corestrict_atPoint] at hx
    exact hx

theorem changed_intervals (h : F.IntervalInduction) : (T₀).IntervalInduction := by
  intro d hd a b r hab hf hs
  obtain ⟨L,hL,hB⟩ := h d hd a b r hab hf hs
  refine ⟨L,hL,?_⟩
  intro H hH i k hc hw hτ
  obtain ⟨K,he⟩ := C.change_form D (F.representation d)
    (pairCharacterUntwistForm (χ₀) G.conjugation (PairCharacter.trivialOn_unitary _)
      ((L₀).pull (F.representation d)) H)
  change K.toForm = H.toForm at he
  have hn : K.toForm.Nondegenerate := by rw [he]; exact hH
  rw [F.cover_weightSpace,F.cover_weightSpace,← he]
  exact hB K hn i k hc hw hτ

end ClassicalFPP.UnitaryMatrixCoordinates
