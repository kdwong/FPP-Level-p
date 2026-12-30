import SharedGK.Modules.Basic
import ClassicalFPP.SectionEightDefiningProjection
import AlgebraicFPP.CompactCartanRoots

noncomputable section
open CategoryTheory TauCeti.Comodule
open Langlands.RealCoveringGroups LieAlgebra
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 410000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionEight.StarCoordinates
open RationalComodule Representations SectionSix CompactWeightData Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} [P.pairCoordinates.Presentation] {D : CompactWeightData P} {n : ℕ} (C : StarCoordinates D n)
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
local notation "B" => ℂ ⊗[ℝ] A
local notation "K₀" => P.compactLiePair hA
local notation "𝔫" => positiveRootSubalgebra D.h D.positiveElement
local notation "Λ" => Module.Dual ℂ D.h

local notation "V₀" => Fin n → ℂ
local notation "e₀" => Pi.basisFun ℂ (Fin n)
local notation "opp" => opposite (n := n)

/-- The first diagonal block of the compact Borel nilradical is
strictly upper triangular in the order of the chosen axes. -/
theorem compact_strict_upper (hD : D.HasKillingNorm) (X : 𝔫)
    (i j : Fin n) (hij : j ≤ i) :
    (C.compact X.val).val (.inl i) (.inl j) = 0 := by
  let f : P.k →ₗ[ℂ] ℂ :=
    { toFun := fun Y ↦ (C.compact Y).val (.inl i) (.inl j)
      map_add' := fun x y ↦ by rw [map_add]; rfl
      map_smul' := fun r x ↦ by rw [map_smul]; rfl }
  have hle : (𝔫).toSubmodule ≤ LinearMap.ker f := by
    simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun μ ↦ iSup_le fun hμ ↦ ?_
    intro Y hY
    change (C.compact Y).val (.inl i) (.inl j) = 0
    have he := pairedCartan_bracket_entry D.h (opp) C.compact C.weights
      C.compact_diagonal D.positiveElement Y (.inl i) (.inl j)
    rw [D.compact_root_action hD μ hY, map_smul] at he
    change μ D.positiveElement * (C.compact Y).val (.inl i) (.inl j) =
      (C.basis i D.positiveElement - C.basis j D.positiveElement) * _ at he
    by_contra hn
    rw [mul_right_cancel₀ hn he,Complex.sub_re,C.basis_apply,C.basis_apply] at hμ
    exact (C.order.antitone hij).not_gt (sub_pos.mp hμ)
  exact hle X.property

/-- The upper left block recovers the compact differential. -/
def upperBlock (X : P.k) : Matrix (Fin n) (Fin n) ℂ :=
  (C.compact X).val.submatrix Sum.inl Sum.inl

theorem upperBlock_action (c : TauCeti.Comodule ℂ (B) (V₀))
    (hc : letI := c
      ∀ (t : AlgebraicGroupLieAlgebra ℂ (B)) (i j : Fin n),
        lieAction (V₀) t ((e₀) j) i = (C.phi (P.inclusion t)).val (.inl i) (.inl j))
    (X : P.k) : P.compactRationalAction c X = (C.upperBlock X).toLin' := by
  letI := c
  apply (e₀).ext
  intro j
  funext i
  change lieAction (V₀) (P.compactTangentEquiv X) ((e₀) j) i = _
  rw [hc,P.compactTangentEquiv_inclusion,Pi.basisFun_apply,Matrix.toLin'_apply,
    Matrix.mulVec_single_one]
  rfl

end ClassicalFPP.SectionEight.StarCoordinates
