import SharedGK.Modules.Basic
import AlgebraicFPP.TypeACartan
import ClassicalFPP.SectionNineRealMatrices
import ClassicalFPP.RetainedAdjointHarishChandraTransport
import AlgebraicFPP.CartanLieIsomorphism

noncomputable section
open scoped Classical TensorProduct ComplexConjugate
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open Langlands.LinearAlgebraicGroups TauCeti.Comodule Module WithConv
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 470000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV.InvariantDifferentials
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

open LieAlgebra ClassicalLinearRealGroup SectionNine
variable {G A g : Type} [CommRing G] [HopfAlgebra ℝ G]
  [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ G)] {H : ClassicalLinearRealGroup G}
  [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
local notation "𝔤₀" => AlgebraicGroupLieAlgebra ℝ G

open Matrix SectionSix SectionNine.TypeBD
variable {m : ℕ} {odd : Bool}
local notation "J₁" => Fin odd.toNat ⊕ Fin (m+1) ⊕ Fin (m+1)
local notation "s" => TypeBD.opposite (n := m+1) (odd := odd)

/-- Isotropic matrix coordinates of the split real form transported to
the Cartan involution of the original group. -/
theorem real_linear_coordinates
    (e : 𝔤₀ ≃ₗ⁅ℝ⁆ g)
    (θ : g ≃ₗ⁅ℝ⁆ g) (hθ : IsCartanInvolution θ)
    (M : MatrixRealization (ℂ ⊗[ℝ] g) (Fin odd.toNat ⊕ Fin (m+1) ⊕ Fin (m+1)))
    (ht : ∀ X i j, M.φ (complexificationLieEquiv θ X) i j = -M.φ X (s j) (s i))
    (hr : ∀ X, complexificationLieEquiv θ X = X →
      M.φ (complexificationConjugation g X) = -(M.φ X)ᴴ) :
    letI := H.simple
    ∀ (P : CartanPair A 𝔤₀),
    ∃ S : MatrixRealization (ℂ ⊗[ℝ] 𝔤₀) (Fin odd.toNat ⊕ Fin (m+1) ⊕ Fin (m+1)),
    (∀ X i j, S.φ (complexificationLieEquiv P.theta X) i j = -S.φ X (s j) (s i)) ∧
    ∀ X : P.k, S.φ (complexificationConjugation 𝔤₀ X.val) = -(S.φ X.val)ᴴ := by
  letI := H.simple
  intro P
  obtain ⟨f,hf⟩ := CartanPair.exists_intertwining_equiv e P.theta θ P.isCartan hθ
  let E := complexificationLieEquiv f
  have hu (x : ℂ ⊗[ℝ] 𝔤₀) : E (complexificationLieEquiv P.theta x) =
      complexificationLieEquiv θ (E x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul c y => simp only [E,complexificationLieEquiv_tmul,hf]
    | add _ _ hi hj => simp only [map_add,hi,hj]
  refine ⟨⟨M.φ.comp E.toLieHom, M.injective.comp E.injective, ?_⟩, ?_, ?_⟩
  · intro i j h
    obtain ⟨Y,hY⟩ := M.units i j h
    obtain ⟨X,rfl⟩ := E.surjective Y
    exact ⟨X,hY⟩
  · intro X i j
    change M.φ (E (complexificationLieEquiv P.theta X)) i j = -M.φ (E X) (s j) (s i)
    rw [hu,ht]
  · intro X
    have hc : E (complexificationConjugation 𝔤₀ X.val) = complexificationConjugation g (E X.val) :=
      (complexificationConjugation_complexificationLieHom f.toLieHom X.val).symm
    change M.φ (E (complexificationConjugation 𝔤₀ X.val)) = -(M.φ (E X.val))ᴴ
    rw [hc]
    apply hr
    rw [← hu,(cartan_compact_iff_complexTheta_fixed P _).mp X.property]

end ClassicalFPP.ABPTV.InvariantDifferentials
