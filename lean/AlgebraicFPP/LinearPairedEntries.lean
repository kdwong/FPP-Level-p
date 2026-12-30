import SharedGK.Modules.Basic
import AlgebraicFPP.LinearCompactCartan
import ClassicalFPP.CartanEigenspaces
import AlgebraicFPP.LinearTracelessDiagonal

noncomputable section
open LieAlgebra LieModule Matrix Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionNine
attribute [local instance 100] LieRing.ofAssociativeRing

variable {g I A : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [Fintype I] [DecidableEq I]
  (P : CartanPair A g)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "σ" => complexificationConjugation g

namespace MatrixRealization
variable (M : MatrixRealization (ℂ ⊗[ℝ] g) I)

variable {n : ℕ} (s : I → I) (hs : Function.Involutive s)
  (d : I → I → ℂ)
  (hd : ∀ i, d i i = 1)
  (hθ : ∀ X i j, M.φ (complexificationLieEquiv P.theta X) i j =
    -(d i j * M.φ X (s j) (s i)))

include hs hd hθ in
theorem paired_compact (X : 𝔤) (v : I → ℂ) (hv : ∀ i, v (s i) = -v i)
    (hX : M.φ X = Matrix.diagonal v) : X ∈ P.k := by
  apply (SectionSix.cartan_compact_iff_complexTheta_fixed P _).mpr
  apply M.injective
  ext i j
  rw [hθ,hX]
  by_cases hij : i = j
  · subst j
    rw [hd,one_mul,Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq,hv,neg_neg]
  · rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (hs.injective.ne (Ne.symm hij)),
      mul_zero,neg_zero]

include hd hθ in
theorem paired_relation (Y : P.k) (i : I) : M.φ Y.val (s i) (s i) = -M.φ Y.val i i := by
  have he := hθ Y.val i i
  rw [(SectionSix.cartan_compact_iff_complexTheta_fixed P _).mp Y.property,hd,one_mul] at he
  rw [he,neg_neg]

variable (e : Fin n → I) (v : (Fin n → ℂ) → I → ℂ)
  (hv : ∀ u i, v u (s i) = -v u i)
  (hf : ∀ u i, v u (e i) = u i)
  (hsur : ∀ u : I → ℂ, (∀ i, u (s i) = -u i) → ∀ i, v (u ∘ e) i = u i)

include hs hd hθ hv hf hsur in
theorem paired_coordinates :
    ∃ q : M.compactDiagonal P ≃ₗ[ℂ] (Fin n → ℂ),
      ∀ X : M.compactDiagonal P, M.φ X.val.val = Matrix.diagonal (v (q X)) := by
  let f : M.compactDiagonal P →ₗ[ℂ] (Fin n → ℂ) :=
    LinearMap.pi (fun i ↦ M.compactEntry P (e i))
  have hdiag (X : M.compactDiagonal P) : M.φ X.val.val = Matrix.diagonal (v (f X)) := by
    refine (M.diagonal_eq X.property).trans (congrArg Matrix.diagonal (funext ?_))
    intro j
    exact (hsur (fun i ↦ M.φ X.val.val i i) (M.paired_relation P s d hd hθ X.val) j).symm
  have h₁ : Function.Injective f := by
    intro X Y he
    apply Subtype.ext
    apply Subtype.ext
    apply M.injective
    rw [hdiag,hdiag,he]
  have h₂ : Function.Surjective f := by
    intro x
    obtain ⟨X,hX⟩ := M.paired_diagonal s hs (v x) (hv x)
    have hk := M.paired_compact P s hs d hd hθ X (v x) (hv x) hX
    refine ⟨⟨⟨X,hk⟩,M.contains hX⟩,?_⟩
    funext i
    change M.φ X (e i) (e i) = x i
    rw [hX, Matrix.diagonal_apply_eq,hf]
  exact ⟨LinearEquiv.ofBijective f ⟨h₁,h₂⟩,hdiag⟩

end MatrixRealization
end ClassicalFPP.SectionNine
