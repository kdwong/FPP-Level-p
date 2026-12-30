import ClassicalFPP.ParabolicPolynomialInducedPBW
import ClassicalFPP.ParabolicPolynomialGram
import ClassicalFPP.OppositeRhoHermitianNondegenerate

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups Polynomial Matrix
open TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe a g v

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  {V : Type v} [AddCommGroup V] [Module ℂ V]

variable {I : Type g} [LinearOrder I] (b : Module.Basis I ℂ Q.u)
  (σ : Q.l →ₗ⁅ℂ⁆ Module.End ℂ V) (χ : Q.l →ₗ⁅ℂ⁆ ℂ)
  (E : ∀ t : ℝ,
    compactLieInducedModule Q.oppositeParabolic
      ((characterTwistAt V σ χ (t : ℂ)).comp Q.oppositeLeviProjection) ≃ₗ[ℂ]
        ((I →₀ ℕ) →₀ V))
  (hE : ∀ (t : ℝ) (α : I →₀ ℕ) (v : V),
    E t (complementPBWMonomial b α • compactLieInducedGenerator Q.oppositeParabolic
      ((characterTwistAt V σ χ (t : ℂ)).comp Q.oppositeLeviProjection) v) =
        Finsupp.single α v)
  (H : ∀ t : ℝ,
    compactLieInducedModule Q.oppositeParabolic
      ((characterTwistAt V σ χ (t : ℂ)).comp Q.oppositeLeviProjection) →ₗ⋆[ℂ]
    compactLieInducedModule Q.oppositeParabolic
      ((characterTwistAt V σ χ (t : ℂ)).comp Q.oppositeLeviProjection) →ₗ[ℂ] ℂ)
  (hpoly : ∀ (u₁ u₂ : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] g₀)) (v w : V),
    ∃ p : ℝ[X], ∀ t : ℝ,
      p.eval t = (H t
        (u₁ • compactLieInducedGenerator Q.oppositeParabolic
          ((characterTwistAt V σ χ (t : ℂ)).comp Q.oppositeLeviProjection) v)
        (u₂ • compactLieInducedGenerator Q.oppositeParabolic
          ((characterTwistAt V σ χ (t : ℂ)).comp Q.oppositeLeviProjection) w)).re)

include hE hpoly in
/-- The restriction of the deformed Hermitian form to any finite family of
fixed PBW coordinates has one real polynomial Gram matrix. -/
theorem exists_polynomialOppositePBWGram
    {J : Type v} [Fintype J] (α : J → I →₀ ℕ) (v : J → V) :
    ∃ A : Matrix J J ℝ[X], ∀ (t : ℝ) (x y : J → ℝ),
      (H t ((E t).symm (∑ i, (x i : ℂ) • Finsupp.single (α i) (v i)))
        ((E t).symm (∑ j, (y j : ℂ) • Finsupp.single (α j) (v j)))).re =
          x ⬝ᵥ (A.map (eval t) *ᵥ y) := by
  classical
  let w (t : ℝ) (i : J) := (E t).symm (Finsupp.single (α i) (v i))
  have hw (t : ℝ) (i : J) : w t i =
      complementPBWMonomial b (α i) • compactLieInducedGenerator Q.oppositeParabolic
        ((characterTwistAt V σ χ (t : ℂ)).comp Q.oppositeLeviProjection) (v i) := by
    apply (E t).injective
    simpa only [w, LinearEquiv.apply_symm_apply] using (hE t (α i) (v i)).symm
  have hp (i j : J) : ∃ p : ℝ[X], ∀ t : ℝ,
      p.eval t = (H t (w t i) (w t j)).re := by
    obtain ⟨p, hp⟩ := hpoly (complementPBWMonomial b (α i))
      (complementPBWMonomial b (α j)) (v i) (v j)
    exact ⟨p, fun t ↦ by simpa only [hw] using hp t⟩
  obtain ⟨A, hA⟩ := exists_polynomial_gram H w hp
  refine ⟨A, fun t x y ↦ ?_⟩
  simpa only [map_sum, map_smul] using hA t x y

set_option maxHeartbeats 1050000 in
/-- For a weakly good inducing module, the nondegenerate opposite Hermitian
family has polynomial Gram matrices on every fixed finite PBW subspace. -/
theorem exists_weaklyGood_nondegeneratePolynomialPBWGram
    (Z : Representations.{v} Q.leviPair)
    (lam : Module.Dual ℂ Q.C.h)
    (hgood : InWeaklyGoodRange (Q.shiftedPairing lam))
    (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    (h : Z.V →ₗ⋆[ℂ] Z.V →ₗ[ℂ] ℂ)
    (hs : h.IsSymm) (hnd : h.Nondegenerate)
    (hadj : ∀ (x : Q.l) v w,
      h (Z.action x v) w = h v (-Z.action (Q.leviConjugation x) w)) :
    ∃ (I : Type g) (o : LinearOrder I)
      (E : ∀ t : ℝ,
        compactLieInducedModule Q.oppositeParabolic
          ((characterTwistAt Z.V (Q.leviDeterminantTwist Z.action)
            Q.leviRhoUCharacter (t : ℂ)).comp Q.oppositeLeviProjection) ≃ₗ[ℂ]
              ((I →₀ ℕ) →₀ Z.V))
      (H : ∀ t : ℝ,
        compactLieInducedModule Q.oppositeParabolic
          ((characterTwistAt Z.V (Q.leviDeterminantTwist Z.action)
            Q.leviRhoUCharacter (t : ℂ)).comp Q.oppositeLeviProjection) →ₗ⋆[ℂ]
        compactLieInducedModule Q.oppositeParabolic
          ((characterTwistAt Z.V (Q.leviDeterminantTwist Z.action)
            Q.leviRhoUCharacter (t : ℂ)).comp Q.oppositeLeviProjection) →ₗ[ℂ] ℂ),
      letI : LinearOrder I := o
      (∀ t : ℝ, (H t).IsSymm) ∧
      (∀ (t : ℝ) (v w : Z.V),
        H t
          (compactLieInducedGenerator Q.oppositeParabolic
            ((characterTwistAt Z.V (Q.leviDeterminantTwist Z.action)
              Q.leviRhoUCharacter (t : ℂ)).comp Q.oppositeLeviProjection) v)
          (compactLieInducedGenerator Q.oppositeParabolic
            ((characterTwistAt Z.V (Q.leviDeterminantTwist Z.action)
              Q.leviRhoUCharacter (t : ℂ)).comp Q.oppositeLeviProjection) w) = h v w) ∧
      (∀ t : ℝ, 0 ≤ t → (H t).Nondegenerate) ∧
      (∀ (t : ℝ) (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] g₀)) x y,
        H t (u • x) y = H t x (complexEnvelopingAdjoint g₀ u • y)) ∧
      ∀ {J : Type v} [Fintype J] (α : J → I →₀ ℕ) (w : J → Z.V),
        ∃ A : Matrix J J ℝ[X], ∀ (t : ℝ) (x y : J → ℝ),
          (H t ((E t).symm (∑ i, (x i : ℂ) • Finsupp.single (α i) (w i)))
            ((E t).symm (∑ j, (y j : ℂ) • Finsupp.single (α j) (w j)))).re =
              x ⬝ᵥ (A.map (eval t) *ᵥ y) := by
  classical
  obtain ⟨I, o, b, E, hE, _, _, _⟩ :=
    Q.exists_polynomialOppositePBWCoordinates
      (Q.leviDeterminantTwist Z.action) Q.leviRhoUCharacter
  letI : LinearOrder I := o
  obtain ⟨H, hsym, hbase, hnondeg, hinv, hpoly⟩ :=
    Q.exists_nondegeneratePolynomialOppositeHermitianFamily Z lam hgood hχ
      h hs hnd hadj
  refine ⟨I, o, E, H, hsym, hbase, hnondeg, hinv, ?_⟩
  intro J _ α w
  exact Q.exists_polynomialOppositePBWGram b
    (Q.leviDeterminantTwist Z.action) Q.leviRhoUCharacter
    E hE H hpoly α w

end ClassicalFPP.ProperThetaStableParabolic
