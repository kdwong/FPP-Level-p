import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalSpectrum
import AlgebraicFPP.PrincipalCartanNormal
import AlgebraicFPP.PrincipalSplitPairs
import AlgebraicFPP.PrincipalRealWeight

/-! The parameter on the split Cartan in the correct special orthogonal orbit. -/
set_option Elab.async false
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 4100
set_option maxHeartbeats 630000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven
open CategoryTheory
attribute [local instance 100] LieRing.ofAssociativeRing
section

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)


variable [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  {V : Type} [AddCommGroup V] [Module ℂ V] {c : ℕ}
local notation "𝔤" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)


open Axes SectionSix.AxisOrder
local notation "Φ" => signatureComplexificationEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "J" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "p₀" => SectionSix.AxisOrder.pairs (Fin ε) (Fin a) (Fin δ) (Fin b)
variable {d : ℕ}
    (f : RealFrame (CompactRowIndex (Fin ε) (Fin a)) (CompactRowIndex (Fin δ) (Fin b)) (c+d) c)

/-- In coordinates in which the defining form is the identity, the
change of basis from the given Cartan to these split axes has determinant one. -/
def OrientedSpectrum (π : (𝔤) →ₗ⁅ℂ⁆ Module.End ℂ V) (x : Fin c → ℝ) : Prop :=
  ∃ (T : PositiveCartan (𝔤)) (ξ : Module.Dual ℂ T.h) (p : Equiv.Perm (J)),
    ξ ∈ T.rootSystem.rootSpan ℝ ∧ HasInfinitesimalCharacter π (T.centralCharacter ξ) ∧
    Equiv.Perm.sign p = 1 ∧
    ∀ i, ∃ H : T.h, ξ H = (x i : ℂ) ∧
      normalized ((Φ) H.val).val = (normalized (f.pairedMatrix i)).submatrix p p

theorem oriented_spectrum {π : (𝔤) →ₗ⁅ℂ⁆ Module.End ℂ V} {x : Fin c → ℝ}
    (hn : 1 < c+d) (hs : PrincipalSpectrum P hθ D hD π x) :
    ∃ u : Equiv.Perm (Fin (c+d)), OrientedSpectrum (f.reorder u) π x := by
  obtain ⟨B,_,_,Q,C,T,ξ,hr,hχ,j,hj⟩ := hs
  let u := (Equiv.sumCongr j j).toEmbedding.trans (p₀)
  let A := fun H : T.h ↦ ((Φ) H.val).val
  have ha (H : T.h) : A (-H) = -A H := by
    change ((Φ) (-H.val)).val = -((Φ) H.val).val
    rw [map_neg,Submodule.coe_neg]
  have he (i : Fin c) : ∃ H, ((ξ H).re : ℂ) = ξ H ∧ |(ξ H).re| = x i ∧
      normalized (A H) = Complex.I • skewUnit (u (.inl i)) (u (.inr i)) := by
    obtain ⟨H,hH,hx⟩ := hj i
    refine ⟨H,P.weight_at_self_adjoint T ξ hr H ?_,hx,?_⟩
    · rw [hH]
      exact cartan_self_adjoint _ _ _ _ P hθ D Q C hD (j i)
    · unfold A
      rw [hH]
      exact cartan_normalized _ _ _ _ P hθ D Q C hD (j i)
  obtain ⟨e,he⟩ := positive_pairs ξ A ha u x he
  obtain ⟨r,p,hp,h⟩ := f.paired_conjugation hn ξ A x e he
  exact ⟨r,T,ξ,p,hr,hχ,hp,h⟩

#print axioms oriented_spectrum
end
end ClassicalFPP.SectionSeven
