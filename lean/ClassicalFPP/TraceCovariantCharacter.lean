import ClassicalFPP.TraceCovariantCompact
import ClassicalFPP.TraceCovariantEvaluation

/-! Trace covariants on the compact type twisted by the inducing character. -/
noncomputable section
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.DualTraceFamilies
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {A g ι J : Type} [CommRing A] [HopfAlgebra ℂ A]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A)]
  [LieRing g] [LieAlgebra ℂ g] [Fintype J] [DecidableEq J] [Fintype ι]
  {L : g →ₗ⁅ℂ⁆ Matrix J J ℂ} (D : DualTraceFamilies L ι)
  {P : GKCoordinates A g} (R : P.Presentation) (hK : ∀ z : A, z * z = z → z = 0 ∨ z = 1)
  {W : Type*} [AddCommGroup W] [Module ℂ W] (τ : Representation ℂ R.K W)

variable (M : HC.{u} R.pair) (s : M.obj.V)
  (χ : R.K → ℂ) (hs : ∀ k, M.obj.compactAction k s = χ k • s)
  (X : W →ₗ[ℂ] g) (hX : ∀ k v, X (τ k v) = χ k • R.pair.adjoint k (X v))

/-- The compact map obtained by applying a trace covariant to a
character vector. Its degree-one case is the ordinary Lie action. -/
def onCharacter (m : ℕ) : τ.IntertwiningMap M.obj.compactAction := by
  let f := (D.power M.obj.lieAction m).comp (L.toLinearMap.comp X)
  refine ⟨f.flip s,fun k ↦ LinearMap.ext fun v ↦ ?_⟩
  change D.power M.obj.lieAction m (L (X (τ k v))) s =
    M.obj.compactAction k (D.power M.obj.lieAction m (L (X v)) s)
  rw [← D.power_compact R hK M.obj m k (X v) s,hs,hX,map_smul,map_smul,
    LinearMap.smul_apply,map_smul]

variable {r : ℕ} (T : (Fin r → ℂ) ≃ₗ[ℂ] τ.IntertwiningMap M.obj.compactAction)
  (b : M.obj.V →ₗ[ℂ] ℂ) (e : Fin r → W) (hb : ∀ z i, b (T z (e i)) = z i)

include hb hs hX hK in
/-- Reciprocity identifies each compact map by evaluation on the
distinguished exterior directions. -/
theorem coordinates (H : Fin r → g) (K : ι → g) (c w : ι → ℂ)
    (x : Fin r → ℂ) (h₁ : b s = 1) (hk : ∀ i, M.obj.lieAction (K i) s = w i • s)
    (hp : ∀ i v, b (M.obj.lieAction (D.b i - K i) v) =
      (c i - w i + tracePair L (direction H x) (D.b i)) * b v)
    (m : ℕ) (v : W) :
    T (fun i ↦ MvPolynomial.eval x (D.coefficient H K c m (L (X (e i))))) v =
      D.power M.obj.lieAction m (L (X v)) s := by
  let f := D.onCharacter R hK τ M s χ hs X hX m
  obtain ⟨z,hz⟩ := T.surjective f
  have he : z = fun i ↦ MvPolynomial.eval x (D.coefficient H K c m (L (X (e i)))) := by
    funext i
    rw [← hb z i,hz]
    exact D.power_evaluation H K c M.obj.lieAction s b x w h₁ hk hp m _
  rw [← he,hz]
  rfl

end ClassicalFPP.DualTraceFamilies
