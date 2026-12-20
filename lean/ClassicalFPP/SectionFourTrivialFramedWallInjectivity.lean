import ClassicalFPP.SectionFourTrivialAlgebraicWallComparison
import ClassicalFPP.SectionFourTrivialWallCompactRestriction
import ClassicalFPP.SectionFourTrivialFramedWallBranching

noncomputable section

open Representation WithConv
open ClassicalFPP.RationalComodule
open scoped MonoidAlgebra TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

private def HasWallFrameEquivalence
    {G H K V M : Type} [Monoid G] [Monoid H] [Monoid K] [AddCommMonoid V] [Module ℂ V]
    (i : H →* K) (θ : Representation ℂ G V) (μ : Representation ℂ K V)
    (embed : G → M) (framed : H → M) (frameAction : V →ₗ[ℂ] V) : Prop :=
  ∃ (j : H →* G) (F : Representation.Equiv (θ.comp j) (μ.comp i)),
    (∀ k, embed (j k) = framed k) ∧ ∀ v, F v = frameAction v

private theorem wallFrameEquivalence_of_factorization
    {G H K M V : Type} [Monoid G] [Monoid H] [Group K] [Group M]
    [AddCommMonoid V] [Module ℂ V]
    (i : H →* K) (q : G →* K) (μ : Representation ℂ K V)
    (N : K →* M) (hN : Function.Injective N)
    (embed : G → M) (signed : H → M) (a : K) (g : M)
    (hq : ∀ x, N (q x) = embed x) (hi : ∀ k, N (i k) = signed k)
    (ha : N a = g) (j : H →* G)
    (hj : ∀ k, embed (j k) = g⁻¹ * signed k * g) :
    HasWallFrameEquivalence i (μ.comp q) μ embed
      (fun k ↦ g⁻¹ * signed k * g) (μ a) := by
  let E := LinearEquiv.ofBijective (μ a) (μ.apply_bijective a)
  refine ⟨j, Representation.Equiv.mk E (fun k ↦ LinearMap.ext fun v ↦ ?_), hj, fun _ ↦ rfl⟩
  have hk : i k * a = a * q (j k) := by
    apply hN
    rw [map_mul, map_mul, hi, hq, ha, hj]
    simp only [mul_assoc, mul_inv_cancel_left]
  change μ a (μ (q (j k)) v) = μ (i k) (μ a v)
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, hk]

section ActualFrame

open LieAlgebra Langlands.RealCoveringGroups

variable {r m R j b : ℕ}
local notation "J₀" => Lemma47SplitBlock R j b

private local instance (s : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin s) ℝ) := isKilling_sp

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin (r + 1))
local notation "fine" => (lemma47ProductBlockLabel (n := r) e)
local notation "g" => (lemma47CompactIsotropicFrame e)
local notation "a₀" => (lemma47NativePointOfMatrix (r + 1) g)

section
set_option maxHeartbeats 1000000
set_option maxRecDepth 2500

private abbrev WallFrameCompactPoints (w : Fin (r + 1) → ℝ) :=
  WithConv ((ℂ ⊗[ℝ] lemma47SplitCompactCoordinate w) →ₐ[ℂ] ℂ)

private abbrev NativeFrameCompactPoints (r : ℕ) :=
  WithConv ((ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra (r + 1)) →ₐ[ℂ] ℂ)

private def wallFrameCompactRestriction (w : Fin (r + 1) → ℝ) :
    WallFrameCompactPoints w →* NativeFrameCompactPoints r :=
  BialgHom.mapDomain (lemma47SplitCompactComplexRestriction (n := r + 1) w)

private def wallFrameCompactAction
    (τ : CompactType (compactSymplecticCoordinateAlgebra (r + 1))) :
    Representation ℂ (NativeFrameCompactPoints r) (Fin τ.dim → ℂ) :=
  pointRepresentation τ.action

/-- The actual wall compact group acts through the coarsened matrix
blocks in the isotropic frame of Lemma 4.7. The identification on the
compact type is its action by the same change of frame. -/
theorem exists_lemma47_wall_frame_equiv
    {G : Type} [Fintype G] [DecidableEq G]
    (label : Option J₀ → G) (w : Fin (r + 1) → ℝ)
    (hlabel : ∀ i j, |w i| = |w j| → (label ∘ fine) i = (label ∘ fine) j)
    (τ : CompactType (compactSymplecticCoordinateAlgebra (r + 1))) :
    HasWallFrameEquivalence (G := matrixBlockPoints (label ∘ fine))
      (H := WallFrameCompactPoints w) (K := NativeFrameCompactPoints r)
      (wallFrameCompactRestriction w)
      (matrixBlockPointRepresentation (label ∘ fine) τ.action) (wallFrameCompactAction τ)
      (matrixBlockPointsEmbedding (label ∘ fine))
      (fun k ↦ g⁻¹ * lemma47SignedWallNativePoint w k * g) (wallFrameCompactAction τ a₀) := by
  obtain ⟨j, hj⟩ := exists_lemma47FramedWallCompact_factor e label w hlabel
  let N := (originalNativeSymplecticMatrixCoordinates (r + 1)).points
  let q := (lemma47NativePointOfMatrixHom (r + 1)).comp
    (matrixBlockPointsEmbedding (label ∘ fine))
  have hq (x : matrixBlockPoints (label ∘ fine)) :
      N (q x) = matrixBlockPointsEmbedding (label ∘ fine) x :=
    lemma47NativePointOfMatrix_apply (r + 1) _
  have hframe (k : WallFrameCompactPoints w) :
      matrixBlockPointsEmbedding (label ∘ fine) (j k) =
        g⁻¹ * lemma47SignedWallNativePoint w k * g := by
    have h : matrixBlockPointsEmbedding (label ∘ fine) (j k) =
        g⁻¹ * lemma47SignedWallNativePoint w k * (g⁻¹)⁻¹ := DFunLike.congr_fun hj k
    simpa only [inv_inv] using h
  exact wallFrameEquivalence_of_factorization
    (G := matrixBlockPoints (label ∘ fine))
    (H := WallFrameCompactPoints w) (K := NativeFrameCompactPoints r)
    (wallFrameCompactRestriction w)
    q (wallFrameCompactAction τ) N (lemma47NativePoint_injective (r + 1))
    (matrixBlockPointsEmbedding (label ∘ fine)) (lemma47SignedWallNativePoint w) a₀ g
    hq (fun _ ↦ rfl) (lemma47NativePointOfMatrix_apply (r + 1) g) j hframe

end

end ActualFrame

end ClassicalFPP.SectionFour

