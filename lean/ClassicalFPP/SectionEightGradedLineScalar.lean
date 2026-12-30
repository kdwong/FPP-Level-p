import ClassicalFPP.SectionEightGradedLineCopies

/-! Scalars on compact types of a complete normalized parabolic induction. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
namespace DiagonalChamber
open RationalComodule Langlands.HarishChandra ABPTV CategoryTheory
open Areas
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  {C : StarCoordinates D n} {z : Fin n → ℝ} (T : DiagonalChamber C z)
  {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  [R : P.pairCoordinates.Presentation] {L : GKCoordinates B l} [L.Presentation]
  (N : OrdinaryInduction.NormalizedData P.pairCoordinates L)
  (hd : n = 2*r + δ) (hδ : δ ≤ 1)
  (hp : N.parabolicData.parabolic = C.splitParabolic hd)
  (hk : ∀ Y : P.k, ⁅C.splitElement hd,Y.val⁆ = 0 →
    Y.val ∈ N.parabolicData.ambientPair.inclusion.range)
  (hB : AlgebraicPointsSeparate B) (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
  (hfix : ∀ p : B →ₐ[ℂ] ℂ, atPoint (p.comp N.parabolicData.compact.coordinate.toAlgHom)
    P.adjoint (C.splitElement hd) = C.splitElement hd)
  (γ : PairCharacter L) (η : GroupLike ℂ (ℂ ⊗[ℝ] A))
  (hγ : (γ.value : B) = N.parabolicData.compact.coordinate (η : ℂ ⊗[ℝ] A))
open CartanPair WithConv
local notation "A₁" => ℂ ⊗[ℝ] A
local notation "ν" => N.parabolicData.compact.coordinate
local notation "κ₀" => MonoidHom.id (WithConv (B →ₐ[ℂ] ℂ))
local notation "S" a:arg => CategoryTheory.Functor.obj (N.parameterFunctor a P.preservesBracket) γ.line
local notation "ev" a:arg => N.parameterEvaluation P.preservesBracket a γ.line

include T hδ hp hk hB hA in
/-- The scalar of a stabilizer element on any occurring compact
type, whenever scalar, must be the prescribed inducing character. -/
theorem graded_line_scalar (χ : PairCharacter N.parabolicData.parabolicPair)
    (hχ : (χ.value : B) = 1)
    {τ : CompactType A} (ho : τ.Occurs (S χ).coaction)
    (k : WithConv (B →ₐ[ℂ] ℂ)) (a : ℂ)
    (ha : ∀ v, atPoint (k.ofConv.comp (ν).toAlgHom) τ.action v = a • v) :
    a = k.ofConv (γ.value : B) := by
  letI := τ.action
  letI := (S χ).coaction
  have hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤ := by
    rw [hp]
    exact T.split_spans hd hδ
  obtain ⟨E,_⟩ := ordinaryPointReciprocity N (κ₀) (all_points_separate hB) hA
    hspan (compact_intersection N hd hp hk) χ hχ γ.line τ.action
  obtain ⟨j,hj⟩ := ho
  have he : ∃ v, E j v ≠ 0 := by
    by_contra! h
    have h₀ : E j = 0 :=
      Representation.IntertwiningMap.ext (LinearMap.ext fun v ↦ h v)
    exact hj (by rw [E.injective (h₀.trans (map_zero E).symm)]; rfl)
  obtain ⟨v,hv⟩ := he
  have ht : E j (inducingRestriction N (κ₀) τ.action k v) =
      atPoint k.ofConv γ.line.coaction (E j v) :=
    (E j).isIntertwining _ _ k v
  rw [restricted_type,ha,map_smul] at ht
  have e := congrArg γ.coordinate ht
  rw [map_smul,smul_eq_mul,γ.line_atPoint] at e
  exact mul_right_cancel₀ (fun h ↦ hv (γ.coordinate.injective
    (h.trans (map_zero γ.coordinate).symm))) e

end DiagonalChamber

end ClassicalFPP.SectionEight
