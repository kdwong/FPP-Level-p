import ClassicalFPP.SectionEightAreaMorphisms

/-! Recovering the full Lie action on an inducing character by evaluation
on the individual coordinate wedges. -/
noncomputable section
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups Representation
namespace ClassicalFPP.SectionEight
set_option autoImplicit false
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 710000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
variable {K g W : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g] [AddCommGroup W] [Module ℂ W]
  {P : HarishChandraPair K g} {M : HC.{u} P} {τ : Representation ℂ K W}
  {n : ℕ}
local notation "I" => Fin (n+1)

/-- A noncompact Lie direction twisted by the character of $s$ acts
on $s$ by a compact intertwining map. -/
def characterAction (τ : Representation ℂ K W) (M : HC.{u} P) (s : M.obj.V)
    (χ : K → ℂ) (hs : ∀ k, M.obj.compactAction k s = χ k • s)
    (X : W →ₗ[ℂ] g) (hX : ∀ k v, X (τ k v) = χ k • P.adjoint k (X v)) :
    τ.IntertwiningMap M.obj.compactAction := by
  refine ⟨(M.obj.lieAction.toLinearMap.comp X).flip s,fun k ↦ LinearMap.ext fun v ↦ ?_⟩
  change M.obj.lieAction (X (τ k v)) s = M.obj.compactAction k (M.obj.lieAction (X v) s)
  rw [hX,map_smul,LinearMap.smul_apply,M.obj.isGK.2.1,hs,map_smul]

variable (T : (Fin (n+1) → ℂ) ≃ₗ[ℂ] τ.IntertwiningMap M.obj.compactAction)

/-- Compact maps corresponding to individual area forms. -/
def planeMaps (i : I) : τ.IntertwiningMap M.obj.compactAction := T (Pi.single i 1)

theorem areaMap_planeMaps (y : I → ℝ) :
    areaMap (planeMaps T) y = T (fun i ↦ (y i : ℂ)) := by
  have he : (fun i ↦ (y i : ℂ)) = ∑ i, (y i : ℂ) • (Pi.single i 1 : I → ℂ) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [he,map_sum,areaMap]
  exact Finset.sum_congr rfl fun _ _ ↦ (map_smul T _ _).symm

/-- The values at the active planes suffice, even though the compact type
has other coordinate wedges. -/
theorem action_eq_areaMap
    (b : M.obj.V →ₗ[ℂ] ℂ) (e : I → W) (ht : ∀ y i, b (T y (e i)) = y i)
    (s : M.obj.V) (χ : K → ℂ) (hs : ∀ k, M.obj.compactAction k s = χ k • s)
    (X : W →ₗ[ℂ] g) (hX : ∀ k v, X (τ k v) = χ k • P.adjoint k (X v))
    (y : I → ℝ) (hy : ∀ i, b (M.obj.lieAction (X (e i)) s) = (y i : ℂ)) (v : W) :
    M.obj.lieAction (X v) s = areaMap (planeMaps T) y v := by
  let a := characterAction τ M s χ hs X hX
  obtain ⟨z,hz⟩ := T.surjective a
  have he : z = fun i ↦ (y i : ℂ) := by
    funext i
    rw [← ht z i,hz]
    exact hy i
  rw [areaMap_planeMaps,← he,hz]
  rfl

end ClassicalFPP.SectionEight
