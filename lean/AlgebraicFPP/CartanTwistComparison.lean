import AlgebraicFPP.CartanTwistIntertwiner

/-! The Cartan twist and a fixed twisted equivalence. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open ClassicalFPP.Representations ClassicalFPP.RationalComodule WithConv
open scoped TensorProduct

namespace ClassicalFPP.ABPTV

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

universe u

variable {A₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀} [R : P.pairCoordinates.Presentation]
  (X : HC.{u} R.pair)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "V" => inCoordinates (P := P.pairCoordinates) R X

/-- Let a simple module Y be identified with the Cartan twist of X by
a nonzero twisted intertwiner. Then X is isomorphic to its Cartan twist
exactly when X and Y are isomorphic as algebraic joint modules. -/
theorem cartanTwist_iff_iso_of_twisted_map (Y : Representations.{u} P.pairCoordinates)
    (hs : Simple X) (hY : Y.IsIrreducible)
    (f : X.obj.V →ₗ[ℂ] Y.V) (hf : f ≠ 0)
    (hc : Y.coaction.coact.comp f = (f.rTensor (A)).comp (V).coaction.coact)
    (hL : ∀ (z : g₀) v, f (X.obj.lieAction (1 ⊗ₜ[ℝ] z) v) =
      Y.action (1 ⊗ₜ[ℝ] P.theta z) (f v)) :
    IsIsomorphicToCartanTwist (P := P) R X ↔ Nonempty ((V) ≅ Y) := by
  let θ := P.theta.toLinearMap.baseChange ℂ
  have ht (c : ℂ) (z : g₀) : θ (c ⊗ₜ[ℝ] z) = c ⊗ₜ[ℝ] P.theta z :=
    LinearMap.baseChange_tmul P.theta.toLinearMap c z
  have hθ : Function.Involutive θ := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add z w hz hw => rw [map_add, map_add, hz, hw]
    | tmul c z =>
      rw [ht, ht, P.isCartan.1 z]
  have hX := (inCoordinates_simple (P := P.pairCoordinates) R X).mp hs
  have hfull := extend_real_intertwiner (V) Y P.theta.toLinearMap f hL
  have hbij := bijective_of_twisted_intertwiner (V) Y hX hY θ hθ.surjective f hf hc hfull
  let j := LinearEquiv.ofBijective f hbij
  have hfK := (Representations.colinear_iff (V) Y f).mp hc.symm
  constructor
  · rintro ⟨T, hT, hθT⟩
    let F := T.trans j
    refine ⟨isoOfLinearEquiv (X := V) (Y := Y) F ⟨?_, ?_⟩⟩
    · have hT' := extend_real_intertwiner (V) (V) P.theta.toLinearMap T.toLinearMap hθT
      intro z v
      change f (T.toLinearMap ((V).action z v)) = Y.action z (f (T.toLinearMap v))
      rw [hT', hfull, hθ z]
    · have hTK := (Representations.colinear_iff (V) (V) T.toLinearMap).mp hT.symm
      symm
      apply (Representations.colinear_iff (V) Y F.toLinearMap).mpr
      intro k v
      change f (T.toLinearMap ((V).compactAction k v)) = Y.compactAction k (f (T.toLinearMap v))
      rw [hTK, hfK]
  · rintro ⟨e⟩
    let T := j.trans (Representations.forgetLinear.mapIso e.symm).toLinearEquiv
    refine ⟨T, ?_, ?_⟩
    · symm
      apply (Representations.colinear_iff (V) (V) T.toLinearMap).mpr
      intro k v
      change linearMap e.inv (f ((V).compactAction k v)) = (V).compactAction k (linearMap e.inv (f v))
      rw [hfK]
      exact GK.group e.inv k (f v)
    · intro z v
      change linearMap e.inv (f (X.obj.lieAction (1 ⊗ₜ[ℝ] z) v)) =
        X.obj.lieAction (1 ⊗ₜ[ℝ] P.theta z) (linearMap e.inv (f v))
      rw [hL]
      exact GK.lie e.inv _ _

end ClassicalFPP.ABPTV
