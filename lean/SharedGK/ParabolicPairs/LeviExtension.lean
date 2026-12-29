import SharedGK.Modules.Basic
import SharedGK.ParabolicPairs.InductionPairs
import SharedGK.Modules.Extension

/-! # Extension of a presentation of the compact Levi group -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.ABPTV

private theorem samePair {K : Type} {g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
    (H J : HarishChandraPair K g)
    (hg : H.group = J.group) (hi : HEq H.embedding J.embedding)
    (ha : H.adjoint = J.adjoint) : H = J := by
  cases H
  cases J
  cases hg
  cases hi
  cases ha
  rfl

private theorem samePresentation {A g : Type*} [CommRing A] [Bialgebra ℂ A]
    [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g}
    (R S : P.Presentation) (hk : R.K = S.K) (hgrp : HEq R.grp S.grp)
    (hp : HEq R.pair S.pair) (hc : HEq R.coord S.coord) (ht : HEq R.tangent S.tangent) :
    R = S := by
  cases R
  cases S
  cases hk
  cases hgrp
  cases hp
  cases hc
  cases ht
  rfl

universe a
variable {A₀ B : Type a} {g₀ : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  (L : Q.leviPair.Presentation)

/-- Extend the given compact Levi group's action from the Levi Lie algebra
to the ambient Lie algebra using the prescribed adjoint coaction. -/
def extendLevi : Q.ambientPair.Presentation :=
  L.extendLie Q.ambientPair (restricted_injective Q) Q.ambient_preservesBracket
    Q.ambient_adjoint_differential Q.l.incl Q.levi_inclusion Q.levi_adjoint

/-- Restriction recovers the given presentation, including the group, the
coordinate isomorphism and the entire Harish–Chandra pair. -/
theorem restrict_extendLevi :
    letI := extendLevi Q L
    Q.leviPresentation = L := by
  letI := extendLevi Q L
  have he : Q.leviPresentation.pair = L.pair := by
    refine samePair _ _ rfl HEq.rfl ?_
    apply MonoidHom.ext
    intro k
    exact (Q.leviPresentation.adjoint k).symm.trans (L.adjoint k)
  exact samePresentation _ _ rfl HEq.rfl (heq_of_eq he) HEq.rfl HEq.rfl

end ClassicalFPP.ABPTV
